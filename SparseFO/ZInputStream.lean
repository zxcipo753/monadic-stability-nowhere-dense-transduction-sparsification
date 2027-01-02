module
public import SparseFO.ZBinaryInput

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {L : ℕ → Type} {w m : ℕ}

abbrev InputFamily (L : ℕ → Type) (m : ℕ) := (s : SymbolSet L) → RelationData m s.1
abbrev WireFamily (L : ℕ → Type) (m : ℕ) := (s : SymbolSet L) → RawRelation m s.1

def inputFamily (D : InputFamily L m) : StructureOn L (Fin m) :=
  fun k r v => relationTruth (D ⟨k,r⟩) v

def tagTuple (s : SymbolSet L) (u : (Fin s.1 → Fin m) × Bool) : TapeKey L m × Bool :=
  (⟨s,u.1⟩,u.2)

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

def letters (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] : List (SymbolSet L) :=
  List.ofFn fintypeEquivFin.symm

theorem letters_once (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] :
    (letters L).Nodup ∧ ∀ s, s ∈ letters L :=
  ⟨List.nodup_ofFn.mpr fintypeEquivFin.symm.injective,fun s =>
    List.mem_ofFn.mpr ⟨_,fintypeEquivFin.symm_apply_apply s⟩⟩

def inputRows (D : InputFamily L m) (s : SymbolSet L) := (relationRows (D s)).map (tagTuple s)

def collectInput (D : InputFamily L m) : InputRecords L m where
  entries := (letters L).flatMap (inputRows D)
  once := by
    rw [List.map_flatMap,List.nodup_flatMap]
    constructor
    · intro s _
      have inj : Injective (fun v : Fin s.1 → Fin m => (⟨s,v⟩ : TapeKey L m)) := by
        intro u v e; cases e; rfl
      simpa only [inputRows,List.map_map,comp_def,tagTuple] using
        (distinct_rows (D s)).map inj
    apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (letters_once L).1)
    intro s t ne
    apply List.disjoint_left.mpr
    intro a ha hb
    simp only [inputRows,List.map_map,comp_def,tagTuple,List.mem_map] at ha hb
    obtain ⟨_,_,rfl⟩ := ha
    obtain ⟨_,_,e⟩ := hb
    exact ne (congrArg Sigma.fst e.symm)

theorem collect_input (D : InputFamily L m) : recordsInput (collectInput D) = inputFamily D := by
  funext k r v
  apply propext
  unfold recordsInput collectInput inputFamily
  rw [← relation_truth]
  constructor
  · intro h
    obtain ⟨s,_,g⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,b⟩,f,e⟩ := List.mem_map.mp g
    have eq : s = ⟨k,r⟩ := congrArg (Sigma.fst ∘ Prod.fst) e
    subst s
    simp only [tagTuple,Prod.mk.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] at e
    exact e.1 ▸ e.2 ▸ f
  exact fun h => List.mem_flatMap.mpr ⟨_,(letters_once L).2 ⟨k,r⟩,
    List.mem_map.mpr ⟨(v,true),h,rfl⟩⟩

def loadInput (c : SymbolIndex L) (x : Fin m) (D : WireFamily L m) : InputTape m :=
  (letters L).flatMap fun s =>
    (readRelation x (D s)).map (packLine c ∘ tagTuple s)

def sendInput (D : InputFamily L m) : WireFamily L m := fun s => rawRelation (D s)

theorem load_input (c : SymbolIndex L) (x : Fin m) (D : InputFamily L m) :
    loadInput c x (sendInput D) = recordsTape c (collectInput D) := by
  simp only [loadInput,sendInput,read_relation,recordsTape,collectInput,List.map_flatMap,
    inputRows,List.map_map]

theorem load_correct (c : SymbolIndex L) (x : Fin m) (D : InputFamily L m) :
    SuppliedData c (tapeTable (loadInput c x (sendInput D)) x) = inputFamily D := by
  rw [load_input,records_input,collect_input]

end SparseFO
