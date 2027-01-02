module
public import SparseFO.PoolSlots

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
abbrev PoolData (L : ℕ → Type) (X : Ω → Type) :=
  ∀ o, StructureOn (PoolLang L) (UniverseAt (X o))

def KeyOf : PoolLang L m → Option ℕ
  | .inr (.inr (n,_)) => some n
  | _ => none

def Focused (D : PoolData L X) (n : ℕ) {J : Type} (R : ∀ o, (J → UniverseAt (X o)) → Prop) :=
  ∃ (B : Type) (_ : Finite B) (f : B → J) (p : Bare (PoolLang L) B),
    (∀ o v, R o v ↔ Interp (D o) p (v ∘ f)) ∧
    (∀ o v, Interp (D o) p v → ∀ j, LevelAt (v j) ≤ n) ∧
    ∀ o (E : StructureOn (PoolLang L) (UniverseAt (X o))),
      (∀ k r, (∀ i, KeyOf r = some i → i < n) → ∀ v, E k r v ↔ D o k r v) →
        ∀ v, Interp E p v ↔ Interp (D o) p v

structure Ready (D : PoolData L X) (n : ℕ) : Prop where
  focus : ∀ k r, Focused D n (fun o => D o k r)
  vacant : ∀ k r i, KeyOf r = some i → n ≤ i → ∀ o v, ¬ D o k r v
  anchor : ∀ o x, D o 1 (.inr (.inl (true,0))) (fun _ => x) ↔ x = .inr (PoolOrigin _)

def BaseData (A : ∀ o, StructureOn L (X o)) : PoolData L X := fun o => PoolBase (A o) (PoolOrigin _)

theorem base_ready (A : ∀ o, StructureOn L (X o)) : Ready (BaseData A) 0 := by
  refine ⟨?_,?_,fun _ _ => Iff.rfl⟩
  · rintro k (s|⟨b,j⟩|r)
    · refine ⟨Fin k,inferInstance,id,.atom (.inl s) id,fun _ _ => Iff.rfl,?_,fun _ _ h _ => h _ _ (by simp [KeyOf]) _⟩
      rintro o v ⟨a,e,_⟩ j
      have g : Sum.inl (a j) = v j := congrFun e j
      rw [← g]; exact le_rfl
    · refine ⟨Unit,inferInstance,fun _ => j,.atom (k := 1) (.inr (.inl (b,0))) (fun _ => ()),
        fun _ _ => Iff.rfl,?_,fun _ _ h _ => h _ _ (by simp [KeyOf]) _⟩
      intro o v h i
      cases i
      cases b
      · obtain ⟨z,e⟩ : ∃ z, v () = .inl z := h
        rw [e]; exact le_rfl
      rw [show v () = .inr (PoolOrigin _) from h]
      exact le_rfl
    exact ⟨Fin k,inferInstance,id,.neg (.allOf (I := Empty) Empty.elim),
      fun _ _ => iff_of_false id (fun t => t (fun j => j.elim)),
      fun _ _ h => False.elim (h (fun j => j.elim)),fun _ _ _ _ =>
        iff_of_false (fun h => h (fun j => j.elim)) (fun h => h (fun j => j.elim))⟩
  rintro k (r|r|r) i e _ o v <;> first | contradiction | exact id

variable {D : PoolData L X}

structure RawLayer (D : PoolData L X) (n : ℕ) (I : Type) where
  live : ∀ o, (I → UniverseAt (X o)) → Prop
  slot : ∀ o, (I → UniverseAt (X o)) → Parcel (X o)
  small : ∀ o v, live o v → ∀ j, LevelAt (v j) ≤ n
  dom : FamilyTest D live
  ker : FamilyTest D (fun o (v : I ⊕ I → _) => live o (v ∘ Sum.inl) ∧ live o (v ∘ Sum.inr) ∧
    slot o (v ∘ Sum.inl) = slot o (v ∘ Sum.inr))

variable (G : RawLayer D n I)

def RawGraph (o : Ω) (v : I ⊕ Unit → UniverseAt (X o)) :=
  G.live o (v ∘ Sum.inl) ∧ FreshSlot n (G.slot o (v ∘ Sum.inl)) = v (.inr ())

variable [Fintype I]

def PoolGraph (L : ℕ → Type) (n : ℕ) (I : Type) [Fintype I] : Bare (PoolLang L) (I ⊕ Unit) :=
  let e := Fintype.equivFin (I ⊕ Unit)
  .atom (.inr (.inr (n,⟨Fintype.card I,e ∘ Sum.map (Fintype.equivFin I).symm id⟩))) e.symm

def AddPool : PoolData L X := fun o k r v =>
  match r with
  | .inr (.inr (i,⟨l,f⟩)) =>
    if n = i then
      if h : Fintype.card I = l then RawGraph G o (v ∘ f ∘ Sum.map (Fin.cast h ∘ Fintype.equivFin I) id)
      else False
    else D o k r v
  | _ => D o k r v

theorem pool_old {k : ℕ} (r : PoolLang L k) (e : KeyOf r ≠ some n) (o : Ω) (v) :
    AddPool G o k r v ↔ D o k r v := by
  rcases r with r|r|⟨i,l,f⟩
  · rfl
  · rfl
  have ne : n ≠ i := fun a => e (congrArg some a.symm)
  simp [AddPool,ne]

theorem pool_graph (o : Ω) (v) :
    Interp (AddPool G o) (PoolGraph L n I) v ↔ RawGraph G o v := by
  simp only [Interp,PoolGraph,RealSat,AddPool]
  apply iff_of_eq
  apply congrArg (RawGraph G o)
  funext j
  cases j <;> simp

theorem pool_ready (d : Ready D n) : Ready (AddPool G) (n+1) := by
  refine ⟨?_,?_,fun o x => d.anchor o x⟩
  · intro k r
    by_cases a : KeyOf r = some n
    · rcases r with r|r|⟨i,l,f⟩ <;> try contradiction
      obtain rfl : i = n := Option.some.inj a
      by_cases e : Fintype.card I = l
      · subst l
        refine ⟨_,inferInstance,f ∘ Sum.map (Fintype.equivFin I) id,PoolGraph L i I,?_,?_,fun _ _ h _ => h _ _ (by simp [KeyOf]) _⟩
        · intro o v
          rw [pool_graph]
          simp [AddPool]
        intro o v t j
        obtain ⟨h,g⟩ := (pool_graph G o v).mp t
        rcases j with j|⟨⟩
        · exact Nat.le_succ_of_le (G.small _ _ h j)
        rw [← g]; exact le_rfl
      exact ⟨Fin k,inferInstance,id,.atom (.inr (.inr (i,⟨l,f⟩))) id,
        fun _ _ => Iff.rfl,fun _ _ t => False.elim (by simp [Interp,RealSat,AddPool,e] at t),
        fun _ _ h _ => h _ _ (by simp [KeyOf]) _⟩
    obtain ⟨B,h,f,p,e,t,l⟩ := d.focus k r
    have g (o) := l o (AddPool G o) (fun _ s u => pool_old G s (fun z => (lt_irrefl n) (u n z)) o)
    refine ⟨B,h,f,p,fun o v => (pool_old G r a o v).trans ((e o v).trans (g o _).symm),
      fun o v m j => Nat.le_succ_of_le (t o v ((g o _).mp m) j),?_⟩
    intro o E c v
    refine (l o E ?_ v).trans (g o _).symm
    exact fun k s u w => (c k s (fun i b => Nat.lt_succ_of_lt (u i b)) w).trans
      (pool_old G s (fun z => (lt_irrefl n) (u n z)) o w)
  intro k r i e b o v
  rw [pool_old G r (by rw [e]; exact fun t => (show i ≠ n by omega) (Option.some.inj t))]
  exact d.vacant _ _ i e (by omega) o v

end
end SparseFO
