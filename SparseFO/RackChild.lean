module
public import SparseFO.RackOrder
public import SparseFO.RackData
public import SparseFO.JointPrefixes
public import SparseFO.ArityVisits

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {T : Type} {m n j : ℕ}

def inputValue (D : InputFamily L m) (n : ℕ) (r : L n) :=
  normalizeTable (D ⟨n,r⟩)

def dropFirst (D : InputFamily L (m+1)) : InputFamily L m :=
  fun s => .dense (portVector fun i => inputValue D s.1 s.2
    (Fin.succ ∘ (lexSlots m s.1).symm i))

abbrev openNext (D : InputFamily L (m+1)) :=
  pushModel (finSuccEquiv m) (inputFamily D)

theorem drop_first (D : InputFamily L (m+1)) :
    inputFamily (dropFirst D) = prefixReduct (openNext D) := by
  funext n r v
  apply propext
  simp only [dropFirst,inputFamily,relationTruth,port_vector,Equiv.symm_apply_apply,
    inputValue,normalize_table,prefixReduct,openNext,pushModel]
  rfl

def nextBits (D : InputFamily L (m+1)) : SliceBits L m :=
  fun n r v => inputValue D n r ((finSuccEquiv m).symm ∘ v)

theorem next_bits (D : InputFamily L (m+1)) (n r v) :
    nextBits D n r v = true ↔ openNext D n r v := normalize_table _ _

def rackChild (D : InputFamily L (m+1)) (H : Rack T m) :=
  childData numberedSlice (nextBits D) (Equiv.refl _) H.point H.ink H.link

theorem rack_child (D : InputFamily L (m+1)) (H : Rack T m) (inj : Injective H.point)
    (r : StepSymbol L T n) (v : Fin n → Fin (H.size+1)) :
    inputFamily (rackChild D H) n r v ↔ numericStep (openNext D) H.graph H.point n r
      (finSuccEquiv H.size ∘ v) := by
  rw [rackChild,child_data _ _ _ (next_bits D) H.graph _ _ inj _ _
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl),slot_move,numericStep]
  simp only [Equiv.refl_symm,Equiv.coe_refl,Option.map_id_fun,id_comp]

theorem child_read {D : InputFamily L (m+1)} {H : Rack T m} (inj : Injective H.point)
    {U W : Type} {G : Facts U Unit Empty W} {R : GraphReader (StepSymbol L T) U}
    {p : Fin (H.size+1) → W} (read : CorrectGraph G R (inputFamily (rackChild D H)) p) :
    CorrectGraph G R (numericStep (openNext D) H.graph H.point)
      (p ∘ (finSuccEquiv H.size).symm) := by
  refine ⟨read.1.comp (finSuccEquiv _).symm.injective,?_,?_⟩
  · intro y
    rw [read.2.1]
    exact ⟨fun ⟨x,e⟩ => ⟨finSuccEquiv _ x,by simp [e]⟩,fun ⟨x,e⟩ => ⟨_,e⟩⟩
  intro n r u
  rw [comp_assoc, read.2.2,rack_child _ _ inj]
  simp [← comp_assoc]

variable {K : Structures L} {S : ℕ → SchemeData L}

/-- For the proof of stability, split by the *actual* preceding tag.
There is no enlargement of the alphabet to an a priori search cutoff. -/
def afterTag [ShelfKeys L] (S : ℕ → SchemeData L) (K : Structures L) (j : ℕ) :
    Structures (StepSymbol L (SchemeColors (WithEmpty S j))) := fun Y E =>
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L (Option X)),
    PiecesOf K _ D ∧ Selected S (prefixReduct D) j ∧
    (⟨Y,E⟩ : Σ W, StructureOn (StepSymbol L (SchemeColors (WithEmpty S j))) W) =
      ⟨_,numericStep D (BuiltHost (WithEmpty S j).desc (prefixReduct D))
        (LocalPoint (WithEmpty S j).desc (prefixReduct D))⟩

theorem after_finite [ShelfKeys L] (Y E) (u : afterTag S K j Y E) : Finite Y := by
  obtain ⟨X,_,D,_,_,e⟩ := u
  cases e
  let _ := finite_host (WithEmpty S j).desc (prefixReduct D)
  infer_instance

theorem after_stable [ShelfKeys L] [SchemeWiring (WithEmpty S j)]
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    SingletonBounds (afterTag S K j) := by
  let _ := shelf_fibers L
  intro P _ p
  obtain ⟨n,h⟩ := fixed_step_bound (WithEmpty S j).desc _
    (pieces_stable fin (half_to_bounds fin low)) (restoreSlots p)
  refine ⟨n,?_⟩
  rintro Y E ⟨X,_,D,m,t,e⟩
  cases e
  rintro M ⟨a,b,u⟩
  apply h X D m (selected_sort t) (BuiltHost (WithEmpty S j).desc (prefixReduct D)) rfl M
  exact ⟨a,b,fun i j => (restore_slots _ _ _ p M _).symm.trans (u i j)⟩

theorem after_member [ShelfKeys L] {D : InputFamily L (m+1)} {H : RackFor S m j}
    (mem : PiecesOf K _ (inputFamily D))
    (st : Stamped S (prefixReduct (openNext D)) j H) :
    PiecesOf (afterTag S K j) _ (inputFamily (rackChild D H)) := by
  obtain ⟨e,_,_,r⟩ := match_slices st.2 (openNext D)
  have y := push_piece (finSuccEquiv m) _ mem
  refine ⟨_,_,((finSuccEquiv H.size).trans e).toEmbedding,
    ⟨_,inferInstance,openNext D,y,st.1,rfl⟩,?_⟩
  intro n s v
  refine ((rack_child _ _ (rack_read st).1 s v).trans ?_).symm
  exact r _ _ ((finSuccEquiv H.size ∘ v) ∘ slotMove n s)

theorem lower_fits {k : ℕ} (a : Fits L (k+2)) : Fits (StepSymbol L T) (k+1) := by
  intro n r
  have h := step_arity (by omega) (fits_arity a) r
  omega

end SparseFO
