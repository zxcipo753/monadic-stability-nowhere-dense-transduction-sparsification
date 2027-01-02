module
public import SparseFO.HostBlocks

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T P V J : Type} (R : GraphReader L T)

theorem host_real (p : RealFO L J V) (g : J → P) :
    OnHost R (P := P) (V := V) (fun D M v => RealSat D p (M ∘ g) v) := by
  induction p with
  | eq i j =>
    intro n b
    refine ⟨.eq (b i) (b j),?_⟩
    intro X Y D G f h M v a e
    simp only [Sat,RealSat,e,h.1.eq_iff]
  | @atom _ _ k r w =>
    intro n b
    refine ⟨Recolor Sum.inl (shiftQuery (b ∘ w) (R.read k r)),?_⟩
    intro X Y D G f h M v a e
    apply (shift_host G f M _ _ _).trans
    rw [show a ∘ (b ∘ w) = f ∘ (v ∘ w) from funext fun j => e (w j)]
    exact h.2.2 _ _ _
  | mark j i =>
    intro n b
    refine ⟨.unary (.inr (g j)) (b i),?_⟩
    intro X Y D G f h M v a e
    change (∃ x ∈ M (g j), f x = a (b i)) ↔ v i ∈ M (g j)
    simp [e,h.1.eq_iff]
  | neg p ih =>
    intro n b
    obtain ⟨u,t⟩ := ih g n b
    exact ⟨.neg u,fun h M v a e => not_congr (t h M v a e)⟩
  | conj _ _ ih jh =>
    intro n b
    obtain ⟨u,t⟩ := ih g n b
    obtain ⟨w,s⟩ := jh g n b
    exact ⟨.conj u w,fun h M v a e => and_congr (t h M v a e) (s h M v a e)⟩
  | @allOf _ _ I _ _ ih =>
    classical
    let _ := Fintype.ofFinite I
    intro n b
    choose u t using fun i => ih i g n b
    refine ⟨Conjoin u (univ : Finset I).toList,?_⟩
    intro X Y D G f h M v a e
    apply (conjoin_sat _ _ _ _).trans
    simp only [mem_toList,mem_univ,forall_const]
    exact forall_congr' fun i => t i h M v a e
  | ex _ ih => exact host_block (ih g)
  | subst u w _ ih => exact host_variables (ih (g ∘ u)) w

theorem decoded_sentence (p : RealFO L P Empty) :
    ∃ q : GraphQuestion (T ⊕ P) 0,
      ∀ {X Y : Type} {D : StructureOn L X} {G : Facts T Unit Empty Y} {f : X → Y},
        CorrectGraph G R D f → ∀ M,
        (Sat (markedHost G f M) q Fin.elim0 ↔ RealSat D p M Empty.elim) := by
  obtain ⟨q,t⟩ := host_real R p id 0 Empty.elim
  exact ⟨q,fun h M => t h M Empty.elim Fin.elim0 (fun i => i.elim)⟩

end SparseFO
