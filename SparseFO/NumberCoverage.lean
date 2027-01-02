module
public import SparseFO.TestNumbers
public import SparseFO.FamilyTests

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

open Encodable
variable {L : ℕ → Type} [Encodable (Σ n, L n)] {P V Q W : Type}

theorem test_covers [Encodable Q] [Encodable W] (p : RealFO L P V) (g : P → Q) (f : V → W) :
    ∃ z, ∀ X (D : StructureOn L X) M a, RealSat D (DecodeTest L Q W z) M a ↔
      RealSat D p (M ∘ g) (a ∘ f) := by
  induction p generalizing W with
  | eq i j => exact ⟨.eq (encode (f i)) (encode (f j)),by simp [DecodeTest,encodek,RealSat]⟩
  | @atom _ V k r v =>
    refine ⟨.rel (encode (⟨k,r⟩ : Σ n, L n)) [encode (f ∘ v)],?_⟩
    simp only [DecodeTest,DecodeRel,List.headD_cons,encodek,RealSat,comp_assoc]
    intros; trivial
  | mark i j =>
    refine ⟨.bind 0 [encode (g i,f j)] (.eq 0 0),?_⟩
    simp [DecodeTest,encodek,RealSat]
  | neg _ ih =>
    obtain ⟨p,h⟩ := ih g f
    exact ⟨.neg p,fun _ _ _ _ => by rw [DecodeTest]; exact not_congr (h _ _ _ _)⟩
  | conj _ _ ih jh =>
    obtain ⟨p,h⟩ := ih g f
    obtain ⟨q,t⟩ := jh g f
    exact ⟨.both p q,fun _ _ _ _ => by rw [DecodeTest]; exact and_congr (h _ _ _ _) (t _ _ _ _)⟩
  | @allOf _ _ J _ p ih =>
    choose z h using fun i => ih i g f
    let _ := Fintype.ofFinite J
    refine ⟨NumberAll z univ.toList,?_⟩
    intro X D M a
    rw [number_all,RealSat]
    simp only [mem_toList,mem_univ,forall_const,h]
  | subst u v _ ih => exact ih (g ∘ u) (f ∘ v)
  | @ex _ V J _ p ih =>
    let e := IndexEnum J
    obtain ⟨z,h⟩ := ih g (Sum.map e f)
    refine ⟨.bind (EnumSize J + 1) [] z,?_⟩
    intro X D M a
    have b (v : Fin (EnumSize J) → X) : Sum.elim v a ∘ Sum.map e f =
        Sum.elim (v ∘ e) (a ∘ f) := by funext i; cases i <;> rfl
    simp only [DecodeTest,RealSat,h,b]
    refine ⟨fun ⟨_,t⟩ => ⟨_,t⟩,?_⟩
    rintro ⟨v,t⟩
    refine ⟨v ∘ e.symm,?_⟩
    rwa [show (v ∘ e.symm) ∘ e = v by funext i; simp]

theorem test_number [Encodable P] [Encodable V] (p : RealFO L P V) :
    ∃ n, ∀ X (D : StructureOn L X) M a, RealSat D (TestNumber L P V n) M a ↔ RealSat D p M a := by
  obtain ⟨z,h⟩ := test_covers p id id
  exact ⟨encode z,by simpa only [TestNumber,from_number,comp_id] using h⟩

variable {Ω : Type 1} {X : Ω → Type} {A : ∀ o, StructureOn L (X o)}

theorem family_number [Encodable V] {R : ∀ o, (V → X o) → Prop} (h : FamilyTest A R) :
    ∃ n, ∀ o v, Interp (A o) (TestNumber L Empty V n) v ↔ R o v := by
  obtain ⟨p,e⟩ := h
  obtain ⟨n,t⟩ := test_number p
  exact ⟨n,fun o v => (t _ _ _ _).trans (e o v)⟩

end
end SparseFO
