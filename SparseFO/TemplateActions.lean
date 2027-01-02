module
public import SparseFO.RemovalBound

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X C J P : Type} {L : ℕ → Type} {d k r : ℕ}

def FixesData (D : StructureOn L X) (e : Equiv.Perm X) :=
  ∀ n a v, D n a (e ∘ v) ↔ D n a v

theorem formula_action {D : StructureOn L X} {e : Equiv.Perm X} (g : FixesData D e)
    (q : RealFO L P J) (m : P → Finset X) (marked : ∀ p x, e x ∈ m p ↔ x ∈ m p)
    (v : J → X) : RealSat D q m (e ∘ v) ↔ RealSat D q m v := by
  induction q with
  | eq => exact e.injective.eq_iff
  | atom => exact g _ _ _
  | mark => exact marked _ _
  | neg _ ih => exact not_congr (ih m marked _)
  | conj _ _ ih jh => exact and_congr (ih m marked _) (jh m marked _)
  | allOf _ ih => exact forall_congr' fun i => ih i m marked _
  | subst t f _ ih => exact ih (m ∘ t) (fun j => marked (t j)) _
  | @ex P J H _ q ih =>
    have eq (u : H → X) : e ∘ Sum.elim u v = Sum.elim (e ∘ u) (e ∘ v) :=
      by funext i; cases i <;> rfl
    constructor
    · rintro ⟨w,t⟩
      refine ⟨e.symm ∘ w,(ih m marked _).mp ?_⟩
      rw [eq,show e ∘ (e.symm ∘ w) = w from funext fun i => e.apply_symm_apply (w i)]
      exact t
    rintro ⟨w,t⟩
    exact ⟨e ∘ w,by rw [← eq]; exact (ih m marked _).mpr t⟩

def Carries (e : Equiv.Perm X) (I : IncTest X k) :=
  ∀ x j y, I (e x) (j,e y) ↔ I x (j,y)

theorem incidence_formula {D : StructureOn L X} {e : Equiv.Perm X} (g : FixesData D e)
    (q : Fin k → Bare L TwoRoles) : Carries e (fun x z => AtPair D (q z.1) x z.2) := by
  intro x j y
  have eq : AtTwo (e x) (e y) = e ∘ AtTwo x y := by funext i; cases i <;> rfl
  change RealSat D (q j) (fun _ => ∅) (AtTwo (e x) (e y)) ↔ _
  rw [eq]
  exact formula_action g (q j) _ (fun i => i.elim) _

theorem carries_prediction {e : Equiv.Perm X} {I J : IncTest X k} (a : Carries e I)
    (b : Carries e J) (x y) : Predicts I J (e x) (e y) ↔ Predicts I J x y := by
  constructor
  · rintro ⟨⟨j,z⟩,h,g⟩
    obtain ⟨w,rfl⟩ := e.surjective z
    exact ⟨(j,w),(a _ _ _).mp h,(b _ _ _).mp g⟩
  rintro ⟨⟨j,z⟩,h,g⟩
  exact ⟨(j,e z),(a _ _ _).mpr h,(b _ _ _).mpr g⟩

theorem carries_rounds {e : Equiv.Perm X} {R : X → X → Prop} {I J : Fin r → IncTest X k}
    (base : ∀ x y, R (e x) (e y) ↔ R x y) (a : ∀ i, Carries e (I i))
    (b : ∀ i, Carries e (J i)) (x y) (n : ℕ) :
    Rounds R I J (e x) (e y) n ↔ Rounds R I J x y n := by
  induction n with
  | zero => exact base _ _
  | succ n ih =>
    rw [Rounds,Rounds]
    split
    · rename_i h
      rw [ih,carries_prediction (a ⟨n,h⟩) (b ⟨n,h⟩)]
    exact ih

theorem incidence_twins {I : IncTest (WordTwins d) k} (col : WordTwins d → C)
    (law : ∀ e : Equiv.Perm (WordTwins d),
      (∀ x y, TwinEdge (e x) (e y) ↔ TwinEdge x y) → (∀ x, col (e x) = col x) → Carries e I) :
    RespectsTwins col I := by
  intro x y base same z a b h
  let e := Equiv.swap x y
  have keep (u v) : TwinEdge (e u) (e v) ↔ TwinEdge u v := by
    unfold TwinEdge e
    rw [swap_color Prod.snd base,swap_color Prod.snd base]
  have t := law e keep (swap_color col same) x z.1 z.2
  rw [show e x = y from Equiv.swap_apply_left _ _,show e z.2 = z.2 from
    Equiv.swap_apply_of_ne_of_ne a b] at t
  exact t.mpr h

end SparseFO
