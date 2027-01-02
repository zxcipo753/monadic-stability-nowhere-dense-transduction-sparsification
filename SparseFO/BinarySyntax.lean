module
public import SparseFO.TraceCounting
public import SparseFO.NowhereStability

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {X J V P U : Type} {m n : ℕ}

abbrev GraphLang (n : ℕ) := Fin n × Fin n
def AdjacencyData (G : X → X → Prop) : StructureOn GraphLang X :=
  fun _ s v => G (v s.1) (v s.2)

def MarkedGraph (G : X → X → Prop) (M : P → Finset X) : Facts P Unit Empty X :=
  ⟨fun i x => x ∈ M i,fun _ => G,Empty.elim⟩

abbrev GraphPredicate (P J : Type) (n : ℕ) :=
  ∀ (X : Type), (X → X → Prop) → (P → Finset X) → (J → X) → (Fin n → X) → Prop

def GraphExpressible (F : GraphPredicate P J n) :=
  ∀ (k : ℕ) (j : J → Fin k) (t : Fin n → Fin k),
    ∃ p : Sentence P Unit Empty k, ∀ X G M v, Sat (MarkedGraph G M) p v ↔
      F X G M (v ∘ j) (v ∘ t)

theorem graph_quantifiers (m : ℕ) (F : GraphPredicate P (Fin m) n) (h : GraphExpressible F) :
    ∃ p : Sentence P Unit Empty n, ∀ X G M v, Sat (MarkedGraph G M) p v ↔
      ∃ u, F X G M u v := by
  induction m generalizing n with
  | zero =>
    obtain ⟨p,hp⟩ := h n Fin.elim0 id
    refine ⟨p,fun X G M v => (hp X G M v).trans ?_⟩
    exact ⟨fun e => ⟨_,e⟩,fun ⟨u,e⟩ => by rw [Subsingleton.elim (v ∘ Fin.elim0) u]; exact e⟩
  | succ m ih =>
    let H : GraphPredicate P (Fin m) (n+1) :=
      fun X G M u v => F X G M (Fin.cons (v 0) u) (v ∘ Fin.succ)
    have e : GraphExpressible H := by
      intro k j t
      obtain ⟨p,hp⟩ := h k (Fin.cons (t 0) j) (t ∘ Fin.succ)
      refine ⟨p,fun X G M v => (hp X G M v).trans ?_⟩
      rw [show v ∘ Fin.cons (t 0) j = Fin.cons (v (t 0)) (v ∘ j) by
        funext i; cases i using Fin.cases <;> simp]
      exact Iff.rfl
    obtain ⟨p,hp⟩ := ih H e
    refine ⟨.ex p,?_⟩
    intro X G M v
    have tail (x : X) : (Fin.cons x v : Fin (n+1) → X) ∘ Fin.succ = v :=
      funext fun j => Fin.cons_succ _ _ _
    simp only [Sat,hp,H,Fin.cons_zero,tail]
    exact ⟨fun ⟨x,u,g⟩ => ⟨_,g⟩,fun ⟨w,g⟩ =>
      ⟨w 0,fun j => w j.succ,by
        rw [show (Fin.cons (w 0) (fun j : Fin m => w j.succ) : Fin (m+1) → X) = w by
          funext i; cases i using Fin.cases <;> simp]
        exact g⟩⟩

theorem graph_block [Finite J] (F : GraphPredicate P J n) (h : GraphExpressible F) :
    ∃ p : Sentence P Unit Empty n, ∀ X G M v, Sat (MarkedGraph G M) p v ↔
      ∃ u, F X G M u v := by
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let H : GraphPredicate P (Fin (Fintype.card J)) n := fun X G M u => F X G M (u ∘ e)
  obtain ⟨p,g⟩ := graph_quantifiers _ H (fun k j t => h k (j ∘ e) t)
  refine ⟨p,fun X G M v => (g X G M v).trans ?_⟩
  exact ⟨fun ⟨_,a⟩ => ⟨_,a⟩,fun ⟨u,a⟩ =>
    ⟨u ∘ e.symm,by simpa [H,comp_assoc] using a⟩⟩

theorem binary_syntax (f : RealFO GraphLang P V) (b : P → U) (t : V → Fin n) :
    ∃ p : Sentence U Unit Empty n, ∀ (X : Type) G M v,
      Sat (MarkedGraph (X := X) G M) p v ↔ RealSat (AdjacencyData G) f (M ∘ b) (v ∘ t) := by
  induction f generalizing n with
  | eq i j => exact ⟨.eq (t i) (t j),fun _ _ _ _ => Iff.rfl⟩
  | mark a i => exact ⟨.unary (b a) (t i),fun _ _ _ _ => Iff.rfl⟩
  | atom s u => exact ⟨.binary () (t (u s.1)) (t (u s.2)),fun _ _ _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨p,e⟩ := ih b t
    exact ⟨.neg p,fun _ _ _ _ => not_congr (e _ _ _ _)⟩
  | conj _ _ ih jh =>
    obtain ⟨p,e⟩ := ih b t
    obtain ⟨q,g⟩ := jh b t
    exact ⟨.conj p q,fun _ _ _ _ => and_congr (e _ _ _ _) (g _ _ _ _)⟩
  | @allOf P V J _ f ih =>
    let _ := Fintype.ofFinite J
    choose p e using fun j => ih j b t
    exact ⟨Conjoin p univ.toList,fun X G M v => by
      simp only [conjoin_sat,mem_toList,mem_univ,true_implies,RealSat,e]⟩
  | subst g a _ ih => exact ih (b ∘ g) (t ∘ a)
  | @ex P V J _ f ih =>
    let H : GraphPredicate U J n := fun _ G M u v =>
      RealSat (AdjacencyData G) f (M ∘ b) (Sum.elim u (v ∘ t))
    apply graph_block H
    intro k j r
    obtain ⟨p,e⟩ := ih b (Sum.elim j (r ∘ t))
    refine ⟨p,fun X G M v => (e X G M v).trans ?_⟩
    rw [show v ∘ Sum.elim j (r ∘ t) = Sum.elim (v ∘ j) ((v ∘ r) ∘ t) by
      funext a; cases a <;> rfl]

end SparseFO
