module
public import SparseFO.NearWitness

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P I : Type} {q z : ℕ} {U V : Finset ℕ}

theorem budget_constant (M : Ink P → Prop) (p : Prop) : Budget M q U (fun _ _ _ => p) := by
  have top : Budget M q U (fun _ _ _ => True) := by
    let F : Empty → GTest P := Empty.elim
    have h : Budget M q U (fun G S a => ∀ i : Empty, F i G S a) := .all fun i => i.elim
    simpa using h
  by_cases e : p
  · simpa only [e] using top
  simpa only [e,not_true_eq_false] using (Budget.neg top)

theorem active_cert (t : LocalLeaf P q (insert z U)) (h : z ∈ t.vars) :
    Budget (Available P q) q t.vars t.body ∧ LocalAt q t.vars t.body := by
  rcases t.cert with g|g
  · exact g.2
  simp [g.1] at h

def SignedActive (T : I → LocalLeaf P q (insert z U)) (v : I → Prop)
    (V : Finset ℕ) : GTest P := fun G S a =>
  ∀ i, z ∈ (T i).vars → (((T i).vars ⊆ insert z V ∧ (T i).body G S a) ↔ v i)

theorem active_budget [Finite I] (T : I → LocalLeaf P q (insert z U)) (v : I → Prop)
    (V : Finset ℕ) :
    Budget (Available P q) q (insert z V) (SignedActive T v V) := by
  unfold SignedActive
  apply Budget.all
  intro i
  by_cases h : z ∈ (T i).vars
  · simp only [h,true_implies]
    apply budget_sign
    by_cases sub : (T i).vars ⊆ insert z V
    · simp only [sub,true_and]
      exact .enlarge sub (active_cert _ h).1
    simp only [sub,false_and]
    exact budget_constant _ _
  simp only [h,false_implies]
  exact budget_constant _ _

theorem active_fixed (T : I → LocalLeaf P q (insert z U)) (v : I → Prop) (V : Finset ℕ)
    (G : Canvas P) (a : ℕ → G.X) (m : InGround G a (insert z V)) (S : G.X → Prop)
    (inc : ∀ x, S x → G.live x) (balls : CoversBalls G a (insert z V) (Radius q) S) :
    SignedActive T v V G S a ↔ Full (SignedActive T v V) G a := by
  refine forall_congr' fun i => forall_congr' fun h => iff_congr ?_ Iff.rfl
  refine and_congr_right fun sub => ?_
  exact (active_cert _ h).2.fixed G a (fun j hj => m _ (sub hj)) S inc
    (fun j hj => balls _ (sub hj))

theorem active_drop (T : I → LocalLeaf P q (insert z U)) (v : I → Prop) (V : Finset ℕ)
    (G : Canvas P) (a : ℕ → G.X) (m : InGround G a (insert z U))
    (out : ∀ i ∈ U, i ∉ V → ¬ Within G.E G.live (a i) (Span q) (a z)) :
    Full (SignedActive T v V) G a ↔ Full (SignedActive T v U) G a := by
  refine forall_congr' fun i => forall_congr' fun h => iff_congr ?_ Iff.rfl
  constructor
  · exact fun g => ⟨(T i).sub,g.2⟩
  rintro ⟨sub,hit⟩
  refine ⟨?_,hit⟩
  intro j hj
  rcases mem_insert.mp (sub hj) with rfl|mem
  · exact mem_insert_self _ _
  apply mem_insert_of_mem
  by_contra no
  exact out j mem no ((active_cert _ h).2.tight G a (fun _ x => m _ (sub x)) hit j hj z h)

def ActiveFamily [Finite I] (T : I → LocalLeaf P q (insert z U)) (v : I → Prop) :
    WitnessFamily P q z U where
  part := SignedActive T v
  syntaxOk V _ := active_budget T v V
  fixed V _ := active_fixed T v V
  drop V _ := active_drop T v V

def UnchangedBits (T : I → LocalLeaf P q (insert z U)) (v : I → Prop) : Answer P :=
  fun G a => ∀ i, z ∉ (T i).vars → (Full (T i).body G a ↔ v i)

theorem unchanged_form [Finite I] (T : I → LocalLeaf P q (insert z U)) (v : I → Prop) :
    LocalForm (q+1) U (UnchangedBits T v) := by
  unfold UnchangedBits
  apply form_all
  intro i
  by_cases h : z ∈ (T i).vars
  · simp only [h,not_true_eq_false,false_implies]
    exact form_const _
  simp only [h,not_false_eq_true,true_implies]
  apply form_sign
  rcases (T i).cert with ⟨n,b,l⟩|⟨_,M,av,eq⟩
  · have sub : (T i).vars ⊆ U := fun j hj =>
      (mem_insert.mp ((T i).sub hj)).resolve_left fun e => h (e ▸ hj)
    exact form_atom sub n (budget_at_next b) (local_raise l (Nat.le_succ _))
  rw [eq]
  exact form_bit (available_next av)

theorem omitted_witness (t : LocalLeaf P q (insert z U)) (out : z ∉ t.vars)
    (G : Canvas P) (a : ℕ → G.X) (x : G.X) :
    Full t.body G (update a z x) ↔ Full t.body G a := by
  rcases t.cert with ⟨_,b,_⟩|⟨_,_,_,e⟩
  · exact budget_agree b G _ fun i hi => update_of_ne (fun (eq : i = z) => out (eq ▸ hi)) _ _
  rw [e]
  exact Iff.rfl

theorem vector_matches (T : I → LocalLeaf P q (insert z U)) (v : I → Prop)
    (G : Canvas P) (a : ℕ → G.X) (x : G.X) :
    (UnchangedBits T v G a ∧ Full (SignedActive T v U) G (update a z x)) ↔
    (fun i => Full (T i).body G (update a z x)) = v := by
  constructor
  · rintro ⟨f,g⟩
    funext i
    apply propext
    by_cases h : z ∈ (T i).vars
    · exact (and_iff_right (T i).sub).symm.trans (g i h)
    exact (omitted_witness _ h G a x).trans (f i h)
  intro e
  subst v
  exact ⟨fun i h => (omitted_witness _ h G a x).symm,fun i _ => and_iff_right (T i).sub⟩

theorem local_exists {F : GTest P} (free : z ∉ U) (child : LocalForm q (insert z U) (Full F)) :
    LocalForm (q+1) U (Full (Quantify z F)) := by
  obtain ⟨I,fi,T,b,ok⟩ := child
  let _ := @Fintype.ofFinite _ fi
  let f := fun v : I → Prop => fun (G : Canvas P) a =>
    b v ∧ UnchangedBits T v G a ∧ Full (Quantify z ((ActiveFamily T v).part U)) G a
  have each (v) : LocalForm (q+1) U (f v) :=
    form_and (form_const _) (form_and (unchanged_form T v) (witness_cases free (ActiveFamily T v)))
  apply form_congr (form_some each)
  intro G a m
  constructor
  · rintro ⟨v,yes,ind,x,mx,hit⟩
    refine ⟨x,mx,(ok G _ (updated_ground m Subset.rfl z mx)).mpr ?_⟩
    rw [(vector_matches T v G a x).mp ⟨ind,hit⟩]
    exact yes
  rintro ⟨x,mx,hit⟩
  let v := fun i => Full (T i).body G (update a z x)
  obtain ⟨ind,act⟩ := (vector_matches T v G a x).mpr rfl
  exact ⟨v,(ok G _ (updated_ground m Subset.rfl z mx)).mp hit,ind,x,mx,act⟩

end
end SparseFO
