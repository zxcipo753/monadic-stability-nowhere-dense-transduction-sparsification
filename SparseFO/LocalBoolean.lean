module
public import Mathlib.Data.Fintype.Sum
public import SparseFO.LocalSyntax

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {P I : Type} {q i j d : ℕ} {U V : Finset ℕ} {A B : Answer P} {F : GTest P}

def SetBit (M : Ink P) : GTest P := fun G _ _ => ∃ x, G.live x ∧ M G x

structure LocalLeaf (P : Type) (q : ℕ) (U : Finset ℕ) where
  vars : Finset ℕ
  sub : vars ⊆ U
  body : GTest P
  cert : (vars.Nonempty ∧ Budget (Available P q) q vars body ∧ LocalAt q vars body) ∨
    (vars = ∅ ∧ ∃ M, Available P q M ∧ body = SetBit M)

/-- One fixed finite test family and one Boolean truth table for all inputs.
Empty supports are reserved for truth constants obtained by set operations. -/
def LocalForm (q : ℕ) (U : Finset ℕ) (A : Answer P) :=
  ∃ I : Type, Finite I ∧ ∃ (T : I → LocalLeaf P q U) (b : (I → Prop) → Prop),
    ∀ G a, InGround G a U → (A G a ↔ b (fun i => Full (T i).body G a))

theorem form_congr (h : LocalForm q U A)
    (e : ∀ G a, InGround G a U → (A G a ↔ B G a)) : LocalForm q U B := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,b,fun G a m => (e G a m).symm.trans (ok G a m)⟩

theorem form_atom (sub : V ⊆ U) (non : V.Nonempty)
    (bud : Budget (Available P q) q V F) (loc : LocalAt q V F) : LocalForm q U (Full F) :=
  ⟨Unit,inferInstance,fun _ => ⟨V,sub,F,Or.inl ⟨non,bud,loc⟩⟩,fun v => v (),fun _ _ _ => Iff.rfl⟩

theorem form_bit {M : Ink P} (h : Available P q M) : LocalForm q U (Full (SetBit M)) :=
  ⟨Unit,inferInstance,fun _ => ⟨∅,empty_subset _,_,Or.inr ⟨rfl,M,h,rfl⟩⟩,
    fun v => v (),fun _ _ _ => Iff.rfl⟩

theorem form_const (p : Prop) : LocalForm (P := P) q U (fun _ _ => p) :=
  ⟨Empty,inferInstance,Empty.elim,fun _ => p,fun _ _ _ => Iff.rfl⟩

theorem form_neg (h : LocalForm q U A) : LocalForm q U (fun G a => ¬ A G a) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,fun v => ¬ b v,fun G a m => not_congr (ok G a m)⟩

theorem form_all [Finite I] {f : I → Answer P} (h : ∀ i, LocalForm q U (f i)) :
    LocalForm q U (fun G a => ∀ i, f i G a) := by
  unfold LocalForm at h
  choose J fin existsT using h
  choose T b ok using existsT
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (J i) := fun i => @Fintype.ofFinite _ (fin i)
  exact ⟨Σ i, J i,inferInstance,fun p => T p.1 p.2,
    fun v => ∀ i, b i (fun j => v ⟨i,j⟩),fun G a m => forall_congr' fun i => ok i G a m⟩

theorem form_some [Finite I] {f : I → Answer P} (h : ∀ i, LocalForm q U (f i)) :
    LocalForm q U (fun G a => ∃ i, f i G a) := by
  simpa only [not_forall,not_not] using form_neg (form_all (f := fun i G a => ¬ f i G a)
    (fun i => form_neg (h i)))

theorem form_and (h : LocalForm q U A) (g : LocalForm q U B) :
    LocalForm q U (fun G a => A G a ∧ B G a) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  obtain ⟨J,fj,T',b',ok'⟩ := g
  let _ := @Fintype.ofFinite I fi
  let _ := @Fintype.ofFinite J fj
  exact ⟨I ⊕ J,inferInstance,Sum.elim T T',fun v => b (v ∘ Sum.inl) ∧ b' (v ∘ Sum.inr),
    fun G a m => and_congr (ok G a m) (ok' G a m)⟩

theorem form_or (h : LocalForm q U A) (g : LocalForm q U B) :
    LocalForm q U (fun G a => A G a ∨ B G a) := by
  simpa only [← not_or,not_not] using form_neg (form_and (form_neg h) (form_neg g))

theorem form_sign (h : LocalForm q U A) (p : Prop) :
    LocalForm q U (fun G a => A G a ↔ p) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,fun v => b v ↔ p,fun G a m => iff_congr (ok G a m) Iff.rfl⟩

theorem form_larger (h : LocalForm q U A) (sub : U ⊆ V) : LocalForm q V A := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,fun i => { T i with sub := (T i).sub.trans sub },b,
    fun G a m => ok G a fun j hj => m j (sub hj)⟩

theorem distance_join {G : Canvas P} {x y z : G.X} {d e l : ℕ}
    (a : Within G.E G.live x d y) (b : Within G.E G.live y e z) (le : d+e ≤ l) :
    Within G.E G.live x l z := by
  apply within_longer _ le
  clear le
  induction e generalizing z with
  | zero => exact b.2 ▸ a
  | succ e ih =>
    rcases b with h|⟨m,w,h,r⟩
    · exact Or.inl (ih h)
    exact Or.inr ⟨m,w,ih h,r⟩

theorem distance_turn {G : Canvas P} {x y : G.X} (a : Within G.E G.live x d y) :
    Within G.E G.live y d x := by
  induction d generalizing y with
  | zero =>
    obtain ⟨m,rfl⟩ := a
    exact ⟨m,rfl⟩
  | succ d ih =>
    rcases a with h|⟨m,z,h,e⟩
    · exact Or.inl (ih h)
    have step : Within G.E G.live y 1 z :=
      Or.inr ⟨within_end h,y,⟨m,rfl⟩,G.simple.2 _ _ e⟩
    exact distance_join step (ih h) (by omega)

theorem distance_fixed {G : Canvas P} {a : ℕ → G.X} {S : G.X → Prop} {r : ℕ}
    (sub : ∀ x, S x → G.live x) (balls : CoversBalls G a U r S)
    (hi : i ∈ U) (le : d ≤ r) (x : G.X) :
    Within G.E S (a i) d x ↔ Within G.E G.live (a i) d x :=
  ⟨fun h => within_mono h sub,fun h => within_mono (within_ball h le) (balls i hi)⟩

theorem local_pair (close : ∀ G a, InGround G a {i,j} → Full F G a →
    Within G.E G.live (a i) (Span q) (a j))
    (fix : ∀ G a, InGround G a {i,j} → ∀ S, (∀ x, S x → G.live x) →
      CoversBalls G a {i,j} (Radius q) S → (F G S a ↔ Full F G a)) : LocalAt q {i,j} F := by
  refine ⟨?_,fix⟩
  intro G a m g l hl k hk
  have c := close G a m g
  have self (x) (hx : x ∈ ({i,j} : Finset ℕ)) :
      Within G.E G.live (a x) (Span q) (a x) :=
    within_longer (r := 0) ⟨m _ hx,rfl⟩ (Nat.zero_le _)
  simp only [mem_insert,mem_singleton] at hl hk
  rcases hl with rfl|rfl <;> rcases hk with rfl|rfl
  · exact self _ (by simp)
  · exact c
  · exact distance_turn c
  exact self _ (by simp)

theorem local_ink (M : Ink P) (q i : ℕ) : LocalAt q {i} (OnInk M i) := by
  refine ⟨?_,fun _ _ _ _ _ _ => Iff.rfl⟩
  intro G a g _ j hj l hl
  rw [mem_singleton.mp hj,mem_singleton.mp hl]
  exact within_longer (r := 0) ⟨g _ (mem_singleton_self _),rfl⟩ (Nat.zero_le _)

theorem form_ink {M : Ink P} (h : Available P q M) (hi : i ∈ U) :
    LocalForm q U (Full (OnInk M i)) :=
  form_atom (singleton_subset_iff.mpr hi) (singleton_nonempty _) (.mark h) (local_ink _ _ _)

theorem form_distance (P : Type) (hi : i ∈ U) (hj : j ∈ U) (le : d ≤ Span q) :
    LocalForm q U (Full (CloseTo P i j d)) := by
  refine form_atom (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp) (.dist le)
    (local_pair (fun _ _ _ h => within_longer h le) ?_)
  exact fun _ _ _ _ sub balls => distance_fixed sub balls (by simp) (le.trans (span_radius _)) _

end SparseFO
