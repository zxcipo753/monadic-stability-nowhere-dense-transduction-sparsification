module
public import SparseFO.Bridges
public import SparseFO.LocalBoolean

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {X A B U V N T : Type} {E : X → X → Prop} {P : X → Prop}
    {x y z : X} {r s d n : ℕ}

theorem path_plus (a : Within E P x r y) (b : Within E P y s z) (le : r+s ≤ d) :
    Within E P x d z := by
  apply within_longer _ le
  clear le
  induction s generalizing z with
  | zero => exact b.2 ▸ a
  | succ s ih =>
    rcases b with h|⟨m,w,h,e⟩
    · exact Or.inl (ih h)
    exact Or.inr ⟨m,w,ih h,e⟩

theorem path_back (sym : Simple E) (a : Within E P x r y) : Within E P y r x :=
  distance_turn (G := (⟨X,E,sym,P,Empty.elim⟩ : Canvas Empty)) a

def Remote (E : X → X → Prop) (F : Finset X) (r : ℕ) (L R : Set X) :=
  (∀ x ∈ L, x ∉ F) ∧ (∀ y ∈ R, y ∉ F) ∧
  ∀ x ∈ L, ∀ y ∈ R, ¬ Within E (· ∉ F) x r y

/-- The two enlarged regions cover all undeleted witnesses. Each expansion
is used separately, with the opposite region unchanged. -/
theorem split_regions {F : Finset X} {L R : Set X} 
    (h : Remote E F (r+r) L R) :
    ∃ L' R', L ⊆ L' ∧ R ⊆ R' ∧ Remote E F r L' R ∧ Remote E F r L R' ∧
      ∀ x, x ∈ L' ∨ x ∈ R' ∨ x ∈ F := by
  let A := {z | ∃ x ∈ L, Within E (· ∉ F) x r z}
  let B := {z | z ∉ F ∧ z ∉ A}
  have sub (x) (hx : x ∈ L) : x ∈ A :=
    ⟨x,hx,within_longer (r := 0) ⟨h.1 x hx,rfl⟩ (Nat.zero_le _)⟩
  have far (z) (hz : z ∈ A) (y) (hy : y ∈ R) (p : Within E (· ∉ F) z r y) : False := by
    obtain ⟨x,hx,w⟩ := hz
    exact h.2.2 x hx y hy (path_plus w p le_rfl)
  refine ⟨A,B,fun _ => sub _,?_,⟨?_,h.2.1,far⟩,⟨h.1,fun _ m => m.1,?_⟩,?_⟩
  · exact fun y hy => ⟨h.2.1 y hy,fun a => far y a y hy
      (within_longer (r := 0) ⟨h.2.1 y hy,rfl⟩ (Nat.zero_le _))⟩
  · rintro z ⟨_,_,w⟩
    exact within_end (P := (· ∉ F)) w
  · exact fun x hx _ hy w => hy.2 ⟨x,hx,w⟩
  · intro z
    by_cases m : z ∈ A
    · exact Or.inl m
    by_cases f : z ∈ F
    · exact Or.inr (Or.inr f)
    exact Or.inr (Or.inl ⟨f,m⟩)

def Side (L R : Set X) (v : A → B → X) :=
  (∃ f : A → ↥L, ∀ a b, v a b = (f a).val) ∨
  (∃ g : B → ↥R, ∀ a b, v a b = (g b).val) ∨
  (∃ x, ∀ a b, v a b = x)

def RowsBy (T : Type) (p : A → B → Prop) :=
  ∃ c : A → T, ∀ a a', c a = c a' → ∀ b, p a b ↔ p a' b

theorem side_unary {L R : Set X} {v : A → B → X} (h : Side L R v) (p : X → Prop) :
    RowsBy Prop (fun a b => p (v a b)) := by
  rcases h with ⟨f,e⟩|⟨g,e⟩|⟨x,e⟩
  · exact ⟨fun a => p (f a),fun a c h b => by dsimp only; rw [e,e]; exact iff_of_eq h⟩
  · exact ⟨fun _ => True,fun a c _ b => by dsimp only; rw [e,e]⟩
  exact ⟨fun _ => True,fun a c _ b => by dsimp only; rw [e,e]⟩

theorem side_binary {L R : Set X} {v w : A → B → X} (p : X → X → Prop)
    (a : Side L R v) (b : Side L R w)
    (ban : ∀ x ∈ L, ∀ y ∈ R, ¬ p x y ∧ ¬ p y x) :
    RowsBy Prop (fun i j => p (v i j) (w i j)) := by
  rcases a with ⟨f,e⟩|⟨g,e⟩|⟨x,e⟩
  · rcases b with ⟨l,t⟩|⟨m,t⟩|⟨y,t⟩
    · exact ⟨fun i => p (f i) (l i),fun i k h j => by dsimp only; rw [e,e,t,t]; exact iff_of_eq h⟩
    · refine ⟨fun _ => True,fun i k _ j => ?_⟩
      dsimp only; rw [e,e,t,t]
      exact iff_of_false (ban _ (f i).property _ (m j).property).1
        (ban _ (f k).property _ (m j).property).1
    exact ⟨fun i => p (f i) y,fun i k h j => by dsimp only; rw [e,e,t,t]; exact iff_of_eq h⟩
  · rcases b with ⟨l,t⟩|⟨m,t⟩|⟨y,t⟩
    · refine ⟨fun _ => True,fun i k _ j => ?_⟩
      dsimp only; rw [e,e,t,t]
      exact iff_of_false (ban _ (l i).property _ (g j).property).2
        (ban _ (l k).property _ (g j).property).2
    · exact ⟨fun _ => True,fun i k _ j => by dsimp only; rw [e,e,t,t]⟩
    exact ⟨fun _ => True,fun i k _ j => by dsimp only; rw [e,e,t,t]⟩
  obtain ⟨c,h⟩ := side_unary b (p x)
  exact ⟨c,fun i k u j => by dsimp only; rw [e,e]; exact h i k u j⟩

theorem side_pull {C D : Type} {L R L' R' : Set X} {v : A → B → X}
    (h : Side L R v) (l : L ⊆ L') (r : R ⊆ R') (f : C → A) (g : D → B) :
    Side L' R' (fun a b => v (f a) (g b)) := by
  rcases h with ⟨u,e⟩|⟨u,e⟩|⟨x,e⟩
  · exact Or.inl ⟨fun a => ⟨_,l (u (f a)).property⟩,fun _ _ => e _ _⟩
  · exact Or.inr (Or.inl ⟨fun b => ⟨_,r (u (g b)).property⟩,fun _ _ => e _ _⟩)
  exact Or.inr (Or.inr ⟨x,fun _ _ => e _ _⟩)

def Cuts (D : Facts U V N X) (E : X → X → Prop) (F : Finset X)
    (p : Sentence U V N n) (r : ℕ) (T : Type) :=
  ∀ {A B : Type} {L R : Set X}, Remote E F r L R →
    ∀ v : A → B → Fin n → X, (∀ i, Side L R (fun a b => v a b i)) →
    RowsBy T (fun a b => Sat D p (v a b))

theorem cut_quantifier {D : Facts U V N X} {F : Finset X} {p : Sentence U V N (n+1)}
    (h : Cuts D E F p r T) :
    Cuts D E F (.ex p) (r+r) (Set T × T × (↥F → T)) := by
  intro A B L R sep v sides
  obtain ⟨L',R',l,u,sl,sr,cover⟩ := split_regions sep
  obtain ⟨f,hf⟩ := h sl (fun a : A × ↥L' => fun b : B => Fin.cons a.2.val (v a.1 b))
    (Fin.cases (Or.inl ⟨Prod.snd,fun _ _ => rfl⟩)
      (fun i => side_pull (sides i) l (fun _ h => h) Prod.fst id))
  obtain ⟨g,hg⟩ := h sr (fun a : A => fun b : B × ↥R' => Fin.cons b.2.val (v a b.1))
    (Fin.cases (Or.inr (Or.inl ⟨Prod.snd,fun _ _ => rfl⟩))
      (fun i => side_pull (sides i) (fun _ h => h) u id Prod.fst))
  have small (x : ↥F) := h (L := L) (R := R)
    ⟨sep.1,sep.2.1,fun a ha b hb e => sep.2.2 a ha b hb (within_longer e (by omega))⟩
    (fun a b => Fin.cons x.val (v a b)) (Fin.cases (Or.inr (Or.inr ⟨_,fun _ _ => rfl⟩)) sides)
  unfold RowsBy at small
  choose k hk using small
  let c := fun a => (Set.range (fun x => f (a,x)),g a,fun x => k x a)
  have step (a a') (eq : c a = c a') (b) (yes : Sat D (.ex p) (v a b)) :
      Sat D (.ex p) (v a' b) := by
    obtain ⟨x,hx⟩ := yes
    rcases cover x with xL|xR|xF
    · have m : f (a,⟨x,xL⟩) ∈ (c a').1 := by rw [← eq]; exact ⟨_,rfl⟩
      obtain ⟨y,e⟩ := m
      exact ⟨y.val,(hf _ _ e.symm b).mp hx⟩
    · exact ⟨x,(hg _ _ (congrArg (fun w => w.2.1) eq) (b,⟨x,xR⟩)).mp hx⟩
    exact ⟨x,(hk ⟨x,xF⟩ _ _ (congrFun (congrArg (fun w => w.2.2) eq) _) b).mp hx⟩
  exact ⟨c,fun a a' e b => ⟨step a a' e b,step a' a e.symm b⟩⟩

def Sight : {n : ℕ} → Sentence U V N n → ℕ
  | _,.neg p => Sight p
  | _,.conj p q => max (Sight p) (Sight q)
  | _,.ex p => Sight p + Sight p
  | _,_ => 1

theorem remote_lower {F : Finset X} {L R : Set X} (h : Remote E F r L R) (le : d ≤ r) :
    Remote E F d L R :=
  ⟨h.1,h.2.1,fun a ha b hb e => h.2.2 a ha b hb (within_longer e le)⟩

theorem distant_rows (D : Facts U V N X) (F : Finset X)
    (guard : ∀ b x y, D.binary b x y → x = y ∨ E x y)
    (sym : Simple E) (p : Sentence U V N n) :
    ∃ T : Type, Finite T ∧ Cuts D E F p (Sight p) T := by
  have atom {k} (i j : Fin k) (q : X → X → Prop)
      (good : ∀ x y, q x y → x = y ∨ E x y)
      {A B : Type} {L R : Set X} (h : Remote E F 1 L R)
      (v : A → B → Fin k → X) (s : ∀ i, Side L R (fun a b => v a b i)) :
      RowsBy Prop (fun a b => q (v a b i) (v a b j)) := by
    apply side_binary q (s i) (s j)
    intro x hx y hy
    have bad : ¬ (x = y ∨ E x y) := by
      rintro (e|e)
      · exact h.2.2 x hx y hy (Or.inl ⟨h.1 x hx,e⟩)
      exact h.2.2 x hx y hy (Or.inr ⟨h.2.1 y hy,x,⟨h.1 x hx,rfl⟩,e⟩)
    exact ⟨fun t => bad (good _ _ t),fun t =>
      bad ((good _ _ t).imp Eq.symm (sym.2 y x))⟩
  induction p with
  | eq i j => exact ⟨Prop,inferInstance,fun h v s => atom i j Eq (fun _ _ => Or.inl) h v s⟩
  | unary u i => exact ⟨Prop,inferInstance,fun _ v s => side_unary (s i) (D.unary u)⟩
  | binary b i j => exact ⟨Prop,inferInstance,fun h v s => atom i j _ (guard b) h v s⟩
  | bit z => exact ⟨Unit,inferInstance,fun _ _ _ => ⟨fun _ => (),fun _ _ _ _ => Iff.rfl⟩⟩
  | neg p ih =>
    obtain ⟨T,t,h⟩ := ih
    refine ⟨T,t,?_⟩
    intro A B L R m v s
    obtain ⟨f,e⟩ := h m v s
    exact ⟨f,fun a b g j => not_congr (e _ _ g j)⟩
  | conj p q ih jh =>
    obtain ⟨T,t,h⟩ := ih
    obtain ⟨C,c,g⟩ := jh
    refine ⟨T × C,inferInstance,?_⟩
    intro A B L R m v s
    obtain ⟨f,e⟩ := h (remote_lower m (le_max_left _ _)) v s
    obtain ⟨k,u⟩ := g (remote_lower m (le_max_right _ _)) v s
    exact ⟨fun a => (f a,k a),fun a b w j =>
      and_congr (e a b (congrArg Prod.fst w) j) (u a b (congrArg Prod.snd w) j)⟩
  | ex p ih =>
    obtain ⟨T,t,h⟩ := ih
    exact ⟨_,inferInstanceAs (Finite (Set T × T × (↥F → T))),cut_quantifier h⟩

end SparseFO
