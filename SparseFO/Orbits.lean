module
public import SparseFO.Replacement
public import SparseFO.Rank

@[expose] public section
namespace SparseFO

variable {U B N X Y : Type} {H : Facts U B N X} {M L E : Set X}

def Stabilizes (H : Facts U B N X) (E : Set X) (g : Equiv.Perm X) :=
  Auto H g ∧ ∀ z ∈ E, g z = z

def OrbitAt (H : Facts U B N X) (E : Set X) (x : X) :=
  {w : X // ∃ g, Stabilizes H E g ∧ g x = w}

theorem rank_pull {T : X → Y → Prop} (low : FiniteRank T) {W : Type} (f : W → X) :
    FiniteRank (fun w y => T (f w) y) := by
  obtain ⟨d,ban⟩ := low
  have aux (S : W → Prop) (A : X → Prop) (inc : ∀ w, S w → A (f w))
      (a : Tree (fun w y => T (f w) y) d S) : Tree T d A := by
    clear ban
    induction d generalizing S A with
    | zero =>
      obtain ⟨w,h⟩ := a
      exact ⟨_,inc _ h⟩
    | succ d ih =>
      obtain ⟨y,l,r⟩ := a
      exact ⟨y,ih _ _ (fun w h => ⟨inc w h.1,h.2⟩) l,
        ih _ _ (fun w h => ⟨inc w h.1,h.2⟩) r⟩
  exact ⟨d,fun h => ban (aux _ _ (fun _ _ => trivial) h)⟩

theorem avoid_orbit (C : Copies H M) (exclude : ∀ i z, z ∈ E → z ∉ C.part i)
    (x : X) (T : X → Y → Prop)
    (act : ∀ g, Stabilizes H E g → ∃ v, Preserves T g v) (z : Y) :
    ∃ a : ℕ → Equiv.Perm Y,
      (∀ i, ∃ f, Preserves (fun w : OrbitAt H E x => T w.val) f (a i)) ∧
      ∀ i (w : OrbitAt H E x), w.val ∉ C.part (i+1) →
        ∃ g, Stabilizes H E g ∧ g x ∉ C.part 0 ∧ (T w.val (a i z) ↔ T (g x) z) := by
  choose t ht inv _ send _ fix using fun i => component_swap C (Nat.zero_ne_add_one i)
  have st (i) : Stabilizes H E (t i) :=
    ⟨ht i,fun w hw => fix i w (exclude 0 _ hw) (exclude _ _ hw)⟩
  choose a pa using fun i => act _ (st i)
  have move (i) (w : OrbitAt H E x) : ∃ g, Stabilizes H E g ∧ g x = t i w.val := by
    obtain ⟨g,⟨ag,hg⟩,eq⟩ := w.property
    exact ⟨g.trans (t i),⟨auto_compose ag (ht i),
      fun y hy => (congrArg (t i) (hg y hy)).trans ((st i).2 y hy)⟩,congrArg (t i) eq⟩
  refine ⟨a,fun i => ?_,?_⟩
  · let f : OrbitAt H E x → OrbitAt H E x := fun w => ⟨_,move i w⟩
    have hf : Function.Involutive f := fun w => Subtype.ext (inv i w.val)
    exact ⟨⟨f,f,hf,hf⟩,fun w y => pa i _ y⟩
  intro i w out
  obtain ⟨g,h,e⟩ := move i w
  refine ⟨g,h,?_,?_⟩
  · rw [e]
    exact fun b => out (inv i w.val ▸ send i _ b)
  have p := pa i (t i w.val) z
  rwa [inv i w.val,← e] at p

theorem orbit_conflict (C : Copies H M) (D : Copies H L) (E : Set X)
    (cx : ∀ i z, z ∈ E → z ∉ C.part i) (dx : ∀ i z, z ∈ E → z ∉ D.part i)
    (x : X) (T : X → Y → Prop) (low : FiniteRank T)
    (act : ∀ g, Stabilizes H E g → ∃ v, Preserves T g v) (z : Y)
    (zero : ∀ g, Stabilizes H E g → g x ∉ C.part 0 → ¬ T (g x) z)
    (one : ∀ g, Stabilizes H E g → g x ∉ D.part 0 → T (g x) z) : False := by
  let _ : Nonempty (OrbitAt H E x) :=
    ⟨⟨x,Equiv.refl _,⟨auto_identity _,fun _ _ => rfl⟩,rfl⟩⟩
  obtain ⟨a,ha,f⟩ := avoid_orbit C cx x T act z
  obtain ⟨b,hb,g⟩ := avoid_orbit D dx x T act z
  have left (w : OrbitAt H E x) (i) (h : T w.val (a i z)) : w.val ∈ C.part (i+1) := by
    by_contra bad
    obtain ⟨t,st,out,e⟩ := f i w bad
    exact zero t st out (e.mp h)
  have right (w : OrbitAt H E x) (i) (h : ¬ T w.val (b i z)) : w.val ∈ D.part (i+1) := by
    by_contra bad
    obtain ⟨t,st,out,e⟩ := g i w bad
    exact h (e.mpr (one t st out))
  exact no_opposite (rank_pull low (fun w : OrbitAt H E x => w.val)) z a b ha hb
    (fun w i j l r => Nat.succ.inj (C.apart (left w i l) (left w j r)))
    (fun w i j l r => Nat.succ.inj (D.apart (right w i l) (right w j r)))

theorem off_line (C : Copies H M) (T : X → X → Prop)
    (vis : ∀ g, Auto H g → (∀ z ∈ M, g z = z) → ∀ a b, T (g a) (g b) ↔ T a b)
    (p y : X) (ev : EventualAnswer C p (fun x => T x y)) (out : y ∉ C.part 0) :
    T (C.pt 0) y ↔ T p y :=
  base_test (fun a b _ => T a b) (fun g ag f a b _ => vis g ag f a b)
    C p y y ev out out

theorem components_apart (C D : Copies H M)
    (d : ∀ i j, C.part i ≠ D.part j) (i j) {z} (h : z ∈ D.part j) : z ∉ C.part i :=
  fun k => piece_disjoint (C.piece i) (D.piece j) (d i j) ⟨z,k,h⟩

end SparseFO
