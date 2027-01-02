module
public import SparseFO.Reductions
public import SparseFO.Overlap

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {U B N X Y I : Type} {H : Facts U B N X} {M : Set X}
  {i j : I} {C : Copies H M} {p : X} {k l : ℕ}

/-- One formula on tagged arguments combines the visible evaluations.
Its value on an entirely ordinary tuple is immaterial. -/
structure VisibleTable (H : Facts U B N X) (I : Type) where
  tag : I → U
  bit : (I → X) → Prop
  formula : ∃ (n : ℕ) (v : Fin n → I) (φ : Sentence U B N n),
    ∀ x, bit x ↔ Sat H φ (x ∘ v)

variable {F : VisibleTable H I}

def Marked (F : VisibleTable H I) (i : I) (x : X) := H.unary (F.tag i) x

theorem bit_motion (F : VisibleTable H I) {g} (a : Auto H g) (x : I → X) :
    F.bit (g ∘ x) ↔ F.bit x := by
  obtain ⟨_,_,φ,t⟩ := F.formula
  exact (t _).trans ((auto_formula a φ _).trans (t _).symm)

theorem mark_motion {g} (a : Auto H g) {x : X} : Marked F i (g x) ↔ Marked F i x :=
  a.1 _ _

variable [DecidableEq I]

/-- The visible domain embeds in the full tagged structure. Each full
structure has its own presentation map, inaccessible to visible motions.
R is guarded by the argument sorts, so an ill-sorted ordinary input
gives false. A promoted slot ignores the corresponding entry of x. -/
structure Reading (F : VisibleTable H I) (M : Set X)
    (R : Matrix (fun _ : I => Y)) (k l : ℕ) where
  read : X → Y
  named : I → Set Y
  presents : ∀ i, Presentation R i k l → X → Prop
  tagged : ∀ i a z, presents i a z → Marked F i z
  base : ∀ i a, InBase (named i) a.val → ∃ z ∈ M, presents i a z
  onto : ∀ i z, Marked F i z → ∃ a, presents i a z
  evaluates : ∀ (x : I → X) (t : List I), t.Nodup → t ≠ [] →
    (∀ j, j ∈ t ↔ Marked F j (x j)) → ∀ u : Lists (fun _ : I => Y) k,
    (∀ j ∈ t, ∃ a, presents j a (x j) ∧ a.val = u j) →
    (F.bit x ↔ Eval R u t (read ∘ x))

def OtherMark (F : VisibleTable H I) (i : I) (x : I → X) :=
  ∃ j, j ≠ i ∧ Marked F j (x j)

def Tracks (F : VisibleTable H I) (i : I) (C : Copies H M) (p : X) :=
  ∀ x, OtherMark F i x → EventualAnswer C p (fun y => F.bit (update x i y))

variable {R : Matrix (fun _ : I => Y)} {d : Reading F M R k l}

theorem eval_last (R : Matrix (fun _ : I => Y)) (u : Lists (fun _ : I => Y) k)
    (i : I) (t : List I) :
    Eval R u (t ++ [i]) = Eval (Promote R i (u i)) u t := by
  induction t with
  | nil => rfl
  | cons j t ih => simp only [List.cons_append,Eval,ih]

theorem read_change (f : X → Y) (x : I → X) (i : I) (y : X) :
    f ∘ update x i y = update (f ∘ x) i (f y) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem profile_tracks [Finite I] (big : 2*(l^2+l) < k)
    (a : Presentation R i k l) (code : d.presents i a p) (ordinary : ∀ n, ¬ Marked F i (C.pt n))
    (votes : ∀ f : Fin k → ℕ, Injective f → Valid l R i ((d.read ∘ C.pt) ∘ f) ∧
      Promote R i ((d.read ∘ C.pt) ∘ f) = Promote R i a.val) :
    Tracks F i C p := by
  rintro x ⟨j,ne,hj⟩
  let _ := Fintype.ofFinite I
  let t := (univ.filter (fun r => r ≠ i ∧ Marked F r (x r))).toList
  have mem (r) : r ∈ t ↔ r ≠ i ∧ Marked F r (x r) := by simp [t]
  have nd : t.Nodup := nodup_toList _
  have fresh : i ∉ t := fun h => (mem i |>.mp h).1 rfl
  have non : t ≠ [] := List.ne_nil_of_mem ((mem j).mpr ⟨ne,hj⟩)
  choose b hb using fun r (h : r ∈ t) => d.onto r (x r) ((mem r).mp h).2
  let u : Lists (fun _ : I => Y) k := fun r =>
    if h : r ∈ t then (b r h).val else a.val
  have val (r) (h : r ∈ t) : u r = (b r h).val := by simp [u,h]
  have vi : u i = a.val := by simp [u,fresh]
  let z : Tests R k l t := ⟨u,d.read ∘ x,fun r h => by rw [val r h]; exact (b r h).property.2⟩
  have reg := promoted_rare big a votes t nd fresh z
  have old (n) : F.bit (update x i (C.pt n)) ↔
      Eval R u t (update (d.read ∘ x) i (d.read (C.pt n))) := by
    rw [← read_change]
    refine d.evaluates _ _ nd non ?_ _ ?_
    · intro r
      by_cases e : r = i
      · subst r
        simp [fresh,ordinary]
      simp [mem,e]
    intro r h
    exact ⟨b r h,by rw [update_of_ne ((mem r).mp h).1]; exact hb r h,(val r h).symm⟩
  have new : F.bit (update x i p) ↔ Eval (Promote R i a.val) u t (d.read ∘ x) := by
    have w : (t ++ [i]).Nodup := by
      simp [List.nodup_append,nd]
      exact fun r h => ((mem r).mp h).1
    refine (d.evaluates _ _ w (by simp) ?_ u ?_).trans ?_
    · intro r
      by_cases e : r = i
      · subst r
        simp [d.tagged i a p code]
      simp [mem,e]
    · intro r hr
      rcases List.mem_append.mp hr with h|h
      · exact ⟨b r h,by rw [update_of_ne ((mem r).mp h).1]; exact hb r h,(val r h).symm⟩
      have e := List.mem_singleton.mp h
      subst r
      exact ⟨a,by simpa using code,vi.symm⟩
    apply iff_of_eq
    calc
      _ = Eval R u (t ++ [i]) (d.read ∘ x) :=
        eval_restrict _ _ (fun _ _ => rfl) (fun r h => by
          have e : r ≠ i := by intro g; subst r; simp at h
          simp [e])
      _ = _ := by rw [eval_last,vi]
  apply rare_eventual (L := l)
  obtain ⟨s,c,h⟩ := reg
  exact ⟨s,c,fun n e => h n (fun eq => e (propext ((old n).trans
    ((iff_of_eq eq).trans new.symm))))⟩

theorem tracks_translated (a : Tracks F i C p) (x : I → X) (m : OtherMark F i x)
    {g} (hg : Auto H g) : EventualAnswer C p (fun y => F.bit (update x i (g y))) := by
  obtain ⟨j,ne,t⟩ := m
  obtain ⟨n,h⟩ := a (g.symm ∘ x) ⟨j,ne,(mark_motion (auto_inverse hg)).mpr t⟩
  have eq (y : X) : F.bit (update x i (g y)) ↔ F.bit (update (g.symm ∘ x) i y) := by
    have e : g ∘ g.symm ∘ x = x := by funext j; simp
    simpa only [read_change,e] using bit_motion F hg (update (g.symm ∘ x) i y)
  exact ⟨n,fun u hu => (eq _).trans ((h u hu).trans (eq _).symm)⟩

theorem visible_replacement [Finite I] (a : Tracks F i C p) (x : I → X)
    (m : OtherMark F i x) (off : ∀ j, j ≠ i → x j ∉ C.part 0) :
    F.bit (update x i (C.pt 0)) ↔ F.bit (update x i p) := by
  let _ := Fintype.ofFinite I
  let s := (univ.erase i).image x
  refine replace_off (F := s) ?_ (a x m) ?_
  · intro g hg fix y
    have eq : update x i (g y) = g ∘ update x i y := by
      funext j
      by_cases e : j = i
      · simp [e]
      simp only [update_of_ne e,comp_apply]
      exact (fix _ (mem_image_of_mem _ (mem_erase.mpr ⟨e,mem_univ _⟩))).symm
    dsimp only
    rw [eq]
    exact bit_motion _ hg _
  intro z h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact off _ (mem_erase.mp hj).1

theorem visible_subsequence (a : Tracks F i C p) (x : I → X) (m : OtherMark F i x)
    {g} (hg : Auto H g) (often : ∀ k, ∃ j ≥ k, g (C.pt j) = C.pt j) :
    F.bit (update x i (g p)) ↔ F.bit (update x i p) :=
  fixed_subsequence (R := fun y => F.bit (update x i y)) often (a x m)
    (tracks_translated a x m hg)

end SparseFO
