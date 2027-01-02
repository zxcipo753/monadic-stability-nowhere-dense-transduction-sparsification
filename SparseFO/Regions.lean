module
public import SparseFO.Host
public import SparseFO.Shared
public import SparseFO.Intersections

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {X Y U B N : Type} {H : Facts U B N X} {M : Set X}
  {x y z : X} {P : X → Prop} {r s : ℕ}

theorem join_inside (p : Within (VisibleEdge H) P x r y)
    (q : Within (VisibleEdge H) P y s z) : Within (VisibleEdge H) P x (r+s) z := by
  induction s generalizing z with
  | zero => exact q.2 ▸ p
  | succ s ih =>
    rcases q with t|⟨hz,w,t,e⟩
    · exact Or.inl (ih t)
    exact Or.inr ⟨hz,w,ih t,e⟩

theorem turn_inside (p : Within (VisibleEdge H) P x r y) :
    Within (VisibleEdge H) P y r x := by
  induction r generalizing y with
  | zero => exact p.2 ▸ (show Within (VisibleEdge H) P x 0 x from ⟨p.1,rfl⟩)
  | succ r ih =>
    rcases p with t|⟨hy,w,t,e⟩
    · exact Or.inl (ih t)
    have u : Within (VisibleEdge H) P y 1 w :=
      Or.inr ⟨within_end t,y,⟨hy,rfl⟩,visible_symm e⟩
    rw [Nat.add_comm]
    exact join_inside u (ih t)

def OffComponent (H : Facts U B N X) (M : Set X) (x : X) :=
  {y | ∃ n, Within (VisibleEdge H) (· ∉ M) x n y}

theorem component_piece (H : Facts U B N X) (M : Set X) (x : X) :
    Piece H M (OffComponent H M x) := by
  constructor
  · rintro _ ⟨_,p⟩
    exact within_end (P := fun u => u ∉ M) p
  · rintro z y ⟨n,t⟩ e g
    exact ⟨n+1,Or.inr ⟨g,z,t,e⟩⟩
  rintro z y ⟨n,t⟩ ⟨m,u⟩
  have lift {r y} (p : Within (VisibleEdge H) (· ∉ M) x r y) :
      Within (VisibleEdge H) (· ∈ OffComponent H M x) x r y :=
    within_mono (within_ball p (le_refl _)) (fun _ v => ⟨_,v⟩)
  exact ⟨_,join_inside (turn_inside (lift t)) (lift u)⟩

theorem component_common (l : z ∈ OffComponent H M x) (u : z ∈ OffComponent H M y) :
    ∃ n, Within (VisibleEdge H) (· ∉ M) x n y := by
  obtain ⟨_,p⟩ := l
  obtain ⟨_,q⟩ := u
  exact ⟨_,join_inside p (turn_inside q)⟩

theorem mapped_region {E : Y → Y → Prop} {Q : Y → Prop} (f : X → Y)
    (edge : ∀ u v, VisibleEdge H u v → E (f u) (f v))
    (good : ∀ x, P x → Q (f x)) (p : Within (VisibleEdge H) P x r y) :
    Within E Q (f x) r (f y) := by
  induction r generalizing y with
  | zero => exact ⟨good _ p.1,congrArg f p.2⟩
  | succ r ih =>
    rcases p with t|⟨hy,w,t,e⟩
    · exact Or.inl (ih t)
    exact Or.inr ⟨good _ hy,_,ih t,edge _ _ e⟩

def Movable (H : Facts U B N X) (M : Set X) (v : StreamIndex → X) :=
  ∀ j : StreamIndex, ∃ g, Auto H g ∧ (∀ z ∈ M, g z = z) ∧ g (v (j.1,0)) = v j

def DistinctRegions (H : Facts U B N X) (M : Set X) (v : StreamIndex → X) :=
  ∀ i j z, z ∈ OffComponent H M (v i) → z ∈ OffComponent H M (v j) → i = j

variable {L T : ℕ → Type} {W I A : Type} {D : StructureOn L W} {Z : Set W}
  {K : Structures L} {S : I → Type} {C : Atlas D Z S} {G : Facts Empty B Empty (Σ i, S i)}
  {v : StreamIndex → X}

theorem distinct_regions [Nonempty W] (low : SingletonBounds K) (mem : K W D)
    (el : ElementaryBase D Z) (allow : ∀ z, AllowedPoint D Z (C z) z.2)
    (sparse : NoBicliques G) (fo : VisibleFO C G) (f : X → Σ i, S i)
    (edge : ∀ u w, VisibleEdge H u w → VisibleEdge G (f u) (f w))
    (off : ∀ u, u ∉ M → OffModel C (f u))
    (ind : ∀ i j, i ≠ j → ImageIndependent (C (f (v i))) (C (f (v j))) (f (v i)).2 (f (v j)).2) :
    DistinctRegions H M v := by
  intro i j z a b
  obtain ⟨n,p⟩ := component_common a b
  exact Classical.byContradiction fun ne =>
    (paths_off_model low mem el allow sparse fo (mapped_region f edge off p)).2.2 (ind i j ne)

def Designated (go : Movable H M v) (out : ∀ i, v i ∉ M)
    (apart : DistinctRegions H M v) (i : Bool) : Copies H M where
  pt := fun n => v (i,n)
  part := fun n => OffComponent H M (v (i,n))
  inside := fun _ => ⟨0,out _,rfl⟩
  piece := fun _ => component_piece _ _ _
  apart := fun _ _ _ l r => congrArg Prod.snd (apart _ _ _ l r)
  move := fun n => go (i,n)

theorem stream_swap (go : Movable H M v) (out : ∀ i, v i ∉ M)
    (apart : DistinctRegions H M v) (i : Bool) {j k : ℕ} (ne : j ≠ k) :
    let Y := fun n => OffComponent H M (v (i,n))
    (∀ z, Boundary H M (Y j) z ↔ Boundary H M (Y k) z) ∧
    ∃ t, Auto H t ∧ Function.Involutive t ∧ t (v (i,j)) = v (i,k) ∧
      (∀ z ∈ Y j, t z ∈ Y k) ∧ (∀ z ∈ Y k, t z ∈ Y j) ∧
      ∀ z, z ∉ Y j → z ∉ Y k → t z = z :=
  ⟨equal_boundary (Designated go out apart i) j k,component_swap (Designated go out apart i) ne⟩


theorem moves_on_host {F : Expansion L T} {u : Ultrafilter ℕ}
    {Y : Set (PowerSpace u F.space)} {s : StreamIndex → F.space} {E : Set F.space}
    (d : X ≃ ↥(VisiblePart (Big F u) Y))
    (un : U → T 1) (bi : B → T 2)
    (unary : ∀ t x, H.unary t x ↔ Reduct (Big F u) Y 1 (un t) (fun _ => d x))
    (binary : ∀ t x y, H.binary t x y ↔
      Reduct (Big F u) Y 2 (bi t) (fun j => if j = 0 then d x else d y))
    (base : ∀ z ∈ M, ∃ w ∈ E ∩ PublicSet F, (d z).val = DiagonalAt u w)
    (points : ∀ j, (d (v j)).val = DiagonalAt u (s j))
    (maps : ∀ j, Identifies (Big F u) (Big F u) Y Y
      (Raised u (Motion F E (s (j.1,0)) (s j)))) : Movable H M v := by
  intro j
  obtain ⟨e,fix,keep⟩ := identifies_rel (maps j)
  let g : Equiv.Perm X := (d.trans e).trans d.symm
  have dg (x) : d (g x) = e (d x) := d.apply_symm_apply _
  have act (x y) (t : ((d x).val,(d y).val) ∈ Raised u (Motion F E (s (j.1,0)) (s j))) :
      g x = y := by
    obtain ⟨w,hw,he⟩ := fix _ t
    have k : w = d x := Subtype.ext hw
    subst w
    exact d.injective ((dg x).trans (Subtype.ext he))
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro t x
    rw [unary,unary,dg]
    exact (keep _ _ (fun _ => d x)).symm
  · intro t x y
    rw [binary,binary,dg,dg]
    have eq : (fun j : Fin 2 => if j = 0 then e (d x) else e (d y)) =
        e ∘ (fun j => if j = 0 then d x else d y) := by
      funext l
      simp [apply_ite e]
    rw [eq]
    exact (keep _ _ _).symm
  · intro z hz
    obtain ⟨w,hw,eq⟩ := base z hz
    apply act
    rw [eq]
    exact ⟨(w,w),Or.inr ⟨w,hw,rfl⟩,rfl⟩
  apply act
  rw [points,points]
  exact ⟨_,Set.mem_insert _ _,rfl⟩

theorem sparse_host_of_display [Finite I] [Finite A]
    (h : LadderBook L) (F : GraphCode L I A)
    (V : ∀ (X : Type) (D : StructureOn L X), Gamma h X D → Display F B D)
    (sparse : ∀ X D d, SparseDisplay (V X D d)) (mem : Gamma h W D)
    (f : X → Nodes (V W D mem)) (inj : Function.Injective f)
    (edge : ∀ x y, VisibleEdge H x y → VisibleEdge (V W D mem).graph (f x) (f y)) :
    SparseHost H := by
  intro r
  obtain ⟨n,ban⟩ := projected_sparsity Unit h F V sparse r
  exact ⟨n,fun minor => ban W D mem (project_minor f (fun _ => ())
    (fun _ _ e _ => inj e) (fun x y t => Or.inr (edge x y t)) minor)⟩



variable {O : Set X} {w : StreamIndex → X}

theorem opposite_contacts (nd : SparseHost H) (go : Movable H M v) (move : Movable H O w)
    (out : ∀ i, v i ∉ M) (away : ∀ i, w i ∉ O)
    (apart : DistinctRegions H M v) (sep : DistinctRegions H O w)
    {i j k : StreamIndex} (a : Boundary H M (OffComponent H M (v i)) x)
    (b : Boundary H M (OffComponent H M (v i)) y)
    (hx : x ∈ OffComponent H O (w j)) (hy : y ∈ OffComponent H O (w k)) : j = k := by
  have e := unique_contact nd (Designated go out apart i.1) (Designated move away sep j.1)
    (Designated move away sep k.1) i.2 j.2 k.2 a b hx hy
  change OffComponent H O (w j) = OffComponent H O (w k) at e
  exact sep j k x hx (e ▸ hx)

theorem intersections_of_streams {P : Type} (nd : SparseHost H)
    (go : Movable H M v) (move : Movable H O w)
    (out : ∀ i, v i ∉ M) (away : ∀ i, w i ∉ O)
    (apart : DistinctRegions H M v) (sep : DistinctRegions H O w)
    (tuple : P → X) (l r : Bool → P)
    (left : ∀ i, v (i,0) = tuple (l i)) (right : ∀ i, w (i,0) = tuple (r i))
    (other : ∀ p, p ∉ Set.range r → tuple p ∈ O)
    (i j : Bool) (a : Meets (OffComponent H M (v (i,0))) O)
    (b : Meets (OffComponent H O (w (j,0))) M) :
    let F := fun d n => OffComponent H M (v (d,n))
    let G := fun d n => OffComponent H O (w (d,n))
    (¬ Linked H M O (F i 0) (G j 0) → ∀ s t u,
      Meets (F i s) (G j t) → Meets (F i s) (G j u) → t = u) ∧
    (Linked H M O (F i 0) (G j 0) → ∀ d, l d ≠ l i → l d ≠ r j →
      ∀ s t, ¬ Meets (F d s) (G j t)) := by
  let C := Designated go out apart
  let D := Designated move away sep
  refine ⟨fun no _ _ _ e f => unlinked_unique (C i) (D j) a b no e f,?_⟩
  intro link d ne diff s t
  refine linked_avoid nd (C i) (D j) (C d) link ?_ ?_ s t
  · intro n e
    have eq := apart (i,0) (d,n) _ ((C i).inside 0)
      (show (C i).pt 0 ∈ (C d).part n from e ▸ (C i).inside 0)
    exact ne (congrArg l (congrArg Prod.fst eq.symm))
  intro n hit
  change v (d,0) ∈ OffComponent H O (w (j,n)) at hit
  rw [left] at hit
  by_cases h : l d ∈ Set.range r
  · obtain ⟨k,hk⟩ := h
    have eq : w (k,0) = tuple (l d) := (right k).trans (congrArg tuple hk)
    have same := sep (k,0) (j,n) (w (k,0)) ((D k).inside 0) (eq.symm ▸ hit)
    exact diff (hk.symm.trans (congrArg r (congrArg Prod.fst same)))
  exact ((D j).piece n).away hit (other _ h)


end SparseFO
