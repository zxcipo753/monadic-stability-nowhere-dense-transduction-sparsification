module
public import SparseFO.SectorRows
public import SparseFO.Fans

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {X Y : Type} {n c p : ℕ} {E : Y → Y → Prop} {z x y : Y}

/-- Distinct neighbors cannot be joined off their common vertex by a walk
of at most n steps. In a simple graph this excludes cycles up to n+2. -/
def NoReturn (E : Y → Y → Prop) (n : ℕ) :=
  ∀ z x y, E z x → E z y → Within E (· ≠ z) x n y → x = y

def RegionOf (E : Y → Y → Prop) (P : Y → Prop) (x : Y) : Set Y :=
  {v | ∃ n, Within E P v n x}

theorem at_center {P : Y → Prop} (h : P x) : x ∈ RegionOf E P x :=
  ⟨0,h,rfl⟩

theorem step_region (s : Simple E) {P : Y → Prop} (hx : P x) (hy : P y) (e : E x y) :
    RegionOf E P x = RegionOf E P y := by
  apply Set.Subset.antisymm
  · rintro v ⟨r,h⟩
    exact ⟨r+1,Or.inr ⟨hy,x,h,e⟩⟩
  rintro v ⟨r,h⟩
  exact ⟨r+1,Or.inr ⟨hx,y,h,s.2 _ _ e⟩⟩

theorem route_region (s : Simple E) {P : Y → Prop} (h : Within E P x n y) :
    P x ∧ RegionOf E P x = RegionOf E P y := by
  induction n generalizing y with
  | zero => exact ⟨h.1,by rw [h.2]⟩
  | succ n ih =>
    rcases h with h|⟨hy,w,hw,e⟩
    · exact ih h
    exact ⟨(ih hw).1,(ih hw).2.trans (step_region s (within_end hw) hy e)⟩

theorem last_departure (h : Within E (fun _ => True) z (n+1) y) (ne : y ≠ z) :
    ∃ v, E z v ∧ Within E (· ≠ z) v n y := by
  induction n generalizing y with
  | zero =>
    rcases h with w|⟨_,x,w,e⟩
    · exact (ne w.2.symm).elim
    exact ⟨y,w.2.symm ▸ e,ne,rfl⟩
  | succ n ih =>
    rcases h with h|⟨_,x,w,e⟩
    · obtain ⟨v,t,g⟩ := ih h ne
      exact ⟨v,t,Or.inl g⟩
    by_cases t : x = z
    · subst x
      exact ⟨y,e,within_longer (r := 0) ⟨ne,rfl⟩ (Nat.zero_le _)⟩
    obtain ⟨v,r,g⟩ := ih w t
    exact ⟨v,r,Or.inr ⟨ne,x,g,e⟩⟩

noncomputable def AwayLabel (E : Y → Y → Prop) (π : X → Y) (z : Y) (x : X) : X ⊕ Set Y :=
  if π x = z then .inl x else .inr (RegionOf E (· ≠ z) (π x))

def Blown (E : Y → Y → Prop) (π : X → Y) (x y : X) := E (π x) (π y)

theorem away_partition (s : Simple E) (π : X → Y) (z : Y) :
    Divides (Blown E π) (AwayLabel E π z) := by
  refine ⟨fun x => π x = z,fun x => E z (π x),fun x y => ?_⟩
  unfold Blown
  constructor
  · intro e
    by_cases a : π x = z
    · exact Or.inr (Or.inl ⟨a,a ▸ e⟩)
    by_cases b : π y = z
    · exact Or.inr (Or.inr ⟨b ▸ s.2 _ _ e,b⟩)
    exact Or.inl ⟨by simp [AwayLabel,a,b,step_region (P := (· ≠ z)) s a b e],e⟩
  rintro (⟨_,e⟩|⟨rfl,t⟩|⟨t,h⟩)
  · exact e
  · exact t
  rw [h]; exact s.2 _ _ t

variable {π : X → Y} {M : Marks c p X} {f : FO 2 c p 2}
  {a b : ℕ → Fin c × X}

theorem no_bounded_rows (s : Simple E) (tree : ∀ r, NoReturn E r)
    (lad : ∀ i j, Test (BinaryGraph (Blown E π)) M f (a i) (b j) ↔ i ≤ j)
    (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop)
    (near : Mean U (fun i => Within E (fun _ => True) z n (π (a i).2))) : False := by
  have step (z : Y) : ∃ W, Mean U (fun i =>
      π (a i).2 ≠ z ∧ RegionOf E (· ≠ z) (π (a i).2) = W) := by
    obtain ⟨x,h⟩ := sector_concentration (away_partition s π z) lad U top
    cases x with
    | inl x =>
      obtain ⟨t,v⟩ := frequent_color U (fun i => (a i).1)
      have eq : Mean U (fun i => a i = (t,x)) := (h.and v).mono fun i g => by
        refine Prod.ext g.2 ?_
        have w := g.1
        dsimp only [AwayLabel] at w
        split at w
        · exact Sum.inl.inj w
        contradiction
      obtain ⟨i,r⟩ := eq.exists
      obtain ⟨j,tj,gt⟩ := (eq.and ((eventually_gt_atTop i).filter_mono top)).exists
      exact (gt.not_ge ((lad j i).mp (by rw [tj,← r]; exact (lad i i).mpr le_rfl))).elim
    | inr W =>
      refine ⟨W,h.mono fun i g => ?_⟩
      unfold AwayLabel at g
      split at g
      · contradiction
      exact ⟨by assumption,Sum.inr.inj g⟩
  induction n generalizing z with
  | zero =>
    obtain ⟨_,h⟩ := step z
    obtain ⟨_,r,g⟩ := (near.and h).exists
    exact g.1 r.2.symm
  | succ n ih =>
    obtain ⟨W,h⟩ := step z
    have g : Mean U fun i => ∃ v, E z v ∧ RegionOf E (· ≠ z) v = W ∧
        Within E (fun _ => True) v n (π (a i).2) := by
      refine (near.and h).mono fun i e => ?_
      obtain ⟨v,t,w⟩ := last_departure e.1 e.2.1
      exact ⟨v,t,(route_region s w).2.trans e.2.2,within_mono w (fun _ _ => trivial)⟩
    obtain ⟨_,v,hv,vw,_⟩ := g.exists
    apply ih (z := v)
    refine g.mono fun i ⟨w,hw,ww,r⟩ => ?_
    have t : v ∈ RegionOf E (· ≠ z) w := by
      rw [ww,← vw]
      exact at_center (fun e => s.1 z (e ▸ hv))
    obtain ⟨m,d⟩ := t
    rwa [tree m z v w hv hw d]

end SparseFO
