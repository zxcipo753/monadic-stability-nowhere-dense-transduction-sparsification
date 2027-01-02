module
public import SparseFO.Limits
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace SparseFO

variable {X Y : Type*} {D : X → Y → Prop} {A : X → Prop} {B : Y → Prop}

theorem ban_three (h : ¬ Ladder D 3) {a b c : X} {x y z : Y}
    (ax : D a x) (ay : D a y) (az : D a z)
    (bx : ¬ D b x) (by' : D b y) (bz : D b z)
    (cx : ¬ D c x) (cy : ¬ D c y) (cz : D c z) : False := by
  apply h
  refine ⟨![a,b,c],![x,y,z],?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact iff_of_true ax (by decide)
  · exact iff_of_true ay (by decide)
  · exact iff_of_true az (by decide)
  · exact iff_of_false bx (by decide)
  · exact iff_of_true by' (by decide)
  · exact iff_of_true bz (by decide)
  · exact iff_of_false cx (by decide)
  · exact iff_of_false cy (by decide)
  · exact iff_of_true cz (by decide)

def Two (A : X → Prop) := ∃ x y, A x ∧ A y ∧ x ≠ y

/-- A maximal all-one rectangle with both sides nontrivial. -/
structure Block (D : X → Y → Prop) (A : X → Prop) (B : Y → Prop) : Prop where
  left : Two A
  right : Two B
  rows : ∀ x, A x ↔ ∀ y, B y → D x y
  cols : ∀ y, B y ↔ ∀ x, A x → D x y

def Touch (D : X → Y → Prop) (B : Y → Prop) (x : X) := ∃ y, B y ∧ D x y

theorem block_flip (h : Block D A B) : Block (flip D) B A :=
  ⟨h.right,h.left,h.cols,h.rows⟩

theorem outside (h : Block D A B) (col : Function.Injective (flip D)) :
    ∃ x, Touch D B x ∧ ¬ A x := by
  obtain ⟨y,z,hy,hz,ne⟩ := h.right
  by_contra bad
  apply ne
  apply col
  funext x
  apply propext
  have row (w : Y) (hw : B w) (e : D x w) : A x :=
    Classical.byContradiction fun hn => bad ⟨x,⟨w,hw,e⟩,hn⟩
  exact ⟨fun e => (h.cols z).mp hz x (row y hy e),fun e => (h.cols y).mp hy x (row z hz e)⟩

theorem misses (h : Block D A B) {x : X} (hx : ¬ A x) : ∃ y, B y ∧ ¬ D x y := by
  by_contra bad
  exact hx ((h.rows x).mpr fun y hy => Classical.byContradiction fun e => bad ⟨y,hy,e⟩)

theorem outside_cross (h : Block D A B) (low : ¬ Ladder D 3)
    {x : X} {y : Y} (px : Touch D B x) (nx : ¬ A x)
    (qy : Touch (flip D) A y) (ny : ¬ B y) : D x y := by
  obtain ⟨b,hb,xb⟩ := px
  obtain ⟨a,ha,ay⟩ := qy
  obtain ⟨d,hd,xd⟩ := misses h nx
  obtain ⟨c,hc,cy⟩ := misses (block_flip h) ny
  by_contra xy
  exact ban_three low (show D a y from ay) ((h.rows a).mp ha d hd) ((h.rows a).mp ha b hb)
    (show ¬ D c y from cy) ((h.rows c).mp hc d hd) ((h.rows c).mp hc b hb) xy xd xb

theorem touch_closed (h : Block D A B) (low : ¬ Ladder D 3) (rows : Function.Injective D)
    {x : X} {z : Y} (tx : Touch D B x) (xz : D x z) : Touch (flip D) A z := by
  by_cases ax : A x
  · exact ⟨x,ax,xz⟩
  obtain ⟨y,ty,ny⟩ := outside (block_flip h) rows
  have xy := outside_cross h low tx ax ty ny
  obtain ⟨a,ha,ay⟩ := ty
  obtain ⟨c,hc,cy⟩ := misses (block_flip h) ny
  obtain ⟨b,hb,xb⟩ := tx
  by_contra bad
  exact ban_three low xz xy xb (fun e => bad ⟨a,ha,e⟩) (show D a y from ay)
    ((h.rows a).mp ha b hb) (fun e => bad ⟨c,hc,e⟩) (show ¬ D c y from cy)
    ((h.rows c).mp hc b hb)

/-- Two rows of the block missing the same active column must agree everywhere. -/
theorem inner_holes (h : Block D A B) (low : ¬ Ladder D 3)
    (rows : Function.Injective D) (cols : Function.Injective (flip D))
    {a c : X} {y : Y} (ha : A a) (hc : A c) (ty : Touch (flip D) A y)
    (ay : ¬ D a y) (cy : ¬ D c y) : a = c := by
  obtain ⟨x,tx,nx⟩ := outside h cols
  have xy := outside_cross h low tx nx ty (fun hy => ay ((h.rows a).mp ha _ hy))
  obtain ⟨b,hb,xb⟩ := tx
  have agree (u v : X) (hu : A u) (hv : A v) (uy : ¬ D u y) (vy : ¬ D v y)
      (z : Y) (uz : D u z) : D v z := by
    by_contra vz
    have xz := outside_cross h low ⟨b,hb,xb⟩ nx (y := z) ⟨u,hu,uz⟩
      (fun hz => vz ((h.rows v).mp hv _ hz))
    exact ban_three low xy xz xb uy uz ((h.rows u).mp hu _ hb) vy vz ((h.rows v).mp hv _ hb)
  exact rows (funext fun z => propext ⟨agree a c ha hc ay cy z,agree c a hc ha cy ay z⟩)

theorem unique_hole (h : Block D A B) (low : ¬ Ladder D 3)
    (rows : Function.Injective D) (cols : Function.Injective (flip D))
    {a c : X} {y : Y} (ta : Touch D B a) (tc : Touch D B c)
    (ty : Touch (flip D) A y) (ay : ¬ D a y) (cy : ¬ D c y) : a = c := by
  by_cases hy : B y
  · have law (u : X) (tu : Touch D B u) (uy : ¬ D u y) (z : Y) :
        D u z ↔ Touch (flip D) A z ∧ z ≠ y := by
      have nu : ¬ A u := fun e => uy ((h.rows u).mp e _ hy)
      constructor
      · exact fun e => ⟨touch_closed h low rows tu e,fun eq => uy (eq ▸ e)⟩
      · rintro ⟨tz,ne⟩
        by_cases hz : B z
        · by_contra uz
          exact ne (inner_holes (block_flip h) (fun l => low (ladder_flip l))
            cols rows hz hy tu uz uy)
        exact outside_cross h low tu nu tz hz
    exact rows (funext fun z => propext ((law a ta ay z).trans (law c tc cy z).symm))
  · have inner (u : X) (tu : Touch D B u) (uy : ¬ D u y) : A u :=
      Classical.byContradiction fun nu => uy (outside_cross h low tu nu ty hy)
    exact inner_holes h low rows cols (inner a ta ay) (inner c tc cy) ty ay cy

end SparseFO
