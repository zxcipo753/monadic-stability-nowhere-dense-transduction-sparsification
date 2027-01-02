module
public import SparseFO.WordGirth
public import SparseFO.Density
import all SparseFO.Density

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {d : ℕ}

theorem word_square (x u y v : WordVertex d)
    (xy : WordEdge x y) (xv : WordEdge x v) (uy : WordEdge u y) (uv : WordEdge u v) :
    x = u ∨ y = v := by
  by_cases e : x = u
  · exact Or.inl e
  have s := word_simple d
  have w : Within WordEdge (· ≠ x) y 2 v :=
    Or.inr ⟨fun eq => s.1 x (eq ▸ xv),u,
      Or.inr ⟨Ne.symm e,y,⟨fun eq => s.1 x (eq ▸ xy),rfl⟩,s.2 _ _ uy⟩,uv⟩
  exact Or.inr (word_girth d _ _ _ xy xv (within_longer w (by omega)))

theorem word_height (hd : 3 ≤ d) : Ladder (@WordEdge d) 2 ∧ ¬ Ladder (@WordEdge d) 3 := by
  constructor
  · let x : WordVertex d := (Equiv.refl _,false)
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    let y := Advance i x
    let v := Advance j x
    let u := Advance i v
    have diff : i ≠ j := by simp [i,j]
    have ne : y ≠ v := fun e => diff (advance_inj x e)
    have dis : x ≠ u := fun e => ne (by
      change Advance i x = v
      rw [e]; exact advance_back _ _)
    have xy : WordEdge x y := ⟨i,rfl⟩
    have xv : WordEdge x v := ⟨j,rfl⟩
    have uv : WordEdge u v := ⟨i,advance_back _ _⟩
    have no : ¬ WordEdge u y := fun e => ne ((word_square _ _ _ _ xy xv e uv).resolve_left dis)
    refine ⟨![x,u],![y,v],?_⟩
    intro a b
    fin_cases a <;> fin_cases b
    · exact iff_of_true xy (by decide)
    · exact iff_of_true xv (by decide)
    · exact iff_of_false no (by decide)
    exact iff_of_true uv (by decide)
  rintro ⟨a,b,h⟩
  have edge (i j) (t : i ≤ j) := (h i j).mpr t
  rcases word_square _ _ _ _ (edge 0 1 (by decide)) (edge 0 2 (by decide))
      (edge 1 1 (by decide)) (edge 1 2 (by decide)) with eq|eq
  · exact (show (0 : Fin 3) ≠ 1 by decide) (ladder_injective h eq)
  exact (show ¬ (2 : Fin 3) ≤ 1 by decide) ((h 2 1).mp (by rw [eq]; exact edge _ _ le_rfl))

abbrev WordTwins (d : ℕ) := Fin d × WordVertex d
def TwinEdge (x y : WordTwins d) := WordEdge x.2 y.2

theorem exact_height (hd : 3 ≤ d) :
    Simple (@TwinEdge d) ∧ Ladder (@TwinEdge d) 2 ∧ ¬ Ladder (@TwinEdge d) 3 := by
  have s := word_simple d
  obtain ⟨⟨a,b,t⟩,ban⟩ := word_height hd
  let i : Fin d := ⟨0,by omega⟩
  exact ⟨⟨fun x => s.1 x.2,fun x y => s.2 x.2 y.2⟩,
    ⟨fun j => (i,a j),fun j => (i,b j),t⟩,
    fun ⟨v,w,g⟩ => ban ⟨Prod.snd ∘ v,Prod.snd ∘ w,g⟩⟩

theorem word_density {m : ℕ} {T : Type} [Finite T] (L R : WordVertex d → Finset T)
    (code : ∀ x u y v, L x ∩ R y = L u ∩ R v → (WordEdge x y ↔ WordEdge u v))
    (left : ∀ x, (L x).card ≤ m) (right : ∀ x, (R x).card ≤ m) :
    (d : ℝ) ≤ 2*(2+Real.sqrt 2)^m := by
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite (WordVertex d)
  let H := univ.filter fun e : WordVertex d × WordVertex d => WordEdge e.1 e.2
  have mem (x y) : (x,y) ∈ H ↔ WordEdge x y := by simp [H]
  have sq : SquareFree H := fun x u y v a b c e =>
    word_square _ _ _ _ ((mem _ _).mp a) ((mem _ _).mp b) ((mem _ _).mp c) ((mem _ _).mp e)
  have rep : IntersectionCode H L R :=
    fun x u y v h => (mem _ _).trans ((code x u y v h).trans (mem _ _).symm)
  let f : WordVertex d × Fin d → ↥H := fun z => ⟨(z.1,Advance z.2 z.1),(mem _ _).mpr ⟨_,rfl⟩⟩
  have inj : Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    have t : (x,Advance i x) = (y,Advance j y) := congrArg Subtype.val e
    obtain ⟨rfl,g⟩ := Prod.mk.inj t
    exact Prod.ext rfl (advance_inj _ g)
  have ct := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at ct
  have cp : 0 < (Fintype.card (WordVertex d) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ cp
  calc
    _ ≤ (H.card : ℝ) := by exact_mod_cast ct
    _ ≤ _ := (density sq rep left right).trans (by apply le_of_eq; ring)

end SparseFO
