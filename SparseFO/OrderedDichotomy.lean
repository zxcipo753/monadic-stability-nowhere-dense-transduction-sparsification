module
public import SparseFO.MatrixContraction

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {X C : Type} {l k t : ℕ}

theorem many_restrict {s u : Set X} {F : X → X → C} (d : l ≤ k) (g : ManyColumns F s u k) :
    ManyColumns F s u l := by
  obtain ⟨y,m⟩ := g
  exact ⟨fun i => y (Fin.castLE d i),m.comp (Fin.castLE_injective d)⟩

theorem grid_restrict {O : X → X → Prop} {F : X → X → C} (d : l ≤ k) (g : RichGrid O F k t) :
    RichGrid O F l t := by
  obtain ⟨s,u,a,b,m⟩ := g
  exact ⟨s,u,a,b,fun i j e f => (m i j e f).imp (many_restrict d) (many_restrict d)⟩

theorem reversible_bits (D : StructureOn L X) (O : X → X → Prop) : Reversible (EntryBits D O) := by
  intro x y z w e
  funext i
  rcases i with ⟨j,_|_⟩
  · exact congrFun e (j,true)
  exact congrFun e (j,false)

theorem bits_carry (D : StructureOn L X) (O : X → X → Prop) :
    ColorCarries (EntryBits D O) (PairTable D) :=
  fun _ _ _ _ e b => Iff.of_eq (congrFun e (some b,false))

/-- Joint monadic dependence of a choice of linear expansions uniformly
bounds the twin-width of the original binary tables. -/
theorem lines_width [Finite (L 2)] (fin : ∀ X D, K X D → Finite X) (h : JointLines K) :
    BoundedTwinWidth K := by
  obtain ⟨l,t,_,u,g⟩ := line_grid_exclusion h
  let C := Option (L 2) × Bool → Prop
  let _ := Fintype.ofFinite C
  let k := l + Fintype.card C + 1
  refine ⟨WidthLimit k t,?_⟩
  intro X D m
  have := fin X D m
  obtain ⟨O,a,f⟩ := g X D m this
  exact grid_width (reversible_bits D O) (bits_carry D O)
    (by change Fintype.card C < k; unfold k; omega) (by omega) a
    (fun q => f (grid_restrict (by unfold k; omega) q))

theorem binary_order_iff [Finite (L 2)] (fin : ∀ X D, K X D → Finite X)
    (arity : ∀ n, L n → n ≤ 2) : BoundedTwinWidth K ↔ JointLines K :=
  ⟨binary_lines arity,lines_width fin⟩

end
end SparseFO
