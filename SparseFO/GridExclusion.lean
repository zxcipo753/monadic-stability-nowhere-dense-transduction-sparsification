module
public import SparseFO.StripPacking

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {I J C X B : Type} {L : ℕ → Type} {O : X → X → Prop} {F : X → X → C}
  {k l n : ℕ} {K : Structures L}

theorem rich_codes [Finite X] [Fintype C] [Nonempty C] [Fintype I] [Fintype J]
    (h : StrictLine O) (rich : RichGrid O F l n) (q : I → J → Prop)
    (room : StripCount I J ≤ n) (room' : StripCount J Unit ≤ n)
    (big : RuleCount (I × J) C < k) (base : k ≤ l) (bound : Fintype.card C ^ k < l) :
    ∃ (M : Fin 3 → Finset X) (u : I → Bool → X) (v : J → Bool → X),
      ∀ i j, ReadsCell O F M (u i) (v j) ↔ q i j := by
  obtain ⟨s,t,r,c,w⟩ := rich
  obtain ⟨f,u,a,p,m⟩ := pack_strips I J h r room
  obtain ⟨g,v,b,_,d⟩ := pack_strips J Unit h c room'
  let T := fun j => t (g (j,()))
  have cols : StripBounds O T v id := fun j z hz i => d (j,()) z hz i
  have many (i : I × J) : ManyColumns F ((s ∘ f) i) (T i.2) k :=
    enough_columns (w _ _ (a i) (b (i.2,()))) base bound
  obtain ⟨M,e⟩ := read_grid h u v _ T p m cols many big q
  exact ⟨M,u,v,e⟩

/-- A rich grid for a finite palette of FO bits gives a shattering
matrix with two parameters on each side. The two families of strips
may overlap, and the strips need not exhaust the order. -/
theorem ordered_grid_exclusion [Finite B] (dep : MonadicallyDependent K) (o : Bare L TwoRoles)
    (b : B → Bare L TwoRoles) :
    ∃ l n : ℕ, 2 ≤ l ∧ 2 ≤ n ∧ ∀ X D, K X D → Finite X → StrictLine (AtPair D o) →
      ¬ RichGrid (AtPair D o) (GridColor D b) l n := by
  obtain ⟨d,t⟩ := matrix_finite (dependent_matrices dep) (GridProbe o b)
  let _ := Fintype.ofFinite B
  let I := Fin d → Prop
  let J := Fin d
  let C := B → Prop
  let k := RuleCount (I × J) C + 1
  let l := k + Fintype.card C ^ k + 2
  let n := StripCount I J + StripCount J Unit + 2
  have big : RuleCount (I × J) C < k := Nat.lt_succ_self _
  refine ⟨l,n,by unfold l; omega,by unfold n; omega,?_⟩
  intro X D g fin h rich
  obtain ⟨M,u,v,w⟩ := rich_codes (I := I) (J := J) (C := C) (k := k) h rich
    (fun i j => i j) (by unfold n; omega) (by unfold n; omega) big
    (by unfold l; omega) (by unfold l; omega)
  exact t X D ⟨g,fin⟩ M ⟨u,v,fun i j => (grid_probe D o b M (u i) (v j)).trans (w i j)⟩

def OrderSymbol (L : ℕ → Type) : Bare (LineLang L) TwoRoles :=
  .atom (k := 2) (.inr (0,1)) (Fin.cases (.inl ()) (fun _ => .inr ()))

def BothWays (L : ℕ → Type) (i : Option (L 2) × Bool) : Bare (LineLang L) TwoRoles :=
  let a : TwoRoles := if i.2 then .inr () else .inl ()
  let b : TwoRoles := if i.2 then .inl () else .inr ()
  .atom (k := 2) (match i.1 with | none => .inr (0,1) | some j => .inl j)
    (Fin.cases a (fun _ => b))

def EntryBits (D : StructureOn L X) (O : X → X → Prop) (x y : X) (i : Option (L 2) × Bool) :=
  if i.2 then WithLine (PairTable D) O i.1 y x else WithLine (PairTable D) O i.1 x y

theorem line_grid_exclusion [Finite (L 2)] (h : JointLines K) :
    ∃ l n : ℕ, 2 ≤ l ∧ 2 ≤ n ∧ ∀ X D, K X D → Finite X →
      ∃ O, StrictLine O ∧ ¬ RichGrid O (EntryBits D O) l n := by
  obtain ⟨H,dep,m⟩ := h
  obtain ⟨l,n,g,w,t⟩ := ordered_grid_exclusion dep (OrderSymbol L) (BothWays L)
  refine ⟨l,n,g,w,fun X D a f => ?_⟩
  obtain ⟨O,p,q⟩ := m X D a
  have e : EntryBits D O = GridColor (LineData D O) (BothWays L) := by
    funext x y i
    rcases i with ⟨(_|j),(_|_)⟩
    · rfl
    · rfl
    · change D 2 j (Fin.cases x (fun _ => y)) =
        D 2 j (AtTwo x y ∘ Fin.cases (.inl ()) (fun _ => .inr ()))
      apply congrArg (D 2 j)
      funext a; cases a using Fin.cases <;> rfl
    change D 2 j (Fin.cases y (fun _ => x)) =
      D 2 j (AtTwo x y ∘ Fin.cases (.inr ()) (fun _ => .inl ()))
    apply congrArg (D 2 j)
    funext a; cases a using Fin.cases <;> rfl
  refine ⟨O,p,?_⟩
  rw [e]
  exact t _ _ q f p

end
end SparseFO
