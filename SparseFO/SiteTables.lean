module
public import SparseFO.DistanceStore

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

/-- The path matrices use compact coordinates. The inverse map
returns the length on absent vertices. -/
structure SiteData (n : ℕ) where
  size : ℕ
  names : Array (Fin n)
  index : Vector ℕ n
  paths : Array (Paths size)

def SiteData.bit (z : SiteData n) (r : ℕ) (x y : Fin n) : Bool :=
  let i := z.index.get x
  let j := z.index.get y
  if i < z.size ∧ j < z.size then (routeTable z.paths r i j).isSome else false

inductive SiteOp where
  | prepare (names : MaskOp) (tables : PathBatch)

def SiteOp.eval (n : ℕ) (g d : BitStore) : SiteOp → SiteData n
  | .prepare p t =>
    let u := p.eval n d
    let l := pickNames u
    let m := l.length
    let a := makeLists g l.toArray m
    ⟨m,l.toArray,Vector.ofFn fun i => l.idxOf i,(t.eval a).toArray⟩

def squareTicks (m : ℕ) := (∑ _ : Fin m, (1 + ∑ _ : Fin m, 1))

theorem square_ticks (m : ℕ) : squareTicks m = m*(1+m) := by
  simp [squareTicks]

def SiteOp.steps (n : ℕ) (g d : BitStore) : SiteOp → ℕ
  | .prepare p t =>
    let u := p.eval n d
    let l := pickNames u
    let m := l.length
    let a := makeLists g l.toArray m
    p.steps n + (n+1) + (m+1) +
      (∑ _ : Fin n, (m+1)) + squareTicks m + t.steps a

variable {g d : BitStore} {E : Fin n → Fin n → Prop} {p : MaskOp}

theorem evaluated_site (h : ShowsSet (p.eval n d) S) (b : ℕ) :
    (SiteOp.prepare p (throughRadii b)).eval n g d =
      ⟨S.card,forwardNames (p.eval n d),backwardNames (p.eval n d),machineTables g (p.eval n d) S.card b⟩ := by
  simp only [SiteOp.eval,forwardNames,backwardNames,machineTables]
  rw [pick_length h]

theorem site_bits (e : ShowsGraph g E) (h : ShowsSet (p.eval n d) S)
    (b r : ℕ) (l : r ≤ b) (x y : Fin n) :
    ((SiteOp.prepare p (throughRadii b)).eval n g d).bit r x y = rankBall E S r x y := by
  classical
  rw [evaluated_site h,SiteData.bit,rankBall]
  dsimp only
  by_cases a : x ∈ S
  · rw [backward_names h ⟨x,a⟩]
    by_cases c : y ∈ S
    · rw [backward_names h ⟨y,c⟩,ite_eq_left ⟨Fin.isLt _,Fin.isLt _⟩,dite_eq_left ⟨a,c⟩,
        machine_tables e h b r l,ballBits]
      simp only [pathTable,vector_read]
    rw [backward_absent h y c]
    simp [c]
  rw [backward_absent h x a]
  simp [a]

theorem site_ticks (e : ShowsGraph g E) (h : ShowsSet (p.eval n d) S) (b : ℕ) :
    (SiteOp.prepare p (throughRadii b)).steps n g d =
      p.steps n + (n+1) + (S.card+1) + n*(S.card+1) + S.card*(1+S.card) +
      (1+(b+1)*(S.card+1) + ∑ r ∈ range (b+1), tableAccess (rankLists E S) r) := by
  simp only [SiteOp.steps,square_ticks,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [pick_length h,tables_steps,← forwardNames,mask_lists e h]

end SparseFO
