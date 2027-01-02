module
public import SparseFO.IndexEntry

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w) [ReadableKey (Σ n, L n)]

/-- The counter, print machine and loader all operate on the actual pair
delivered by the generator. A miss executes only the guard file. -/
def DispatchTrial (e : EnumPlan) (m : ℕ) (d : BitFiles) (i t : ℕ) (out : AnswerFile ⊕ ℕ) :=
  ∃ (p : Prog × Prog) (j b : ℕ) (z : FilePair),
    Issues c a e i j p ∧ ReachesOutput frameStep (frameStart p) b z ∧
    let u := readTrial (frameBytes z.1 ++ (frameBytes z.2 ++ []))
    let v := j+(i+2)+b+frameTicks u.1 u.2.1+fileTime m d u.1
    if testHead (imageValue m d u.1) then
      out = .inl (i,imageValue m d u.2.1) ∧ t = v+fileTime m d u.2.1
    else out = .inr (i+1) ∧ t = v

def costedTrial (m : ℕ) (d : BitFiles) :=
  trialWork (uniformMill c a).moves (uniformMill c a).pair m d

def nextTrial (m : ℕ) (d : BitFiles) :=
  advanceTrial (uniformMill c a).pair m d

theorem dispatch_trial (e : EnumPlan) (m : ℕ) (d : BitFiles) (i t : ℕ) (out : AnswerFile ⊕ ℕ) :
    DispatchTrial c a e m d i t out ↔ out = nextTrial c a m d i ∧ t = costedTrial c a m d i := by
  have unique (p : Prog × Prog) (j b : ℕ) (z : FilePair)
      (g : Issues c a e i j p) (pr : ReachesOutput frameStep (frameStart p) b z) :
      p = (uniformMill c a).pair i ∧ j = (uniformMill c a).moves i ∧
        b = frameDuration p ∧ z = printFrame p := by
    obtain ⟨l,r⟩ := (issues c a e i j p).mp g
    exact ⟨r.trans (congrFun (uniform_pair c a) i).symm,l,output_unique pr (frame_duration p)⟩
  have test :
      let M := uniformMill c a
      let z := printFrame (M.pair i)
      let u := readTrial (frameBytes z.1 ++ (frameBytes z.2 ++ []))
      let v := M.moves i+(i+2)+frameDuration (M.pair i)+frameTicks u.1 u.2.1+fileTime m d u.1
      (if testHead (imageValue m d u.1) then
        out = .inl (i,imageValue m d u.2.1) ∧ t = v+fileTime m d u.2.1
       else out = .inr (i+1) ∧ t = v) ↔ out = nextTrial c a m d i ∧ t = costedTrial c a m d i := by
    simp only [nextTrial,advanceTrial,costedTrial,trialWork,acceptsTrial,readPrinted]
    by_cases g : acceptsTrial (uniformMill c a).pair m d i = true
    · simp only [acceptsTrial,readPrinted] at g
      simp only [g,ite_true]
    simp only [acceptsTrial,readPrinted] at g
    simp only [g,Bool.false_eq_true,ite_false,Nat.add_zero]
  constructor
  · rintro ⟨p,j,b,z,g,pr,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := unique p j b z g pr
    exact test.mp h
  intro h
  refine ⟨_,_,_,_,(issues c a e i _ _).mpr ⟨rfl,congrFun (uniform_pair c a) i⟩,
    frame_duration _,test.mpr h⟩

inductive DirectTrace (e : EnumPlan) (m : ℕ) (d : BitFiles) : ℕ → ℕ → AnswerFile → Prop where
  | accept {i t y} : DispatchTrial c a e m d i t (.inl y) → DirectTrace e m d i t y
  | reject {i j t u y} : DispatchTrial c a e m d i t (.inr j) → DirectTrace e m d j u y →
      DirectTrace e m d i (t+u) y

end SparseFO
