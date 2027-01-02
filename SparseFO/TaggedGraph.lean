module
public import SparseFO.EmptySection
public import SparseFO.CopyLadders
public import SparseFO.Predictor

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {c p n : ℕ}

abbrev TagLang (c p n : ℕ) := (Fin n × Fin n) ⊕ ((Fin c × Fin p) × Fin n)

def TaggedData (G : X → X → Prop) (M : Marks c p X) : StructureOn (TagLang c p) X :=
  fun _ r v => Sum.elim (fun z => G (v z.1) (v z.2))
    (fun z => M (z.1.1,v z.2) z.1.2 = true) r

def TagView (c p : ℕ) : RowLanguage (TagLang c p) (Fin c × Fin p) Unit where
  distinguished := .neg (.eq () ())
  edge := .atom (k := 2) (.inl (0,1)) (fun i => if i = 0 then .inl () else .inr ())
  unary m := .atom (k := 1) (.inr (m,0)) (fun _ => ())
  binary _ := .atom (k := 2) (.inl (0,1)) (fun i => if i = 0 then .inl () else .inr ())

def TaggedRel (G : X → X → Prop) : Rel 2 X := fun v => G (v 0) (v 1)

abbrev TagSentence (c p n : ℕ) := Sentence (Fin c × Fin p) Unit Empty n

def TranslateTags : {n : ℕ} → FO 2 c p n → (Fin n → Fin c) → TagSentence c p n
  | _,.eq i j,t => if t i = t j then .eq i j else .neg (.eq i i)
  | _,.origin i j,_ => .eq i j
  | _,.tag i m,t => if t i = m then .eq i i else .neg (.eq i i)
  | _,.mark i b,t => .unary (t i,b) i
  | _,.atom v,_ => .binary () (v 0) (v 1)
  | _,.neg f,t => .neg (TranslateTags f t)
  | _,.conj f g,t => .conj (TranslateTags f t) (TranslateTags g t)
  | _,.ex f,t => .neg (Conjoin (fun z => .neg (.ex (TranslateTags f (Fin.cons z t)))) univ.toList)

theorem translate_tags (G : X → X → Prop) (M : Marks c p X) (f : FO 2 c p n)
    (t : Fin n → Fin c) (v : Fin n → X) :
    Sat (RowFacts (TagView c p) (TaggedData G M)) (TranslateTags f t) v ↔
      Holds (TaggedRel G) M f (fun i => (t i,v i)) := by
  induction f with
  | eq i j => by_cases h : t i = t j <;> simp [TranslateTags,Sat,Holds,h]
  | origin | atom | mark => exact Iff.rfl
  | tag i m => by_cases h : t i = m <;> simp [TranslateTags,Sat,Holds,h]
  | neg _ ih => exact not_congr (ih t v)
  | conj _ _ ih jh => exact and_congr (ih t v) (jh t v)
  | @ex n f ih =>
    simp only [TranslateTags,Sat,conjoin_sat,mem_toList,mem_univ,true_implies,not_forall,
      not_not,Holds,ih]
    have e (z : Fin c) (x : X) :
        (fun i : Fin (n+1) => ((Fin.cons z t : Fin (n+1) → Fin c) i,(Fin.cons x v : Fin (n+1) → X) i)) =
        (Fin.cons (z,x) (fun i => (t i,v i)) : Fin (n+1) → Fin c × X) := by
      funext i; cases i using Fin.cases <;> simp
    simp only [e,Prod.exists]

def TagPair (t : Fin c × Fin c) : Fin 2 → Fin c := Fin.cons t.1 (Fin.cons t.2 Fin.elim0)

theorem translate_pair (G : X → X → Prop) (M : Marks c p X) (f : FO 2 c p 2)
    (t : Fin c × Fin c) (x y : X) :
    ProbeAt (RowFacts (TagView c p) (TaggedData G M)) (TranslateTags f (TagPair t)) x y ↔
    Test (TaggedRel G) M f (t.1,x) (t.2,y) := by
  apply (translate_tags G M f _ _).trans
  apply iff_of_eq
  apply congrArg (Holds (TaggedRel G) M f)
  funext i
  fin_cases i <;> rfl

end
end SparseFO
