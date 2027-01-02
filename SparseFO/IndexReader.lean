module
public import SparseFO.LocalCertification
public import SparseFO.Predictor

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {J X Y T V : Type} {S : J → Type} {n : ℕ}

def Recolor (f : T → V) : {n : ℕ} → Sentence T Unit Empty n → Sentence V Unit Empty n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary (f u) i
  | _,.binary b i j => .binary b i j
  | _,.bit e => e.elim
  | _,.conj p q => .conj (Recolor f p) (Recolor f q)
  | _,.neg p => .neg (Recolor f p)
  | _,.ex p => .ex (Recolor f p)

theorem recolor (f : T → V) {G : Facts T Unit Empty Y} {H : Facts V Unit Empty Y}
    (e : H.binary = G.binary) (m : ∀ t y, H.unary (f t) y ↔ G.unary t y)
    (p : Sentence T Unit Empty n) (v : Fin n → Y) :
    Sat H (Recolor f p) v ↔ Sat G p v := by
  induction p with
  | eq => exact Iff.rfl
  | unary => exact m _ _
  | binary => simp only [Sat,Recolor,e]
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | ex _ ih => exact exists_congr fun x => ih (Fin.cons x v)

abbrev IndexPalette (S : J → Type) := J ⊕ (Σ j, S j)

def IndexName (S : J → Type) (j : J) (t : S j) : IndexPalette S := .inr ⟨j,t⟩

def FlagHost (i : J) (G : Facts (S i) Unit Empty Y) (marker : Y) :
    Facts (IndexPalette S) Unit Empty Y where
  unary
    | .inl j,y => i = j ∧ marker = y
    | .inr u,y => ∃ t, (⟨i,t⟩ : Σ j, S j) = u ∧ G.unary t y
  binary := G.binary
  bit := Empty.elim

def IndexCase (j : J) (p : Sentence (S j) Unit Empty n) :
    Sentence (IndexPalette S) Unit Empty n :=
  .conj (.ex (.unary (.inl j) 0)) (Recolor (IndexName S j) p)

theorem index_case (i : J) (G : Facts (S i) Unit Empty Y) (marker : Y)
    (p : ∀ j, Sentence (S j) Unit Empty n) (v : Fin n → Y) (j : J) :
    Sat (FlagHost i G marker) (IndexCase j (p j)) v ↔ i = j ∧ Sat G (p i) v := by
  have test : Sat (FlagHost i G marker) (.ex (.unary (.inl j) 0)) v ↔ i = j :=
    ⟨fun ⟨_,h,_⟩ => h,fun e => ⟨marker,e,rfl⟩⟩
  rw [IndexCase,Sat,test]
  apply and_congr_right
  rintro rfl
  refine recolor (G := G) (H := FlagHost i G marker) (IndexName S i) rfl ?_ _ _
  intro t y
  constructor
  · rintro ⟨s,h,g⟩
    have e : s = t := eq_of_heq (Sigma.mk.inj h).2
    exact e ▸ g
  exact fun g => ⟨t,rfl,g⟩

def CasesReader (js : List J) (p : ∀ j, Sentence (S j) Unit Empty n) :
    Sentence (IndexPalette S) Unit Empty n :=
  .neg (Conjoin (fun j => .neg (IndexCase j (p j))) js)

theorem cases_reader (js : List J) (i : J) (hi : i ∈ js)
    (G : Facts (S i) Unit Empty Y) (marker : Y) (p : ∀ j, Sentence (S j) Unit Empty n)
    (v : Fin n → Y) :
    Sat (FlagHost i G marker) (CasesReader js p) v ↔ Sat G (p i) v := by
  rw [CasesReader,Sat,conjoin_sat]
  simp only [Sat,index_case,not_forall,not_not]
  exact ⟨fun ⟨_,_,_,g⟩ => g,fun g => ⟨i,hi,rfl,g⟩⟩

def CombinedReader (js : List J) (R : ∀ j, GraphReader L (S j)) :
    GraphReader L (IndexPalette S) where
  domain := CasesReader js fun j => (R j).domain
  read n r := CasesReader js fun j => (R j).read n r

theorem guarded_reader (js : List J) (i : J) (hi : i ∈ js)
    (G : Facts (S i) Unit Empty Y) (marker : Y) (R : ∀ j, GraphReader L (S j))
    {D : StructureOn L X} {f : X → Y} (ok : CorrectGraph G (R i) D f) :
    CorrectGraph (FlagHost i G marker) (CombinedReader js R) D f :=
  ⟨ok.1,fun y => (cases_reader js i hi G marker (fun j => (R j).domain) _).trans (ok.2.1 y),
    fun n r v => (cases_reader js i hi G marker (fun j => (R j).read n r) _).trans
      (ok.2.2 n r v)⟩

end SparseFO
