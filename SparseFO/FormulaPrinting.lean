module
public import SparseFO.FormulaAssembler
public import SparseFO.BitSearchRun

@[expose] public section
open Function Encodable Finset
namespace SparseFO
variable {L : ℕ → Type} (c : SymbolIndex L)

/-- Generate a word directly from a wiring. The count includes even
substitution nodes which do not add a connective to the final test. -/
def printWiring : {P V : Type} → {p : RealFO L P V} →
    Wiring p → (P → List ℕ) → (V → ℕ) → List FormOp
  | _,_,_,@Wiring.eq _ _ _ i j,_,f => equalOps (f i) (f j)
  | _,_,_,@Wiring.atom _ _ _ _ r v,_,f => relationOps (c ⟨_,r⟩) (List.ofFn (f ∘ v))
  | _,_,_,@Wiring.mark _ _ _ i j,m,f =>
    blockOps (fun k => equalOps (f j) k ++ [.invert]) (m i) ++ [.invert]
  | _,_,_,.neg d,m,f => printWiring d m f ++ [.invert]
  | _,_,_,.conj d e,m,f => printWiring d m f ++ printWiring e m f ++ [.meet]
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d,m,f =>
    blockOps (fun j => printWiring (d j) m f)
      ((List.finRange (Fintype.card J)).map fintypeEquivFin.symm)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d,m,f =>
    printWiring d (fun i => (m i).map (Fintype.card J + ·)) (NumberBlock f) ++
      List.replicate (Fintype.card J) .existsOne
  | _,_,_,@Wiring.subst _ _ _ _ _ g h _ d,m,f => .rename :: printWiring d (m ∘ g) (f ∘ h)

theorem print_wiring {P V : Type} {p : RealFO L P V}
    (d : Wiring p) (m : P → List ℕ) (f : V → ℕ) :
    BuildsForm (printWiring c d m f) (WiredCode c d m f) := by
  induction d with
  | eq => exact equal_ops _ _
  | atom => exact relation_ops _ _
  | mark =>
    rw [printWiring,WiredCode]
    exact invert_ops (block_ops _ (fun k => invert_ops (equal_ops _ k)))
  | neg _ ih => exact invert_ops (ih _ _)
  | conj _ _ ih jh => exact meet_ops (ih _ _) (jh _ _)
  | allOf _ ih => rw [printWiring,WiredCode]; exact block_ops _ (fun j => ih j _ _)
  | ex _ ih => rw [printWiring,WiredCode]; exact exists_ops _ (ih _ _)
  | subst _ ih =>
    rw [printWiring,WiredCode]
    intro s
    exact ih _ _ s

def packOp : FormOp → Bool × Bool × Bool
  | .tick => (false,false,false)
  | .push => (false,false,true)
  | .equal => (false,true,false)
  | .relation => (false,true,true)
  | .invert => (true,false,false)
  | .meet => (true,false,true)
  | .existsOne => (true,true,false)
  | .rename => (true,true,true)

def unpackOp : Bool → Bool → Bool → FormOp
  | false,false,false => .tick
  | false,false,true => .push
  | false,true,false => .equal
  | false,true,true => .relation
  | true,false,false => .invert
  | true,false,true => .meet
  | true,true,false => .existsOne
  | true,true,true => .rename

def packForms (p : List FormOp) :=
  p.flatMap fun j => let t := packOp j; [t.1,t.2.1,t.2.2]

def parseForms (s : FormState) : List Bool → FormState
  | a::b::c::l => parseForms (formStep s (unpackOp a b c)) l
  | _ => s

theorem parse_forms (p : List FormOp) (s : FormState) :
    parseForms s (packForms p) = formRun s p ∧ (packForms p).length = 3*p.length := by
  induction p generalizing s with
  | nil => simp [parseForms,packForms,formRun]
  | cons j p ih =>
    have e : unpackOp (packOp j).1 (packOp j).2.1 (packOp j).2.2 = j := by cases j <;> rfl
    have pe : packForms (j::p) = (packOp j).1::(packOp j).2.1::(packOp j).2.2::packForms p := rfl
    rw [pe,parseForms,e,(ih _).1]
    simp only [List.length_cons,(ih s).2,Nat.mul_succ]
    exact ⟨rfl,trivial⟩

def installForm (p : List FormOp) := printBits bitLiteral (packForms p)

def installed (p : List FormOp) :=
  let s := pulseRun (fun _ => false) blankBits (installForm p)
  (parseForms ⟨0,[],[]⟩ s.out.reverse).forms.headD (.eq 0 0)

theorem installed_form {p : List FormOp} {z : FormulaCode} (h : BuildsForm p z) :
    installed p = z ∧ (installForm p).length ≤ 9*p.length := by
  constructor
  · have eq : RunBits (fun _ => false) ∘ bitLiteral = id :=
      funext fun i => (bit_literal _ i).1
    simp only [installed,blankBits,installForm,print_bits,eq,List.map_id,List.append_nil,
      List.reverse_reverse,(parse_forms _ _).1,h []]
    rfl
  apply (print_length bitLiteral (packForms p) (fun y => (bit_literal (fun _ => false) y).2)).trans
  rw [(parse_forms p ⟨0,[],[]⟩).2]; omega

end SparseFO
