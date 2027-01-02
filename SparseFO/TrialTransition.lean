module
public import SparseFO.TrialStack

@[expose] public section
open Function Finset
namespace SparseFO


def fieldStep (e : EnumPlan) : {A : Type} → Feed A → (A → TrialStack) → TrialEvent × TrialStack
  | _,.save x,k => (.move,k x)
  | _,.read p q,k => (.move,.field p fun i => .field (q i) k)
  | _,.unzip n,k => (.unzip n,k n.unpair)
  | _,.parity n,k => (.parity n,k (n.bodd,n.div2))
  | _,@Feed.order I t h,k =>
    (@TrialEvent.order I t h,k (@Encodable.fintypeEquivFin I t h))
  | _,@Feed.cells I _ _ v,k => (.move,openColumns e v (e.visit I) (k ∘ receiveEntries e))
  | _,.branch b q,k => (.move,.field (q b) k)

def recordStep (e : EnumPlan) : {A : Type 1} → RecordFeed A → (A → TrialStack) → TrialEvent × TrialStack
  | _,.store x,k => (.move,k x)
  | _,.low p q,k => (.move,.field p fun i => .parse (q i) k)
  | _,.take p q,k => (.move,.parse p fun i => .parse (q i) k)
  | _,@RecordFeed.family I _ _ v,k => (.move,openRecords e v (e.visit I) (k ∘ receiveEntries e))

def forgeStep (k : Prog → TrialStack) : Forge → TrialStack
  | .lit n => .digits n 0 (fun x => k (.lit x))
  | .arg n => .digits n 0 (fun x => k (.arg x))
  | .size => k .size
  | .op o p q => .build p fun x => .build q fun y => k (.op o x y)
  | .collect p q => .build p fun x => .build q fun y => k (.collect x y)
  | .branch t p q => .build t fun z => .build p fun x => .build q fun y => k (.branch z x y)
  | .run p q => .build p fun x => .build (q x) k
  | .read p q => .field p fun x => .build (q x) k

def stageTrial : MillCase → TrialStack
  | .emit p q => .build p fun x => .build q fun y => .publish x y
  | .parse p k => .parse p fun i => .openCase (.emit (k i).1 (k i).2)

def trialStep (e : EnumPlan) : TrialStack → TrialEvent × TrialStack
  | .field p k => fieldStep e p k
  | .parse p k => recordStep e p k
  | .build p k => (.move,forgeStep k p)
  | .digits 0 b k => (.move,k b)
  | .digits (n+1) b k => (.move,.digits n (b+1) k)
  | @TrialStack.columns I t B v l k => (.move,@openColumns e I t B v l k)
  | @TrialStack.records I t B v l k => (.move,@openRecords e I t B v l k)
  | .openCase p => (.move,stageTrial p)
  | .publish _ _ | .retired => (.move,.retired)

def trialDelivery (e : EnumPlan) (s : TrialStack) : (Prog × Prog) ⊕ TrialStack :=
  match s with
  | .publish x y => .inl (x,y)
  | _ => .inr (trialStep e s).2

end SparseFO
