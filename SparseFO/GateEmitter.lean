module
public import SparseFO.TrackCosts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}

abbrev Request (L : ℕ → Type) (m : ℕ) := Circuit (InputBit L m)

def wireDown : Request L m → Circuit ℕ
  | .truth => .truth
  | .atom b => .atom (wiredPos b.1 b.2)
  | .neg p => .neg (wireDown p)
  | .both p q => .both (wireDown p) (wireDown q)

/-- Prepend an excursion to the current continuation, one move in
each direction per tick of the unary address. -/
def emitWalk : ℕ → List Pulse → List Pulse × ℕ
  | 0,t => (.copy::t,2)
  | i+1,t =>
    let p := emitWalk i (.left::t)
    (.right::p.1,p.2+3)

theorem emit_walk (i : ℕ) (t : List Pulse) :
    emitWalk i t = (walkCode i ++ t,3*i+2) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [emitWalk,ih,walkCode,walkCode,List.replicate_succ,
      List.replicate_succ' (n := i) (a := Pulse.left)]
    simp only [List.cons_append,List.append_assoc,Prod.mk.injEq]
    exact ⟨rfl,by omega⟩

/-- Compile into a continuation. Both children share the same output
buffer and no emitted instruction is copied to join two pieces. -/
def emitGate : Request L m → List Pulse → List Pulse × ℕ
  | .truth,t => (.one::t,2)
  | .atom b,t =>
    let s := wireSearch b.1 b.2
    let r := emitWalk s.1 t
    (r.1,s.2 + (keyTrack (serialKey b)).length + r.2 + 2)
  | .neg p,t =>
    let r := emitGate p (.flip::t)
    (r.1,r.2+2)
  | .both p q,t =>
    let r := emitGate q (.meet::t)
    let l := emitGate p r.1
    (l.1,l.2+r.2+3)

def gateFactor (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (w : ℕ) :=
  ((locateLimit L w).plus (trackLimit L w)).plus (.fixed 6)

theorem emit_gate (a : Fits L w) (p : Request L m) (t : List Pulse) :
    let q := bitCode (wireDown p)
    (emitGate p t).1 = q ++ t ∧
    (emitGate p t).2 ≤ (gateFactor L w).atSize m * q.length := by
  let f := (gateFactor L w).atSize m
  have u : (locateLimit L w).atSize m + (trackLimit L w).atSize m + 6 ≤ f :=
    loops_plus (loops_plus le_rfl le_rfl) (loops_fixed _ _)
  have low : 6 ≤ f := by omega
  induction p generalizing t with
  | truth =>
    change _ ∧ 2 ≤ f * 1
    exact ⟨rfl,by omega⟩
  | atom b =>
    have l := wire_search a b.1 b.2
    have s := track_length a b
    simp only [emitGate,emit_walk,wireDown,bitCode,wiredPos,walkCode,
      List.length_append,List.length_replicate,List.length_singleton]
    refine ⟨trivial,?_⟩
    simp only [Nat.mul_add,Nat.mul_one]
    have h := Nat.mul_le_mul_right (wireSearch b.1 b.2).1 low
    unfold f at *
    omega
  | neg p ih =>
    obtain ⟨r,v⟩ := ih (.flip::t)
    simp only [emitGate,wireDown,bitCode,r,List.append_assoc,List.singleton_append,
      List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one]
    exact ⟨trivial,by unfold f at *; omega⟩
  | both p q ih jh =>
    obtain ⟨r,v⟩ := jh (.meet::t)
    obtain ⟨b,z⟩ := ih (bitCode (wireDown q) ++ .meet::t)
    simp only [emitGate,wireDown,bitCode,b,r,List.append_assoc,List.singleton_append,
      List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨trivial,by unfold f at *; omega⟩

end SparseFO
