module
public import SparseFO.FeedGate

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable (L : ℕ → Type) [Encodable (Σ n, L n)]
  [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)]

def frameRead : Option SchemeFrame → Option (Installer L)
  | none => none
  | some (t,w,u,b,n) => (decode (α := WrittenData L t u b) n).bind (mountData w)

def parseFile (n : ℕ) := frameRead L (decode n)

def putFrame [ReadableKey (Σ n, L n)] : (x : Option SchemeFrame) → Stock (frameRead L x)
  | none => .store none
  | some (t,w,u,b,n) =>
    (feedWritten L t u b n).openField (f := fun z => z.bind (mountData w)) fun
      | some z => putData w z
      | none => .store none

def putFile [ReadableKey (Σ n, L n)] (n : ℕ) : Stock (parseFile L n) :=
  (readKey SchemeFrame n).openField (putFrame L)

theorem file_none (n : ℕ) (e : ParseScheme L n = none) : parseFile L n = none := by
  unfold ParseScheme at e
  unfold parseFile
  split at e
  · next h => rw [h]; rfl
  next t w u b k h =>
    rw [h,frameRead]
    split at e
    · next he => rw [he]; rfl
    next z he => rw [he,Option.bind_some]; exact not_mounted z e

def decodePart {t u b : ℕ} (w : ℕ) (v : Option (WrittenData L t u b)) :=
  match id v with
  | none => none
  | some a => DecodeWritten L w a

@[instance_reducible] def partProof {t u b : ℕ} (w : ℕ) (v : Option (WrittenData L t u b))
    (G : SchemeData L) (e : decodePart L w v = some G) : SchemeWiring G := by
  unfold decodePart at e
  split at e
  · contradiction
  next => rename_i z he; exact wireWritten z G e

def decodeFrame (v : Option SchemeFrame) :=
  match id v with
  | none => none
  | some (t,w,u,b,z) => match (decode z : Option (WrittenData L t u b)) with
    | none => none
    | some a => DecodeWritten L w a

@[instance_reducible] def frameProof (v : Option SchemeFrame) (G : SchemeData L)
    (e : decodeFrame L v = some G) : SchemeWiring G := by
  unfold decodeFrame at e
  split at e
  · contradiction
  split at e
  · contradiction
  next _ _ _ _ _ _ z _ => exact wireWritten z G e

omit [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)] in
theorem part_some {t u b : ℕ} (w : ℕ) (v : Option (WrittenData L t u b)) (G : SchemeData L)
    (e : decodePart L w v = some G) :
    v.bind (mountData w) = some ⟨G,partProof L w v G e⟩ := by
  cases v with
  | none => contradiction
  | some z => exact was_mounted z G e

theorem frame_some (v : Option SchemeFrame) (G : SchemeData L) (e : decodeFrame L v = some G) :
    frameRead L v = some ⟨G,frameProof L v G e⟩ := by
  rcases v with _|⟨t,w,u,b,j⟩
  · contradiction
  exact part_some L w (t := t) (u := u) (b := b) (decode j) G e

set_option maxHeartbeats 1200000 in
theorem file_some (n : ℕ) (G : SchemeData L) (e : ParseScheme L n = some G) :
    parseFile L n = some ⟨G,wireParsed n G e⟩ := by
  rw [show parseFile L n = frameRead L (decode n) from rfl,frame_some L (decode n) G e]
  refine congrArg (fun x : SchemeWiring G => some (⟨G,x⟩ : Installer L)) ?_
  unfold frameProof wireParsed
  simp only [id]
  rfl

end SparseFO
