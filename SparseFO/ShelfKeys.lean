module
public import Mathlib.Logic.Equiv.Finset
public import SparseFO.FeedRecords
public import SparseFO.PrefixLanguage
public import SparseFO.ZEmit

@[expose] public section
open Function Finset
namespace SparseFO

/-- Only the finite vocabulary is supplied at the root. -/
class ShelfKeys (L : ℕ → Type) where
  count : ℕ
  names : SymbolSet L ≃ Fin count

variable {L : ℕ → Type} {T : Type} {n : ℕ}

def splitKeys (L : ℕ → Type) : SymbolSet L ≃ L 0 ⊕ PositiveSymbols L where
  toFun
    | ⟨0,r⟩ => .inl r
    | ⟨n+1,r⟩ => .inr ⟨n,r⟩
  invFun
    | .inl r => ⟨0,r⟩
    | .inr ⟨n,r⟩ => ⟨n+1,r⟩
  left_inv := by rintro ⟨(_|n),r⟩ <;> rfl
  right_inv := by rintro (r|⟨n,r⟩) <;> rfl

def classKeys (L : ℕ → Type) (n : ℕ) : SymbolSet L → Option (L n)
  | ⟨k,r⟩ => if h : k = n then some (h ▸ r) else none

@[instance_reducible] def listKeys {A : Type} [Encodable A] {k : ℕ} (read : Fin k → Option A)
    (full : ∀ x, ∃ i, read i = some x) : Fintype A :=
  letI := Encodable.decidableEqOfEncodable A
  Fintype.ofList ((List.finRange k).filterMap read) (fun x => by
    obtain ⟨i,h⟩ := full x
    exact List.mem_filterMap.mpr ⟨i,List.mem_finRange _,h⟩)

variable [ShelfKeys L]

abbrev shelfIndex (L : ℕ → Type) [ShelfKeys L] : SymbolIndex L :=
  ⟨fun i => (ShelfKeys.names i).val, fun _ _ h => ShelfKeys.names.injective (Fin.ext h)⟩

scoped instance (priority := 1100) shelfEnc : Encodable (Σ n, L n) :=
  canonicalIndex (ShelfKeys.names (L := L))

scoped instance shelfParse : ReadableKey (Σ n, L n) :=
  canonicalReader (ShelfKeys.names (L := L))

scoped instance (priority := 1100) shelfAll : Fintype (SymbolSet L) :=
  Fintype.ofEquiv _ (ShelfKeys.names (L := L)).symm

@[instance_reducible] def atEnc (L : ℕ → Type) [ShelfKeys L] (n : ℕ) : Encodable (L n) :=
  Encodable.ofLeftInjection (fun r => (⟨n,r⟩ : SymbolSet L)) (classKeys L n)
    (by intro r; simp [classKeys])

@[instance_reducible] def atKeys (L : ℕ → Type) [ShelfKeys L] (n : ℕ) : Fintype (L n) :=
  letI := atEnc L n
  listKeys (classKeys L n ∘ ShelfKeys.names.symm) fun x =>
    ⟨ShelfKeys.names ⟨n,x⟩,by rw [comp_apply,Equiv.symm_apply_apply]; simp [classKeys]⟩

scoped instance (priority := 1100) shelfZero : Fintype (L 0) := atKeys L 0
scoped instance (priority := 1100) shelfZeroEnc : Encodable (L 0) := atEnc L 0

def positiveRead (L : ℕ → Type) : SymbolSet L → Option (PositiveSymbols L) :=
  Sum.elim (fun _ => none) some ∘ splitKeys L

scoped instance (priority := 1100) shelfPosEnc : Encodable (PositiveSymbols L) :=
  Encodable.ofLeftInjection (fun i => (splitKeys L).symm (.inr i)) (positiveRead L)
    (by intro i; simp [positiveRead])

scoped instance (priority := 1100) shelfPos : Fintype (PositiveSymbols L) :=
  listKeys (positiveRead L ∘ ShelfKeys.names.symm) fun x =>
    ⟨ShelfKeys.names ((splitKeys L).symm (.inr x)),by simp [positiveRead]⟩

theorem shelf_fibers (L : ℕ → Type) [ShelfKeys L] (n : ℕ) : Finite (L n) := by
  let _ := atKeys L n
  infer_instance

/-- Each nonempty mask is enumerated once for its input letter. -/
abbrev ExtensionKey (L : ℕ → Type) (T : Type) :=
  Bool ⊕ T ⊕ Σ s : SymbolSet L, {J : Finset (Fin s.1) // J.Nonempty}

def extensionKey (L : ℕ → Type) (T : Type) :
    SymbolSet (StepSymbol L T) ≃ ExtensionKey L T where
  toFun
    | ⟨_,.old⟩ => .inl true
    | ⟨_,.edge⟩ => .inl false
    | ⟨_,.color t⟩ => .inr (.inl t)
    | ⟨_,.cut r J h⟩ => .inr (.inr ⟨⟨_,r⟩,J,h⟩)
  invFun
    | .inl true => ⟨_,.old⟩
    | .inl false => ⟨_,.edge⟩
    | .inr (.inl t) => ⟨_,.color t⟩
    | .inr (.inr ⟨⟨_,r⟩,J,h⟩) => ⟨_,.cut r J h⟩
  left_inv := by rintro ⟨n,r⟩; cases r <;> rfl
  right_inv := by rintro ((_ | _) | (t | ⟨⟨n,r⟩,J,h⟩)) <;> rfl

@[instance_reducible] def extensionKeys (L : ℕ → Type) [ShelfKeys L] (T : Type) [Fintype T] [Encodable T] :
    ShelfKeys (StepSymbol L T) :=
  ⟨_,(extensionKey L T).trans Encodable.fintypeEquivFin⟩

def portInkCode {U B N : Type} : Tag U B N ≃ (Bool ⊕ B ⊕ B ⊕ U ⊕ N) where
  toFun
    | .base => .inl false
    | .marker => .inl true
    | .left b => .inr (.inl b)
    | .right b => .inr (.inr (.inl b))
    | .data u => .inr (.inr (.inr (.inl u)))
    | .truth z => .inr (.inr (.inr (.inr z)))
  invFun
    | .inl false => .base
    | .inl true => .marker
    | .inr (.inl b) => .left b
    | .inr (.inr (.inl b)) => .right b
    | .inr (.inr (.inr (.inl u))) => .data u
    | .inr (.inr (.inr (.inr z))) => .truth z
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ((_ | _) | (_ | (_ | (_ | _)))) <;> rfl

scoped instance portInkEnc {U B N : Type} [Encodable U] [Encodable B] [Encodable N] :
    Encodable (Tag U B N) := Encodable.ofEquiv _ portInkCode

end SparseFO
