module
public import SparseFO.PoolStability

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

inductive Parcel (X : Type) : Type where
  | real (x : X)
  | num (n : ℕ)
  | link (a b : Parcel X)

abbrev Depot (X : Type) := ℕ × ℕ × Parcel X
abbrev UniverseAt (X : Type) := X ⊕ Depot X

variable {X I : Type} {n : ℕ}

def PoolOrigin (X : Type) : Depot X := (0,0,.num 0)

def LevelAt : UniverseAt X → ℕ
  | .inl _ => 0
  | .inr p => p.1

def Packet : UniverseAt X → Parcel X
  | .inl x => .real x
  | .inr (m,k,z) => .link (.num m) (.link (.num k) z)

theorem packet_inj : Injective (Packet (X := X)) := by
  rintro (x|⟨m,k,z⟩) (y|⟨a,b,w⟩) <;> simp [Packet]

def ParcelRow : (n : ℕ) → (Fin n → UniverseAt X) → Parcel X
  | 0,_ => .num 0
  | n+1,v => .link (Packet (v 0)) (ParcelRow n (v ∘ Fin.succ))

theorem row_packet (n : ℕ) : Injective (ParcelRow (X := X) n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro v w e
    rw [ParcelRow,ParcelRow] at e
    obtain ⟨h,t⟩ := Parcel.link.inj e
    exact funext (Fin.cases (packet_inj h) (fun i => congrFun (ih t) i))

def Packed [Fintype I] (v : I → UniverseAt X) : Parcel X :=
  ParcelRow _ (v ∘ (Fintype.equivFin I).symm)

theorem packed_inj [Fintype I] : Injective (Packed (X := X) (I := I)) := by
  intro v w e
  have h := row_packet _ e
  exact funext fun j => by simpa using congrFun h (Fintype.equivFin I j)

def FreshSlot (n : ℕ) (z : Parcel X) : UniverseAt X := .inr (n+1,0,z)

def MakeRoom (n : ℕ) (B : Set (Parcel X)) : UniverseAt X → UniverseAt X
  | .inl x => .inl x
  | .inr (m,j,z) => if m = n+1 ∧ z ∈ B then .inr (m,j+1,z) else .inr (m,j,z)

theorem room_inj (n : ℕ) (B : Set (Parcel X)) : Injective (MakeRoom n B) := by
  rintro (x|⟨m,k,z⟩) (y|⟨a,b,w⟩) <;> simp only [MakeRoom] <;> (try split_ifs) <;> grind

theorem room_level (n : ℕ) (B : Set (Parcel X)) (x : UniverseAt X) :
    LevelAt (MakeRoom n B x) = LevelAt x := by
  rcases x with _|⟨m,j,z⟩
  · rfl
  rw [MakeRoom]
  split <;> rfl

theorem room_fix (B : Set (Parcel X)) {x : UniverseAt X} (t : LevelAt x ≤ n) :
    MakeRoom n B x = x := by
  rcases x with _|⟨m,j,z⟩
  · rfl
  change m ≤ n at t
  rw [MakeRoom,ite_eq_right (by omega)]

theorem room_away {B : Set (Parcel X)} {z : Parcel X} (h : z ∈ B) (x : UniverseAt X) :
    FreshSlot n z ≠ MakeRoom n B x := by
  rcases x with _|⟨m,j,w⟩
  · exact fun e => nomatch e
  rw [MakeRoom]
  unfold FreshSlot
  split <;> grind

theorem room_cover (n : ℕ) (B : Set (Parcel X)) (x : UniverseAt X) :
    (∃ w, MakeRoom n B w = x) ∨ ∃ z ∈ B, FreshSlot n z = x := by
  rcases x with x|⟨m,j,z⟩
  · exact Or.inl ⟨.inl x,rfl⟩
  by_cases e : m = n+1 ∧ z ∈ B
  · obtain ⟨rfl,t⟩ := e
    cases j with
    | zero => exact Or.inr ⟨_,t,rfl⟩
    | succ j => exact Or.inl ⟨.inr (_,j,z),ite_eq_left ⟨rfl,t⟩⟩
  exact Or.inl ⟨.inr (m,j,z),ite_eq_right e⟩

end
end SparseFO
