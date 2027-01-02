module
public import SparseFO.FeedFrame

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} [Encodable (Σ n, L n)]
  [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)]
  {w : ℕ} (a : Fits L w)

def installProduct (n : ℕ) : Installer L := ⟨_,wireProduct a n⟩

def selectFile : Option (ℕ ⊕ ℕ) → Installer L
  | some (.inl n) => installProduct a n
  | some (.inr n) => (parseFile L n).getD (installProduct a 0)
  | none => installProduct a 0

@[instance_reducible] def optionalProof (y : Option (SchemeData L))
    (v : ∀ G, y = some G → SchemeWiring G) : SchemeWiring (y.getD (ProductScheme a 0)) := by
  change SchemeWiring ((id y).getD (ProductScheme a 0))
  cases e : id y with
  | none => exact wireProduct a 0
  | some G => exact v G e

def mainChoice (z : Option (ℕ ⊕ ℕ)) : SchemeData L :=
  match id z with
  | some (.inl n) => ProductScheme a n
  | some (.inr n) => (ParseScheme L n).getD (ProductScheme a 0)
  | none => ProductScheme a 0

@[instance_reducible] def choiceProof (x : Option (ℕ ⊕ ℕ)) :
    SchemeWiring (mainChoice a x) := by
  unfold mainChoice
  split
  · exact wireProduct a _
  · next j _ => exact optionalProof a (ParseScheme L j) (wireParsed j)
  exact wireProduct a 0

omit [Encodable (Σ n, L n)] in
theorem optional_checked (y : Option (SchemeData L)) (v : ∀ G, y = some G → SchemeWiring G)
    (p : Option (Installer L)) (bad : y = none → p = none)
    (ok : ∀ G e, p = some ⟨G,v G e⟩) :
    p.getD (installProduct a 0) = (⟨_,optionalProof a y v⟩ : Installer L) := by
  cases y with
  | none => rw [bad rfl]; rfl
  | some G => rw [ok G rfl]; rfl

theorem choice_checked (x : Option (ℕ ⊕ ℕ)) :
    selectFile a x = (⟨_,choiceProof a x⟩ : Installer L) := by
  rcases x with _|n|n
  · rfl
  · rfl
  rw [selectFile]
  rw [optional_checked a (ParseScheme L n) (wireParsed n) (parseFile L n)
    (file_none L n) (file_some L n)]
  rfl

set_option maxHeartbeats 1200000 in
theorem selected_file (n : ℕ) :
    selectFile a (decode n) = (⟨_,wireSchedule a n⟩ : Installer L) :=
  by
    rw [choice_checked]
    congr 1

def readSchedule [ReadableKey (Σ n, L n)] (n : ℕ) :
    Stock (⟨_,wireSchedule a n⟩ : Installer L) :=
  ((readKey (ℕ ⊕ ℕ) n).openField (f := selectFile a) fun
    | none => .store (installProduct a 0)
    | some (.inl j) => .store (installProduct a j)
    | some (.inr j) => (putFile L j).map (fun u => u.getD (installProduct a 0))).change
      (selected_file a n)

end SparseFO
