module
public import SparseFO.RoutedOutput

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m n : ℕ} {Y T : Type}

def findSource [DecidableEq Y] (p : Fin m → Y) (y : Option Y) :=
  (List.finRange m).find? (fun x => decide (y = some (p x)))

theorem find_source [DecidableEq Y] {p : Fin m → Y} (h : Injective p)
    (y : Option Y) (x : Fin m) : findSource p y = some x ↔ y = some (p x) := by
  constructor
  · intro e
    unfold findSource at e
    have j := List.find?_some e
    exact of_decide_eq_true j
  intro e
  have t : (findSource p y).isSome = true := List.find?_isSome.mpr ⟨x,List.mem_finRange _,
    decide_eq_true e⟩
  obtain ⟨j,u⟩ := Option.isSome_iff_exists.mp t
  unfold findSource at u
  have a := List.find?_some u
  have b : y = some (p j) := of_decide_eq_true a
  exact u.trans (congrArg some (h (Option.some.inj (b.symm.trans e))))

def findSources [DecidableEq Y] (p : Fin m → Y) (encode : Y ≃ Fin n) :=
  let v := portVector fun i => findSource p (some (encode.symm i))
  fun y : Option Y => y.bind fun t => v (encode t)

theorem find_sources [DecidableEq Y] {p : Fin m → Y} (h : Injective p) (encode : Y ≃ Fin n)
    (y : Option Y) (x : Fin m) : findSources p encode y = some x ↔ y = some (p x) := by
  cases y with
  | none => simp [findSources]
  | some y =>
    simp only [findSources,port_vector,Option.bind_some,Equiv.symm_apply_apply]
    exact find_source h _ _

abbrev SliceBits (L : ℕ → Type) (m : ℕ) :=
  ∀ n, L n → (Fin n → Option (Fin m)) → Bool

def sliceRead (a : SliceBits L m) (back : Option Y → Option (Fin m))
    (r : L n) (J : Finset (Fin n)) (v : OldPosition J → Option Y) :=
  if h : ∀ i, (back (v i)).isSome = true then
    a _ r (spliceTuple J (fun i => (back (v i)).get (h i)))
  else false

theorem child_slice_read {p : Fin m → Y} (a : SliceBits L m) (back : Option Y → Option (Fin m))
    (ok : ∀ y x, back y = some x ↔ y = some (p x)) (r : L n) (J : Finset (Fin n))
    (v : OldPosition J → Option Y) :
    sliceRead a back r J v = true ↔
      ∃ w, (∀ i, v i = some (p (w i))) ∧ a _ r (spliceTuple J w) = true := by
  rw [sliceRead]
  constructor
  · split
    next h =>
      intro t
      exact ⟨_,fun i => (ok _ _).mp (Option.some_get (h i)).symm,t⟩
    simp
  rintro ⟨w,g,t⟩
  have u (i) := (ok _ _).mpr (g i)
  have h (i) : (back (v i)).isSome = true := by rw [u]; rfl
  rw [dite_eq_left h]
  have z : (fun i => (back (v i)).get (h i)) = w :=
    funext fun i => Option.some.inj ((Option.some_get (h i)).trans (u i))
  rw [z,t]

end SparseFO
