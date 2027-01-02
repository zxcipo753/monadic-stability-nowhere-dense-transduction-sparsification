module
public import SparseFO.RackRecursion

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {m k w : ℕ}

def AtMostOrder (L : ℕ → Type) (n : ℕ) : Structures L :=
  fun X _ => Finite X ∧ Nat.card X ≤ n

theorem bounded_input (L : ℕ → Type) (n : ℕ) : StableInput (AtMostOrder L n) := by
  refine ⟨fun _ _ mem => mem.1, bounds_to_half ?_⟩
  intro P _ f
  refine ⟨n+1,?_⟩
  rintro X D ⟨fin,h⟩ M ⟨a,b,t⟩
  have one : Injective (fun i => a i 0) :=
    fun i j e => ladder_injective t (funext fun r => by rw [Subsingleton.elim r 0]; exact e)
  have z := Nat.card_le_card_of_injective _ one
  rw [Nat.card_fin] at z
  omega

variable [PagePlan]

theorem rack_halts (a : Fits L (k+1)) (D : InputFamily L m) :
    ∃ r t, rackProgram k L a m D r t ∧ Represents a D r := by
  have mem : AtMostOrder L m _ (inputFamily D) := ⟨inferInstance,le_of_eq (Nat.card_fin _)⟩
  obtain ⟨_,_,h⟩ := recursive_racks a (bounded_input L m) 1 one_pos
  obtain ⟨r,t,g,p,_⟩ := h m D (own_piece mem)
  exact ⟨r,t,g,p⟩

theorem rack_sound (a : Fits L (k+1)) {D : InputFamily L m} {r : RackOutput a m} {t : ℕ}
    (run : rackProgram k L a m D r t) : Represents a D r := by
  obtain ⟨u,s,h,p⟩ := rack_halts a D
  obtain ⟨rfl,rfl⟩ := rack_unique k L a _ _ _ _ _ _ run h
  exact p

theorem all_rack_times (a : Fits L (k+1)) (p : StableInput K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      ∀ r t, rackProgram k L a m D r t → (t:ℝ) ≤ C*((m:ℝ)+2)^((k:ℝ)+3+ε) := by
  obtain ⟨C,c,h⟩ := recursive_racks a p ε pos
  refine ⟨C,c,?_⟩
  intro m D mem r t run
  obtain ⟨u,s,f,_,b⟩ := h m D (own_piece mem)
  obtain ⟨rfl,rfl⟩ := rack_unique k L a _ _ _ _ _ _ run f
  exact b

theorem dense_rack_time (a : Fits L (k+1)) (p : StableInput K) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m (D : InputFamily L m), K _ (inputFamily D) →
      ∀ r t, rackProgram k L a m D r t → ∀ l : ℕ, m^(k+2) ≤ l →
        (t:ℝ) ≤ B*((l:ℝ)+2)^(1+1/((k:ℝ)+2)+ε) := by
  have hp : 0 < k+2 := by omega
  have b : (0:ℝ) < ↑(k+2) := by exact_mod_cast hp
  obtain ⟨C,c,h⟩ := all_rack_times a p (mul_pos b pos)
  refine ⟨C*((3:ℝ)^(k+2))^((1:ℝ)+1/((k:ℝ)+2)+ε),by positivity,?_⟩
  intro m D mem r t run l len
  have u := h m D mem r t run
  rw [show (k:ℝ)+3 = (↑(k+2):ℝ)+1 by push_cast; ring] at u
  simpa only [Nat.cast_add,Nat.cast_ofNat] using dense_conversion hp len pos c u

theorem rack_direct (a : Fits L (k+1)) {D : InputFamily L m} {r : RackOutput a m} {t : ℕ}
    (run : rackProgram k L a m D r t) :
    (millSearch (shelfIndex L) a D).1 = r.1 := by
  have ok := (rack_sound a run).1
  have mem : AtMostOrder L m _ (inputFamily D) := ⟨inferInstance,le_of_eq (Nat.card_fin _)⟩
  have p := bounded_input L m
  obtain ⟨_,_,_,emp,full⟩ := stable_mill (shelfIndex L) a p.fin p.low
  cases m with
  | zero =>
    rw [(emp D).1]
    exact selected_unique (D := inputFamily D) (.inl ⟨inferInstance,rfl⟩) ok
  | succ m =>
    obtain ⟨_,f,e,_⟩ := full _ D mem 0 rfl
    exact e.trans (selected_unique (.inr ⟨⟨0⟩,_,f,rfl⟩) ok)

def CommonReadout (a : Fits L w) (cut : ℕ) (D : InputFamily L m) (r : RackOutput a m) :=
  ∃ h : r.1 < cut+2,
    let i : Fin (cut+2) := ⟨r.1,h⟩
    CorrectGraph (FlagHost (S := fun j : Fin (cut+2) => rackTags a j) i r.2.graph r.2.marker)
      (SharedReader (WithEmpty (UniversalSchedule a)) (cut+1)) (inputFamily D) r.2.point

omit [PagePlan] in
theorem rack_readout (a : Fits L w) {cut : ℕ} {D : InputFamily L m} {r : RackOutput a m}
    (common : CommonDecoder (UniversalSchedule a) cut K)
    (mem : K _ (inputFamily D)) (rep : Represents a D r) :
    CommonReadout a cut D r := by
  obtain ⟨i,_,_,eq⟩ := common.2.2.2 _ _ mem
  have h : r.1 < cut+2 := (eq _ rep.1) ▸ i.isLt
  let z : Fin (cut+2) := ⟨r.1,h⟩
  exact ⟨h,guarded_reader (S := fun j : Fin (cut+2) => rackTags a j) _ z
    (List.mem_finRange _) _ _ (fun j => rackReader a j) (rack_read rep)⟩

end SparseFO
