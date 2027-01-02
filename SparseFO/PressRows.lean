module
public import SparseFO.PressBank

@[expose] public section
open Function Finset
namespace SparseFO


variable {n C : ℕ} {I : Type}

theorem press_names (n : ℕ) (d : BitStore) :
    (unpackMask n d).out = visibleNames (readSet n d) := by
  rw [(unpack_mask n d).1]
  apply List.filter_congr
  intro i _
  simp [readSet,pickNames,MaskOp.eval,vector_read]

def pressSlots (x : Fin n) (d : BitStore)
    (f : Fin n → Press n (CellMux I (PinCode n))) : Press n (Assembly n I) :=
  (unpackMask n d).thenDo fun l => (f x).join (spool f l) PanelCode.put

noncomputable def sockets (z : CellMux I (PinCode n)) := gateVisits (fun _ => 0) z

theorem press_slots (x : Fin n) (d : BitStore) (f : Fin n → Press n (CellMux I (PinCode n)))
    (g : Fin n → CellMux I (PinCode n)) (h : ∀ i, (f i).out = g i ∧ (f i).cost ≤ C*sockets (g i))
    (big : 2*n+4 ≤ C) : Makes C 0 (pressSlots x d f) (putSlots x (readSet n d) g) := by
  let l := visibleNames (readSet n d)
  have r : (l.map (fun i => (f i).cost+1)).sum ≤
      C*(l.map (fun i => 1+sockets (g i))).sum := by
    apply feed_visits
    intro i
    rw [mul_add,mul_one]
    have := (h i).2
    omega
  simp only [Makes,pressSlots,press_result,press_names,join_result,spool_result,fun i => (h i).1,
    press_cost,(unpack_mask n d).2,join_cost,spool_cost,putSlots]
  refine ⟨trivial,?_⟩
  rw [positions,panelVisits,List.map_map]
  change _ ≤ 0+C*(1+(1+sockets (g x))+(l.map (fun i => 1+sockets (g i))).sum)
  rw [mul_add,mul_add,mul_add,mul_one]
  have := (h x).2
  unfold l at *
  omega

theorem wire_sockets (t : SourcePin n I) : sockets (.wire t) = 2 := by
  cases t <;> rfl

theorem mux_sockets (t : SourcePin n I) (p q : CellMux I (PinCode n)) :
    sockets (.mux t p q) = 2+sockets p+sockets q := by
  cases t <;> rfl

abbrev PinJobs (n : ℕ) (J I : Type) := J → Fin n → Press n (SourcePin n I)

def PinBudget {J : Type} (C : ℕ) (w : PinJobs n J I) (f : PinMap n J I) :=
  ∀ j i, (w j i).out = f j i ∧ (w j i).cost ≤ C

def pressWire (a : Press n (SourcePin n I)) :=
  a.thenDo fun t => deposit (CellMux.wire t)

theorem press_wire (a : Press n (SourcePin n I)) (t : SourcePin n I)
    (h : a.out = t ∧ a.cost ≤ C) (big : 1 ≤ C) :
    (pressWire a).out = .wire t ∧ (pressWire a).cost ≤ C*sockets (.wire t) := by
  rw [pressWire,press_result,put_read,h.1,press_cost,put_cost,wire_sockets]
  exact ⟨rfl,by have := h.2; omega⟩

def coldPins (n : ℕ) (I : Type) : PinJobs n I I := fun j x => deposit (.get j (.input x))

theorem cold_pins (h : 1 ≤ C) : PinBudget C (coldPins n I) (externalPins n I) :=
  fun _ _ => ⟨rfl,h⟩

end SparseFO
