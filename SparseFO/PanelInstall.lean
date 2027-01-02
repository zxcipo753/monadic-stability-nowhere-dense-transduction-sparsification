module
public import SparseFO.PanelTraffic

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

theorem link_mass (c : CellMux P (PinCode n)) : cellMass (linkCell c) = cellMass c := by
  induction c with
  | wire => rfl
  | mux _ _ _ a b => rw [linkCell,cellMass,cellMass,a,b]

theorem load_mass (p : Assembly n P) : panelMass (loadPanel p) = panelMass p := by
  induction p with
  | put => simp only [loadPanel,panelMass,link_mass,List.map_map,comp_def]
  | fetch => simp only [loadPanel,panelMass,List.length_map]
  | bank _ _ _ ih tail => simp only [loadPanel,panelMass,port_vector,ih,tail]
  | mux _ _ _ l r => rw [loadPanel,panelMass,panelMass,l,r]

theorem load_visits (p : Assembly n P) :
    loadVisits p ≤ 4*(n+3)*panelMass p := by
  have h (t : PinCode n) : pinScans t + 2 ≤ n+3 := by have := pin_scans t; omega
  exact (Nat.le_add_right _ _).trans (panel_visits pinScans (fun r : RomLine n => r.val.length)
    h (fun x => by rw [x.property]; omega) (by omega) p)

theorem run_panel_visits (p : Assembly n P) :
    runVisits (loadPanel p) ≤ 8*panelMass p := by
  rw [← load_mass p]
  exact (Nat.le_add_right _ _).trans (panel_visits (fun _ => 0) (fun _ => 0)
    (b := 2) (fun _ => le_rfl) (fun _ => by decide) le_rfl (loadPanel p))

theorem installed_volume (p : Assembly n P) :
    loadVisits p + runVisits (loadPanel p) ≤ 20*(n+1)*panelMass p := by
  apply (Nat.add_le_add (load_visits p) (run_panel_visits p)).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end
end SparseFO
