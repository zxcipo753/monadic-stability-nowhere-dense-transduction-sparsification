module
public import SparseFO.TapeSplit

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {W X B : Type} {d : ℕ} {F : B → X → X → Prop} {π : X → X} {a b : X}
  {A : Tape X B W} {P : PortPlan F π (Fuse a b π) d}

theorem left_level (z : W × Fin 2) : (LeftStamp d z).2.val = 1 :=
  (stamp_levels z.1 z).2.1

theorem split_matching (h : TapeOK A F (Fuse a b π)) :
    IsMatchingGraph (SplitEdges A P) := by
  refine ⟨split_simple h,?_⟩
  rintro u v w (⟨p,q,e,rfl,rfl⟩|⟨x,rfl,rfl⟩|⟨x,rfl,rfl⟩|⟨x,y,e,rfl,rfl⟩) f
  all_goals
    rcases f with ⟨r,s,g,t,rfl⟩|⟨z,t,rfl⟩|⟨z,t,rfl⟩|⟨r,s,g,t,rfl⟩
  · exact congrArg (KeepStamp d) (h.matching.2 _ _ _ e (by
      have eq : p = r := congrArg Origin t
      rw [eq]; exact g))
  · have u := congrArg (fun w => w.2.val) t
    rw [left_level] at u; exact Nat.zero_ne_one u |>.elim
  · have u : 0 = PortCount d + 3 := congrArg (fun w => w.2.val) t
    omega
  · have u := (port_level (A := A) (P := P) r s).1
    rw [← t] at u; exact (by decide : ¬ 2 ≤ (0 : ℕ)) u |>.elim
  · have u := congrArg (fun w => w.2.val) t
    rw [left_level] at u; exact Nat.zero_ne_one u.symm |>.elim
  · exact congrArg (EndStamp d) (congrArg Prod.fst t)
  · have u := congrArg (fun w => w.2.val) t
    rw [left_level] at u; change 1 = PortCount d+3 at u; omega
  · have u := (port_level (A := A) (P := P) r s).1
    rw [← t,left_level] at u; omega
  · have u : PortCount d+3 = 0 := congrArg (fun w => w.2.val) t
    omega
  · have u := congrArg (fun w => w.2.val) t
    rw [left_level] at u; change PortCount d+3 = 1 at u; omega
  · exact congrArg (LeftStamp d) (congrArg Prod.fst t)
  · have u := (port_level (A := A) (P := P) r s).2
    rw [← t] at u; change PortCount d+3 < PortCount d+2 at u; omega
  · have u := (port_level (A := A) (P := P) x y).1
    rw [t] at u; exact (by decide : ¬ 2 ≤ (0 : ℕ)) u |>.elim
  · have u := (port_level (A := A) (P := P) x y).1
    rw [t,left_level] at u; omega
  · have u := (port_level (A := A) (P := P) x y).2
    rw [t] at u; change PortCount d+3 < PortCount d+2 at u; omega
  obtain ⟨m,n⟩ := same_port h e g t
  exact equal_ports h n m

theorem split_free (x : X) (v : Stamp W d) :
    ¬ (SplitTape A P).edge ((SplitTape A P).loc x) v := by
  change ¬ SplitEdges A P (LiveStamp d (SplitKey A π a x)) v
  rintro (⟨_,_,_,t,_⟩|⟨_,t,_⟩|⟨_,t,_⟩|⟨r,s,_,t,_⟩)
  · have u : PortCount d+2 = 0 := congrArg (fun w => w.2.val) t
    omega
  · have u := congrArg (fun w => w.2.val) t
    rw [left_level] at u; change PortCount d+2 = 1 at u; omega
  · have u : PortCount d+2 = PortCount d+3 := congrArg (fun w => w.2.val) t
    omega
  have u := (port_level (A := A) (P := P) r s).2
  rw [← t] at u; exact lt_irrefl _ u

theorem split_parts (h : TapeOK A F (Fuse a b π)) (x y : X) :
    (SplitTape A P).loc x = (SplitTape A P).loc y ↔ π x = π y :=
  ⟨fun e => (split_key h x y).mp (congrArg Prod.fst e),
    fun e => congrArg (LiveStamp d) ((split_key h x y).mpr e)⟩

end
end SparseFO
