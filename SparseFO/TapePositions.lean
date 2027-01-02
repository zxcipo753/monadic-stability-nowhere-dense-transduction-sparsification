module
public import SparseFO.MatchingTape

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def LexBefore {W : Type} {m : ℕ} (O : W → W → Prop) (a b : W × Fin m) :=
  O a.1 b.1 ∨ a.1 = b.1 ∧ a.2.val < b.2.val

variable {W X B : Type} {d m : ℕ} {O : W → W → Prop}

theorem lex_line (h : StrictLine O) : StrictLine (LexBefore (m := m) O) := by
  refine ⟨fun x g => g.elim (h.1 x.1) (fun p => (lt_irrefl _ p.2)),?_,?_⟩
  · rintro x y z (a|⟨a,b⟩) (c|⟨c,e⟩)
    · exact .inl (h.2.1 _ _ _ a c)
    · exact .inl (by rw [← c]; exact a)
    · exact .inl (by rw [a]; exact c)
    exact .inr ⟨a.trans c,b.trans e⟩
  intro x y g
  by_cases p : x.1 = y.1
  · have ne : x.2.val ≠ y.2.val := fun t => g (Prod.ext p (Fin.ext t))
    exact (lt_or_gt_of_ne ne).imp (fun e => .inr ⟨p,e⟩) (fun e => .inr ⟨p.symm,e⟩)
  exact (h.2.2 _ _ p).imp Or.inl Or.inl

theorem lex_between {u v z : W × Fin m} (h : StrictLine O)
    (e : u.1 = v.1) (a : LexBefore O u z) (b : LexBefore O z v) :
    z.1 = u.1 ∧ u.2.val < z.2.val ∧ z.2.val < v.2.val := by
  rcases a with p|⟨p,q⟩
  · rcases b with r|⟨r,_⟩
    · exact (h.1 _ (h.2.1 _ _ _ p (by rw [e]; exact r))).elim
    exact (h.1 _ (by rw [← e] at r; rwa [r] at p)).elim
  rcases b with r|⟨_,t⟩
  · exact (h.1 _ (by rw [← e,p] at r; exact r)).elim
  exact ⟨p.symm,q,t⟩

abbrev Stamp (W : Type) (d : ℕ) := (W × Fin 2) × Fin (PortCount d + 4)
abbrev StampKey (d : ℕ) := Fin 2 × Fin (PortCount d + 4)
def StampWidth (d : ℕ) := (d+3) * Fintype.card (StampKey d)
def Origin (z : Stamp W d) := z.1.1
def Detail (z : Stamp W d) : StampKey d := (z.1.2,z.2)
def StampLine (O : W → W → Prop) : Stamp W d → Stamp W d → Prop :=
  LexBefore (LexBefore O)

theorem stamp_order (h : StrictLine O) : StrictLine (StampLine (d := d) O) :=
  lex_line (lex_line h)

theorem stamp_lift {u v : Stamp W d} (g : Origin u ≠ Origin v) :
    StampLine O u v ↔ O (Origin u) (Origin v) := by
  refine ⟨?_,fun e => .inl (.inl e)⟩
  rintro ((e|⟨e,_⟩)|⟨e,_⟩)
  · exact e
  · exact (g e).elim
  exact (g (congrArg Prod.fst e)).elim

def KeepStamp (d : ℕ) (z : W) : Stamp W d := ((z,0),0)
def SplitKey (A : Tape X B W) (π : X → X) (a x : X) := (A.loc x,SplitSide π a x)
def LeftStamp (d : ℕ) (z : W × Fin 2) : Stamp W d := (z,1)
def EndStamp (d : ℕ) (z : W × Fin 2) : Stamp W d := (z,⟨PortCount d+3,by omega⟩)
def LiveStamp (d : ℕ) (z : W × Fin 2) : Stamp W d := (z,⟨PortCount d+2,by omega⟩)
def PortStamp (z : W × Fin 2) (k : Fin (PortCount d)) : Stamp W d := (z,⟨k.val+2,by omega⟩)

theorem split_key {A : Tape X B W} {F : B → X → X → Prop} {π : X → X} {a b : X}
    (h : TapeOK A F (Fuse a b π)) (x y : X) :
    SplitKey A π a x = SplitKey A π a y ↔ π x = π y := by
  constructor
  · exact fun l => side_label ((h.parts _ _).mp (congrArg Prod.fst l)) (congrArg Prod.snd l)
  intro l
  exact Prod.ext ((h.parts _ _).mpr (fuse_coarsens a b π x y l)) (by simp [SplitKey,SplitSide,l])

end
end SparseFO
