module
public import SparseFO.TapePartners

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {W X B : Type} {d : ℕ} {F : B → X → X → Prop} {π : X → X} {a b : X}
  {A : Tape X B W} {P : PortPlan F π (Fuse a b π) d} {o p q c : W}

theorem fresh_brackets (h : TapeOK A F (Fuse a b π)) (x y : X) :
    Brackets (SplitTape A P) (AtPort A P x y)
      (LeftStamp d (SplitKey A π a x)) (EndStamp d (SplitKey A π a x)) := by
  have e := port_level (A := A) (P := P) x y
  refine ⟨.inr ⟨x,rfl⟩,.inr (.inl ⟨x,rfl,rfl⟩),
    .inr ⟨rfl,by rw [left_level]; omega⟩,?_⟩
  intro r m n
  obtain ⟨_,i,j⟩ := lex_between (lex_line h.line) (u := LeftStamp d (SplitKey A π a x))
    (v := AtPort A P x y) rfl m n
  rw [left_level] at i
  constructor
  · rintro (⟨u,_,rfl⟩|⟨u,rfl⟩)
    · change 1 < 0 at i; omega
    rw [left_level] at i; omega
  rintro z rfl
  change PortCount d+2 < _ at j
  omega

theorem fresh_below (h : TapeOK A F (Fuse a b π)) (x y u : X) :
    BelowPort (SplitTape A P) (AtPort A P x y) ((SplitTape A P).loc u) ↔ π x = π u := by
  rw [bracket_test (stamp_order h.line) (split_matching h) (fresh_brackets h x y)]
  let z := SplitKey A π a x
  let v := LiveStamp d (SplitKey A π a u)
  constructor
  · rintro ⟨l,r⟩
    have e := lex_between (lex_line h.line) (u := LeftStamp d z) (v := EndStamp d z)
      (z := v) rfl l r
    exact (split_key h x u).mp e.1.symm
  intro e
  have g := (split_key h x u).mpr e
  exact ⟨.inr ⟨g,by rw [left_level]; change 1 < PortCount d+2; omega⟩,
    .inr ⟨g.symm,Nat.lt_succ_self _⟩⟩

theorem keep_order (r : StrictLine A.before) {x y : W} :
    StampLine (d := d) A.before (KeepStamp d x) (KeepStamp d y) ↔ A.before x y := by
  by_cases e : x = y
  · subst y
    exact iff_of_false ((stamp_order r).1 _) (r.1 _)
  exact stamp_lift e

theorem old_gap (h : TapeOK A F (Fuse a b π)) (g : Brackets A p o c) (l : A.edge p q)
    (x : X) {z : Stamp W d} (e : Origin z = A.loc x)
    (u : StampLine A.before (KeepStamp d o) z) (v : StampLine A.before z (KeepStamp d p)) :
    False := by
  have j := (free_partner h g.edge x).1
  have k := (free_partner h l x).1
  have u' : A.before o (A.loc x) := by
    rw [← e]; exact (stamp_lift (by change o ≠ Origin z; rwa [e])).mp u
  have v' : A.before (A.loc x) p := by
    rw [← e]; exact (stamp_lift (by change Origin z ≠ p; rw [e]; exact k.symm)).mp v
  exact (g.gap _ u' v').2 x rfl

theorem kept_brackets (h : TapeOK A F (Fuse a b π)) (g : Brackets A p o c) (l : A.edge p q) :
    Brackets (SplitTape A P) (KeepStamp d p) (KeepStamp d o) (KeepStamp d c) := by
  refine ⟨.inl ⟨_,g.left,rfl⟩,.inl ⟨_,_,g.edge,rfl,rfl⟩,(keep_order h.line).mpr g.early,?_⟩
  intro r u v
  constructor
  · rintro (⟨w,t,rfl⟩|⟨x,rfl⟩)
    · exact (g.gap w ((keep_order h.line).mp u) ((keep_order h.line).mp v)).1 t
    exact old_gap h g l x rfl u v
  rintro x rfl
  exact old_gap h g l x rfl u v

theorem kept_below (h : TapeOK A F (Fuse a b π)) (g : Framed A p) (l : A.edge p q) (x : X) :
    BelowPort (SplitTape A P) (KeepStamp d p) ((SplitTape A P).loc x) ↔ BelowPort A p (A.loc x) := by
  obtain ⟨o,c,m⟩ := g
  rw [bracket_test (stamp_order h.line) (split_matching h) (kept_brackets h m l),
    bracket_test h.line h.matching m]
  have e := free_partner h m.edge x
  exact and_congr (stamp_lift e.1) (stamp_lift e.2.symm)

end
end SparseFO
