module
public import SparseFO.PortIntervals

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {W X B : Type} {d : ℕ} {F : B → X → X → Prop} {π : X → X} {a b : X}
  {A : Tape X B W} {P : PortPlan F π (Fuse a b π) d} {p q : Stamp W d} {i : B}

theorem ink_cases (h : TapeOK A F (Fuse a b π)) (m : (SplitTape A P).ink i p)
    (e : (SplitTape A P).edge p q) :
    (∃ u v, A.ink i u ∧ A.edge u v ∧ p = KeepStamp d u ∧ q = KeepStamp d v) ∨
    (∃ x y, Declared F π (Fuse a b π) x y ∧ F i x y ∧ p = AtPort A P x y ∧ q = AtPort A P y x) := by
  rcases m with ⟨u,l,rfl⟩|⟨x,y,g,f,rfl⟩
  · rcases e with ⟨w,v,z,t,rfl⟩|⟨x,t,_⟩|⟨x,t,_⟩|⟨x,y,_,t,_⟩
    · have j : u = w := congrArg Origin t
      exact .inl ⟨u,v,l,by rw [j]; exact z,rfl,rfl⟩
    · have z := congrArg (fun w => w.2.val) t
      rw [left_level] at z
      exact (Nat.zero_ne_one z).elim
    · have z : 0 = PortCount d+3 := congrArg (fun w => w.2.val) t
      omega
    have z := (port_level (P := P) (A := A) x y).1
    rw [← t] at z; exact (by decide : ¬ 2 ≤ (0 : ℕ)) z |>.elim
  exact .inr ⟨x,y,g,f,rfl,(split_matching h).2 _ _ _ e (.inr (.inr (.inr ⟨x,y,g,rfl,rfl⟩)))⟩

theorem split_framed (h : TapeOK A F (Fuse a b π)) (m : (SplitTape A P).ink i p)
    (e : (SplitTape A P).edge p q) :
    Framed (SplitTape A P) p ∧ Framed (SplitTape A P) q := by
  rcases ink_cases h m e with ⟨u,v,l,r,rfl,rfl⟩|⟨x,y,_,_,rfl,rfl⟩
  · obtain ⟨⟨o,c,g⟩,⟨w,z,t⟩⟩ := h.framed i u v l r
    exact ⟨⟨_,_,kept_brackets h g r⟩,⟨_,_,kept_brackets h t (h.matching.1.2 _ _ r)⟩⟩
  exact ⟨⟨_,_,fresh_brackets h x y⟩,⟨_,_,fresh_brackets h y x⟩⟩

/-- Old declarations remain valid. A new one is used exactly for a
pair that has just become distinct and homogeneous in both directions. -/
theorem split_read (h : TapeOK A F (Fuse a b π)) (i : B) (x y : X) :
    TapeRead (SplitTape A P) i x y ↔ Settled F π x y ∧ F i x y := by
  constructor
  · rintro ⟨p,q,l,e,m,n⟩
    rcases ink_cases h l e with ⟨u,v,z,t,rfl,rfl⟩|⟨u,v,z,t,rfl,rfl⟩
    · obtain ⟨g,j⟩ := h.framed i u v z t
      have r := (h.correct i x y).mp ⟨u,v,z,t,(kept_below h g t x).mp m,
        (kept_below h j (h.matching.1.2 _ _ t) y).mp n⟩
      exact ⟨settled_finer (fuse_coarsens _ _ _) r.1,r.2⟩
    have j := settled_constant z.1 ((fresh_below h _ _ _).mp m) ((fresh_below h _ _ _).mp n) i
    exact ⟨j.1,j.2.mp t⟩
  rintro ⟨z,t⟩
  by_cases u : Settled F (Fuse a b π) x y
  · obtain ⟨p,q,l,e,m,n⟩ := (h.correct i x y).mpr ⟨u,t⟩
    obtain ⟨g,j⟩ := h.framed i p q l e
    exact ⟨_,_,.inl ⟨p,l,rfl⟩,.inl ⟨p,q,e,rfl,rfl⟩,(kept_below h g e x).mpr m,
      (kept_below h j (h.matching.1.2 _ _ e) y).mpr n⟩
  have decl : Declared F π (Fuse a b π) x y := ⟨z,u⟩
  exact ⟨_,_,.inr ⟨x,y,decl,t,rfl⟩,.inr (.inr (.inr ⟨x,y,decl,rfl,rfl⟩)),
    (fresh_below h x y x).mpr rfl,(fresh_below h y x y).mpr rfl⟩

theorem split_valid (h : TapeOK A F (Fuse a b π)) : TapeOK (SplitTape A P) F π :=
  ⟨stamp_order h.line,split_matching h,split_free,split_parts h,
    fun _ _ _ m e => split_framed h m e,split_read h⟩

theorem split_support {u v : Stamp W d} (e : TapeSupport (SplitTape A P) F π u v) :
    TapeSupport A F (Fuse a b π) (Origin u) (Origin v) := by
  rcases e with rfl|m|⟨x,y,rfl,rfl,f⟩
  · exact .inl rfl
  · rcases m with ⟨_,_,t,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨x,y,g,rfl,rfl⟩
    · exact .inr (.inl t)
    · exact .inl rfl
    · exact .inl rfl
    exact .inr (.inr ⟨x,y,rfl,rfl,g.2⟩)
  exact .inr (.inr ⟨x,y,rfl,rfl,fun z => f (settled_finer (fuse_coarsens _ _ _) z)⟩)

end
end SparseFO
