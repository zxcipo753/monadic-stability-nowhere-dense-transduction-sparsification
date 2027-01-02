module
public import SparseFO.CopyPullback

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {L J : ℕ → Type} {P X Y : Type} {K : Structures L} {H : Structures J}
  {c d : ℕ} {D : StructureOn L X} {E : StructureOn J Y}
  {M : P → Finset X} {e : Y → Fin c × X} {T : CopyScheme L J P c}

def TagLine (O : X → X → Prop) (e : Y → Fin c × X) (x y : Y) :=
  (e x).1 < (e y).1 ∨ ((e x).1 = (e y).1 ∧ O (e x).2 (e y).2)

theorem tag_line {O : X → X → Prop} (o : StrictLine O) (h : Injective e) :
    StrictLine (TagLine O e) := by
  refine ⟨fun x t => t.elim (lt_irrefl _) (fun u => o.1 _ u.2),?_,?_⟩
  · rintro x y z (p|⟨p,q⟩) (t|⟨t,u⟩)
    · exact .inl (lt_trans p t)
    · exact .inl (lt_of_lt_of_eq p t)
    · exact .inl (lt_of_eq_of_lt p t)
    exact .inr ⟨p.trans t,o.2.1 _ _ _ q u⟩
  intro x y ne
  rcases lt_trichotomy (e x).1 (e y).1 with p|p|p
  · exact .inl (.inl p)
  · exact (o.2.2 (e x).2 (e y).2 (fun q => ne (h (Prod.ext p q)))).imp
      (fun q => .inr ⟨p,q⟩) (fun q => .inr ⟨p.symm,q⟩)
  exact .inr (.inl p)

def WithTagLine (T : CopyScheme L J P c) (o : Bare L TwoRoles) : CopyScheme L (LineLang J) P c where
  domain := T.domain
  rel n r a := Sum.elim (fun j => T.rel n j a) (fun z : Fin n × Fin n =>
    if a z.1 = a z.2 then .subst Empty.elim (AtTwo z.1 z.2) o
    else if a z.1 < a z.2 then .eq z.1 z.1 else .neg (.eq z.1 z.1)) r

theorem with_tag_line (h : ReadsCopy T D M e E) (o : Bare L TwoRoles) :
    ReadsCopy (WithTagLine T o) D M e (LineData E (TagLine (AtPair D o) e)) := by
  refine ⟨h.inj,h.dom,?_⟩
  rintro n (j|⟨i,l⟩) v
  · exact h.atom n j v
  have a : M ∘ (Empty.elim : Empty → P) = fun _ => ∅ := funext fun j => j.elim
  have b : (Prod.snd ∘ e ∘ v) ∘ AtTwo i l = AtTwo (e (v i)).2 (e (v l)).2 := by
    funext r; cases r <;> rfl
  simp only [WithTagLine,LineData,Sum.elim_inr,comp_apply,TagLine]
  split
  · rename_i p
    rw [RealSat,a,b]
    simp only [p,lt_self_iff_false,false_or,true_and,AtPair]
  rename_i p
  split <;> simp_all only [RealSat,not_true_eq_false,false_and,or_false]

theorem line_transfer [Finite P] (pos : 0 < c) (fin : ∀ X D, K X D → Finite X)
    (dep : MonadicallyDependent K) (o : Bare L TwoRoles)
    (line : ∀ X D, K X D → StrictLine (AtPair D o)) (via : ContainsCopy T K H) :
    JointLines H := by
  refine ⟨CopyImage (WithTagLine T o) K,copy_dependent (T := WithTagLine T o)
    pos dep fin (fun _ _ h => h),?_⟩
  intro Y E g
  obtain ⟨X,D,m,M,e,h⟩ := via _ _ g
  exact ⟨_,tag_line (line _ _ m) h.inj,X,D,m,M,e,with_tag_line h o⟩

/-- The host signature consists of the finite relational signature L
and its distinguished order. The projection notation for order atoms
does not add any further data. -/
def LinearCover (H : Structures J) :=
  ∃ (L : ℕ → Type) (_ : Finite (Σ n, L n)) (K : Structures (LineLang L)),
    MonadicallyDependent K ∧ (∀ X D, K X D → Finite X ∧
      ∃ A O, StrictLine O ∧ D = LineData A O) ∧
    ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : CopyScheme (LineLang L) J P c),
      ContainsCopy T K H

def ForgetLineScheme (J : ℕ → Type) : CopyScheme (LineLang J) J Empty 1 where
  domain _ := .eq () ()
  rel _ j _ := .atom (.inl j) id

theorem forget_line_copy (E : StructureOn J Y) (O : Y → Y → Prop) :
    ReadsCopy (ForgetLineScheme J) (LineData E O) Empty.elim (fun y => (0,y)) E := by
  refine ⟨fun _ _ g => congrArg Prod.snd g,fun i x => ⟨fun _ =>
    ⟨x,Prod.ext (Subsingleton.elim _ _) rfl⟩,fun _ => rfl⟩,fun _ _ _ => Iff.rfl⟩

theorem lines_cover [Finite (Σ n, J n)] (fin : ∀ Y E, H Y E → Finite Y)
    (h : JointLines H) : LinearCover H := by
  obtain ⟨A,g,m⟩ := h
  let K : Structures (LineLang J) := fun Y D =>
    A Y D ∧ ∃ E O, H Y E ∧ StrictLine O ∧ D = LineData E O
  have dep : MonadicallyDependent K := by
    intro c p P _ T
    obtain ⟨n,G,s,t⟩ := g c p P T
    exact ⟨n,G,s,by rintro ⟨X,f,D,q,v⟩; exact t ⟨X,f,D,q.1,v⟩⟩
  refine ⟨J,inferInstance,K,dep,?_,1,Nat.one_pos,Empty,inferInstance,ForgetLineScheme J,?_⟩
  · rintro X D ⟨_,E,O,t,w,e⟩
    exact ⟨fin _ _ t,E,O,w,e⟩
  intro Y E t
  obtain ⟨O,l,u⟩ := m Y E t
  exact ⟨_,_,⟨u,E,O,t,l,rfl⟩,_,_,forget_line_copy E O⟩

theorem cover_lines (h : LinearCover H) : JointLines H := by
  obtain ⟨L,_,K,g,w,c,p,P,_,T,t⟩ := h
  let o : Bare (LineLang L) TwoRoles := .atom (k := 2) (.inr (0,1))
    (Fin.cases (.inl ()) (fun _ => .inr ()))
  refine line_transfer p (fun _ _ a => (w _ _ a).1) g o ?_ t
  intro X D k
  obtain ⟨A,O,l,rfl⟩ := (w _ _ k).2
  exact l

theorem linear_cover_iff [Finite (Σ n, J n)] (fin : ∀ Y E, H Y E → Finite Y) :
    JointLines H ↔ LinearCover H := ⟨lines_cover fin,cover_lines⟩

def LinearMatchingCover (H : Structures J) :=
  ∃ (K : GraphOrderClass) (d : ℕ), ViaOrdered K H ∧ ∀ X E O, K X E O →
    Finite X ∧ StrictLine O ∧ IsMatchingGraph E ∧ TwinWidthLE (JointGraphTable E O) d

theorem matching_lines (h : LinearMatchingCover H) : JointLines H := by
  obtain ⟨A,d,⟨c,p,P,_,T,t⟩,w⟩ := h
  let S : CopyScheme OrderedLang J P c := ⟨T.domain,T.rel⟩
  refine line_transfer (T := S) p ?_ (joint_width_dependent
    (K := A) (d := d) (fun X E O k => (w X E O k).2.2.2))
    (OrdAtom true (.inl ()) (.inr ())) ?_ ?_
  · rintro X _ ⟨E,O,k,rfl⟩; exact (w X E O k).1
  · rintro X _ ⟨E,O,k,rfl⟩; exact (w X E O k).2.1
  intro Y D g
  obtain ⟨X,E,O,k,M,e,inj,a,b⟩ := t Y D g
  exact ⟨_,_,⟨E,O,k,rfl⟩,M,e,inj,a,b⟩

theorem linear_matching_cover [Finite (Σ n, J n)] (fin : ∀ Y E, H Y E → Finite Y)
    (h : LinearMatchingCover H) : LinearCover H := lines_cover fin (matching_lines h)

def PairTable (D : StructureOn L X) (j : L 2) (x y : X) :=
  D 2 j (Fin.cases x (fun _ => y))

def BoundedTwinWidth (K : Structures L) :=
  ∃ d, ∀ X D, K X D → TwinWidthLE (PairTable D) d

theorem binary_basis (arity : ∀ n, L n → n ≤ 2) (D : StructureOn L X) :
    BinaryBasis D (PairTable D) := by
  intro n r
  have := arity n r
  match n with
  | 0 => exact .inl ⟨D _ r Fin.elim0,fun v => by rw [Subsingleton.elim v Fin.elim0]⟩
  | 1 =>
    refine .inr (.inl ⟨0,fun x => D _ r (fun _ => x),fun v => ?_⟩)
    dsimp only
    rw [show (fun _ : Fin 1 => v 0) = v by funext i; rw [Subsingleton.elim i 0]]
  | 2 =>
    refine .inr (.inr ⟨0,1,r,fun v => ?_⟩)
    unfold PairTable
    rw [show (Fin.cases (v 0) (fun _ => v 1) : Fin 2 → X) = v by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => rw [Subsingleton.elim j 0]; rfl]
  | _+3 => omega

theorem binary_lines (arity : ∀ n, L n → n ≤ 2) (h : BoundedTwinWidth K) :
    JointLines K := by
  obtain ⟨d,t⟩ := h
  exact width_lines (d := d) (fun X D m => ⟨_,_,binary_basis arity D,t X D m⟩)

end
end SparseFO
