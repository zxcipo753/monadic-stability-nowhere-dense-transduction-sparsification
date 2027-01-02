module
public import SparseFO.ChainColors
public import SparseFO.RowSeparation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P X I : Type} {w h : ℕ} {E O : X → X → Prop} {K : GraphOrderClass}

abbrev CorePalette (P : Type) (w : ℕ) := Option P ⊕ Fin (w+1)
abbrev CoreLang (P : Type) (w : ℕ) := ColorLang OrderedLang (CorePalette P w)

def WithMarks (P : Type) : CopyScheme OrderedLang (ColorLang OrderedLang P) P 1 where
  domain _ := .eq () ()
  rel _ r _ := Sum.elim (fun j => .atom j id) (fun b => .mark b.1 b.2) r

theorem marked_copy (D : StructureOn OrderedLang X) (M : P → Finset X) :
    ReadsCopy (WithMarks P) D M (fun x => (0,x)) (Colored D (fun i => ↑(M i))) := by
  refine ⟨fun _ _ e => congrArg Prod.snd e,fun _ x => ⟨fun _ =>
    ⟨x,Prod.ext (Subsingleton.elim _ _) rfl⟩,fun _ => rfl⟩,?_⟩
  rintro _ (_|_) _ <;> exact Iff.rfl

def CoreMarks [Finite X] (O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1))
    (M : P → Finset X) : CorePalette P w → Finset X
  | .inl none => (Set.toFinite {x | CoreAt O h x}).toFinset
  | .inl (some p) => M p
  | .inr i => (Set.toFinite {x | c x = i}).toFinset

def CoreData [Finite X] (E O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1)) (M : P → Finset X) :=
  Colored (OrderedData E O) (fun i => ↑(CoreMarks O h c M i))

def CoreModels (K : GraphOrderClass) (P : Type) (w h : ℕ) : Structures (CoreLang P w) :=
  fun X D => ∃ (E O : X → X → Prop) (_ : Finite X) (c : X → Fin (w+1)) (M : P → Finset X),
    K X E O ∧ ChainColors O h c ∧ D = CoreData E O h c M

theorem core_dependent [Finite P] (k : OrderedHosts K) (w h : ℕ) :
    MonadicallyDependent (CoreModels K P w h) := by
  apply copy_dependent (T := WithMarks _) Nat.one_pos k.joint
  · rintro _ _ ⟨_,_,m,rfl⟩; exact k.finite _ _ _ m
  rintro _ _ ⟨E,O,_,c,M,t,_,rfl⟩
  exact ⟨_,_,⟨E,O,t,rfl⟩,_,_,marked_copy _ (CoreMarks O h c M)⟩

def CMark (a : CorePalette P w) (i : I) : Bare (CoreLang P w) I :=
  .atom (k := 1) (.inr (a,0)) (fun _ => i)

def CAtom (b : Bool) (i j : I) : Bare (CoreLang P w) I :=
  .atom (k := 2) (.inl (b,0,1)) (Fin.cases i (fun _ => j))

def CapTest (i j : I) : Bare (CoreLang P w) I :=
  .conj (CAtom true i j) (.conj (.neg (CMark (.inl none) j)) (.neg (.ex (I := Unit)
    (.conj (CMark (.inl none) (.inl ())) (.conj (CAtom true (.inr i) (.inl ()))
      (CAtom true (.inl ()) (.inr j)))))))

def CapFormula (P : Type) (w : ℕ) : Bare (CoreLang P w) TwoRoles :=
  CapTest (.inl ()) (.inr ())

def BaseFormula (P : Type) (w : ℕ) : Bare (CoreLang P w) TwoRoles :=
  CAtom false (.inl ()) (.inr ())

def TrimRows (P : Type) (w : ℕ) : RowLanguage (CoreLang P w) P Bool where
  distinguished := CMark (.inl none) ()
  unary p := CMark (.inl (some p)) ()
  binary b := if b then PlusBit (.conj (CAtom true (.inl ()) (.inr ())) (CMark (.inl none) (.inr ())))
      (CapFormula P w) else BaseFormula P w
  edge := PlusBit (BaseFormula P w) (PlusBit (EdgeInstance (BaseFormula P w) (.inr ()) (.inl ()))
    (PlusBit (CapFormula P w) (EdgeInstance (CapFormula P w) (.inr ()) (.inl ()))))

variable [Finite X] (E O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1)) (M : P → Finset X)

theorem is_core (x : X) :
    x ∈ SectionSet (TrimRows P w) (CoreData E O h c M) ↔ CoreAt O h x :=
  Set.Finite.mem_toFinset _

theorem cap_test (i j : I) (v : I → X) :
    Interp (CoreData E O h c M) (CapTest i j) v ↔ LastLink O (CoreAt O h) (v i) (v j) := by
  apply and_congr Iff.rfl
  refine and_congr (not_congr (is_core E O h c M (v j))) (not_congr ?_)
  exact ⟨fun ⟨u,m,t⟩ => ⟨u (),(is_core E O h c M _).mp m,t⟩,
    fun ⟨z,m,t⟩ => ⟨Point z,(is_core E O h c M _).mpr m,t⟩⟩

theorem cap_pair (x y : X) :
    AtPair (CoreData E O h c M) (CapFormula P w) x y ↔ LastLink O (CoreAt O h) x y := by
  unfold AtPair
  rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim from funext fun i => i.elim]
  exact cap_test _ _ _ _ _ _ _ _

end
end SparseFO
