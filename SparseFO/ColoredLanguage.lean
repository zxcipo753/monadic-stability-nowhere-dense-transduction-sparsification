module
public import SparseFO.SwapTruth

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

abbrev ColorLang (L : ℕ → Type) (P : Type) (n : ℕ) := L n ⊕ (P × Fin n)

variable {L : ℕ → Type} {X I P Q : Type}

def Uncolored (E : StructureOn (ColorLang L P) X) : StructureOn L X :=
  fun _ r => E _ (.inl r)

def Colored (D : StructureOn L X) (m : P → Set X) : StructureOn (ColorLang L P) X :=
  fun _ r v => Sum.elim (fun s => D _ s v) (fun z => v z.2 ∈ m z.1) r

def LiftOld (P : Type) : {Q I : Type} → RealFO L Q I → RealFO (ColorLang L P) Q I
  | _,_,.eq i j => .eq i j
  | _,_,.atom r v => .atom (.inl r) v
  | _,_,.mark q i => .mark q i
  | _,_,.neg p => .neg (LiftOld P p)
  | _,_,.conj p q => .conj (LiftOld P p) (LiftOld P q)
  | _,_,@RealFO.allOf _ _ _ J _ f => .allOf (fun i : J => LiftOld P (f i))
  | _,_,@RealFO.ex _ _ _ J _ p => .ex (I := J) (LiftOld P p)
  | _,_,.subst g f p => .subst g f (LiftOld P p)

theorem lift_old (E : StructureOn (ColorLang L P) X) (p : RealFO L Q I)
    (m : Q → Finset X) (a : I → X) :
    RealSat E (LiftOld P p) m a ↔ RealSat (Uncolored E) p m a := by
  induction p with
  | eq | atom | mark => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ a)
  | conj _ _ ih jh => exact and_congr (ih _ a) (jh _ a)
  | allOf _ ih => exact forall_congr' fun i => ih i _ a
  | ex _ ih => exact exists_congr fun y => ih _ (Sum.elim y a)
  | subst t f _ ih => exact ih (m ∘ t) (a ∘ f)

theorem color_extension (D : StructureOn L X) (m : P → Set X) :
    UnaryExtension D (Colored D m) := by
  constructor
  · rintro _ _ _ ⟨Q,_,p,a,h,e⟩
    exact ⟨Q,inferInstance,LiftOld P p,a,h,fun v => (lift_old _ _ _ _).trans (e v)⟩
  rintro n (r|⟨q,i⟩)
  · exact Or.inl ⟨Empty,inferInstance,.atom r id,Empty.elim,fun j => j.elim,fun _ => Iff.rfl⟩
  exact Or.inr ⟨i,fun x => x ∈ m q,fun _ => Iff.rfl⟩

def NameColors : {Q I : Type} → (Q → P) → RealFO L Q I → Bare (ColorLang L P) I
  | _,_,_,.eq i j => .eq i j
  | _,_,_,.atom r v => .atom (.inl r) v
  | _,_,g,.mark q i => .atom (k := 1) (.inr (g q,0)) (fun _ => i)
  | _,_,g,.neg p => .neg (NameColors g p)
  | _,_,g,.conj p q => .conj (NameColors g p) (NameColors g q)
  | _,_,g,@RealFO.allOf _ _ _ J _ f => .allOf (fun i : J => NameColors g (f i))
  | _,_,g,@RealFO.ex _ _ _ J _ p => .ex (I := J) (NameColors g p)
  | _,_,g,.subst t f p => .subst id f (NameColors (g ∘ t) p)

theorem name_colors (D : StructureOn L X) (m : P → Finset X) (g : Q → P)
    (p : RealFO L Q I) (a : I → X) :
    Interp (Colored D (fun i => (m i : Set X))) (NameColors g p) a ↔ RealSat D p (m ∘ g) a := by
  induction p with
  | eq | atom | mark => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ a)
  | conj _ _ ih jh => exact and_congr (ih _ a) (jh _ a)
  | allOf _ ih => exact forall_congr' fun i => ih i _ a
  | ex _ ih => exact exists_congr fun y => ih _ (Sum.elim y a)
  | subst t f _ ih => exact ih (g ∘ t) (a ∘ f)

def AsPair (p : BlockFO L P 1 1) : Bare (ColorLang L P) TwoRoles :=
  .subst id (Sum.map (fun _ => ()) (fun _ => ())) (NameColors id p)

theorem as_pair (D : StructureOn L X) (m : P → Finset X) (p : BlockFO L P 1 1)
    (a b : Fin 1 → X) :
    AtPair (Colored D (fun i => (m i : Set X))) (AsPair p) (a 0) (b 0) ↔ Evaluate D p m a b := by
  let f : Fin 1 ⊕ Fin 1 → TwoRoles := Sum.map (fun _ => ()) (fun _ => ())
  have eq : AtTwo (a 0) (b 0) ∘ f = Sum.elim a b := by
    funext i
    rcases i with i|i <;> rw [Subsingleton.elim i 0] <;> rfl
  have emp : (Empty.elim : Empty → Finset X) = fun _ => ∅ := funext fun i => i.elim
  have t := name_colors D m id p (Sum.elim a b)
  simp only [Interp,emp,comp_id] at t
  change RealSat _ (NameColors id p) (fun _ => ∅) (AtTwo (a 0) (b 0) ∘ f) ↔ _
  rw [eq]
  exact t

variable {A : Type} {W : A → Type}

noncomputable def LimitColors (m : ∀ i, P → Set (W i)) (u : Ultrafilter A) :=
  fun p => {x : Ultra u W | Mean u fun i => x.out i ∈ m i p}

theorem colored_limit (D : ∀ i, StructureOn L (W i)) (m : ∀ i, P → Set (W i)) (u : Ultrafilter A) :
    LimitModel (fun i => Colored (D i) (m i)) u = Colored (LimitModel D u) (LimitColors m u) := by
  funext n r v
  cases r <;> rfl

theorem powered_colors (D : StructureOn L X) (m : P → Set X) (u : Ultrafilter A) :
    PowerModel (Colored D m) u =
      Colored (PowerModel D u) (LimitColors (W := fun _ => X) (fun _ => m) u) :=
  colored_limit (W := fun _ : A => X) (fun _ => D) (fun _ => m) u

end SparseFO
