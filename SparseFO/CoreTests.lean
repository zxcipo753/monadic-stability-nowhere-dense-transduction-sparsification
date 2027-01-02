module
public import SparseFO.CoreSupport

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P I : Type} {K : GraphOrderClass} {w h : ℕ}

def ExpandOrder : {P I : Type} → RealFO OrderedLang P I → RealFO OrderedLang P I
  | _,_,.eq i j => .eq i j
  | _,_,.mark b i => .mark b i
  | _,_,.atom (false,i,j) f => OrdAtom false (f i) (f j)
  | _,_,.atom (true,i,j) f => PlusBit (OrdAtom true (f i) (f j)) (.ex (I := Unit)
      (.conj (OrdAtom true (.inr (f i)) (.inl ())) (OrdAtom true (.inl ()) (.inr (f j)))))
  | _,_,.neg p => .neg (ExpandOrder p)
  | _,_,.conj p q => .conj (ExpandOrder p) (ExpandOrder q)
  | _,_,@RealFO.allOf _ _ _ J _ p => .allOf (fun i : J => ExpandOrder (p i))
  | _,_,@RealFO.ex _ _ _ J _ p => .ex (I := J) (ExpandOrder p)
  | _,_,.subst f g p => .subst f g (ExpandOrder p)

variable [Finite X] (E O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1)) (M : P → Finset X)

theorem expand_order (o : ForestOrder O) (f : RealFO OrderedLang P I) (v : I → X) :
    RealSat (PairedData (JointGraphTable E (ShortOrder O (CoreAt O h)))) (ExpandOrder f) M v ↔
      RealSat (OrderedData E O) f M v := by
  induction f with
  | eq | mark => exact Iff.rfl
  | atom b a =>
    rcases b with ⟨(_|_),i,j⟩
    · exact Iff.rfl
    rw [ExpandOrder,plus_bit]
    refine (Iff.trans ?_ (short_recovery o (CoreAt O h) (v (a i)) (v (a j))).symm)
    exact or_congr Iff.rfl ⟨fun ⟨z,g⟩ => ⟨z (),g⟩,fun ⟨z,g⟩ => ⟨Point z,g⟩⟩
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | allOf _ ih => exact forall_congr' fun i => ih i _ _
  | ex _ ih => exact exists_congr fun _ => ih _ _
  | subst _ _ _ ih => exact ih _ _

theorem row_facts_eq :
    RowFacts (TrimRows P w) (CoreData E O h c M) =
      OrderedFacts (JointGraphTable E (ShortOrder O (CoreAt O h))) M := by
  have t : (RowFacts (TrimRows P w) (CoreData E O h c M)).binary =
      JointGraphTable E (ShortOrder O (CoreAt O h)) := by
    funext b x y
    cases b
    · rfl
    exact propext (trim_binary _ _ _ _ _ _ _)
  unfold RowFacts at t
  simp only [RowFacts,OrderedFacts] at *
  rw [t]; rfl

abbrev HostTest (P : Type) := RealFO OrderedLang P TwoRoles
def HostEval (f : HostTest P) (E O : X → X → Prop) (M : P → Finset X) (x y : X) :=
  RealSat (OrderedData E O) f M (AtTwo x y)

omit [Finite X] in
theorem host_sentence (f : HostTest P) :
    ∃ p : Sentence P Bool Empty 2,
      ∀ (Y : Type) [Finite Y] (E O : Y → Y → Prop) (M : P → Finset Y) (c : Y → Fin (w+1)),
        ForestOrder O → ∀ x y, ProbeAt (RowFacts (TrimRows P w) (CoreData E O h c M)) p x y ↔
          HostEval f E O M x y := by
  obtain ⟨p,g⟩ := ordered_syntax (ExpandOrder f) id (AtTwo (0 : Fin 2) 1)
  refine ⟨p,?_⟩
  intro Y _ G R m a o x y
  rw [row_facts_eq,ProbeAt,g]
  have e : (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → Y) ∘ AtTwo (0 : Fin 2) 1 =
      AtTwo x y := by funext z; cases z <;> rfl
  rw [e]; exact expand_order G R h m o f _

def HostBound (K : GraphOrderClass) (h : ℕ) (f : HostTest P)
    (S : Finset (RowQuery (CoreLang P w))) (l : ℕ) :=
  ∀ (X : Type) [Finite X] (E O : X → X → Prop) (M : P → Finset X) (c : X → Fin (w+1)),
    K X E O → ChainColors O h c →
    RowBound (CoreData E O h c M) {x | CoreAt O h x} S (HostEval f E O M) l

omit [Finite X] in
theorem core_bound [Finite P] (k : OrderedHosts K) (nd : NowhereDense (ForgetOrder K))
    (w : ℕ) (f : HostTest P) : ∃ S : Finset (RowQuery (CoreLang P w)), ∃ l, HostBound K h f S l := by
  obtain ⟨p,e⟩ := host_sentence (w := w) h f
  obtain ⟨S,l,_,t⟩ := row_separation (TrimRows P w) (CoreModels K P w h)
    (core_supported k) (core_sparse k nd) p
  refine ⟨S,l,?_⟩
  intro Y _ G R m a z u
  have b := (t _ _ ⟨G,R,inferInstance,a,m,z,u,rfl⟩).1
  rw [show SectionSet (TrimRows P w) (CoreData G R h a m) = {x | CoreAt R h x} from
    Set.ext (is_core _ _ _ _ _),show ProbeAt (RowFacts (TrimRows P w) (CoreData G R h a m)) p =
    HostEval f G R m from funext fun x => funext fun y => propext (e _ _ _ _ _ (k.order _ _ _ z) x y)] at b
  exact b

end
end SparseFO
