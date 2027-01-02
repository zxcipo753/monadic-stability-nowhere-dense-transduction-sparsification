module
public import SparseFO.Essential

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W X Y Z I J A : Type} {D : StructureOn L W} {M : Set W}

theorem over_congr {R S : (I → W) → Prop} (h : Over D M R) (e : ∀ v, R v ↔ S v) :
    Over D M S := (show R = S from funext fun v => propext (e v)) ▸ h

theorem over_or {R S : (I → W) → Prop} (h : Over D M R) (k : Over D M S) :
    Over D M (fun v => R v ∨ S v) :=
  over_congr (over_not (over_and (over_not h) (over_not k))) (fun _ => by tauto)

theorem over_exists [Finite J] {F : (J → W) → (I → W) → Prop} (h : BinaryOver D M F) :
    Over D M (fun v => ∃ w, F w v) := over_ex h

theorem over_slice {F : (I → W) → (J → W) → Prop} (h : BinaryOver D M F)
    (i : I → A) (j : J → A) : Over D M (fun v => F (v ∘ i) (v ∘ j)) :=
  over_pre h (Sum.elim i j)

/-- A nonempty interpreted sort. A definable domain may be totalized
by a fixed representative from the base. Equality is FO on codes. -/
structure Chart (D : StructureOn L W) (M : Set W) (X : Type) where
  slot : Type
  [small : Finite slot]
  read : (slot → W) → X
  onto : Function.Surjective read
  kernel : BinaryOver D M fun a b => read a = read b

attribute [instance] Chart.small

def Resident (C : Chart D M X) : Set X := {x | ∃ a, InBase M a ∧ C.read a = x}

def Spells (C : Chart D M X) (f : (I → W) → X) :=
  BinaryOver D M fun a b => f a = C.read b

def ReadsOne (C : Chart D M X) (F : X → Prop) := Over D M fun a => F (C.read a)

def ReadsTwo (C : Chart D M X) (E : Chart D M Y) (R : X → Y → Prop) :=
  BinaryOver D M fun a b => R (C.read a) (E.read b)

variable {C : Chart D M X} {E : Chart D M Y} {f : (I → W) → X} {g : (J → W) → Y}

theorem total_chart (el : ElementaryBase D M) [Finite I] (dom : (I → W) → Prop)
    (hd : Over D M dom) (q : (I → W) → X) (onto : ∀ x, ∃ a, dom a ∧ q a = x)
    (eq : BinaryOver D M fun a b => dom a ∧ dom b ∧ q a = q b) (x : X) :
    ∃ C : Chart D M X, ∃ h : C.slot = I,
      (∀ a, dom a → C.read (a ∘ cast h) = q a) ∧
      (∀ y, y ∈ Resident C ↔ ∃ a, InBase M a ∧ dom a ∧ q a = y) := by
  obtain ⟨a,ha,_⟩ := onto x
  obtain ⟨b,hb,bd⟩ := el I dom hd ⟨a,ha⟩
  let r := fun v => if dom v then q v else q b
  have sur : Function.Surjective r := by
    intro y
    obtain ⟨w,d,e⟩ := onto y
    exact ⟨w,by simp [r,d,e]⟩
  have ker : BinaryOver D M fun v w => r v = r w := by
    have k : Over D M (fun v => dom b ∧ dom v ∧ q b = q v) := over_fix eq id hb
    have test (j : I → I ⊕ I) : Over D M (fun v => q b = r (v ∘ j)) := by
      apply over_congr (over_or (over_not (over_pre hd j)) (over_pre k j))
      intro v
      by_cases t : dom (v ∘ j) <;> simp [r,t,bd]
    apply over_congr (over_or eq (over_and (test Sum.inl) (test Sum.inr)))
    intro v
    by_cases t : dom (v ∘ Sum.inl) <;> by_cases s : dom (v ∘ Sum.inr) <;>
      simp [r,t,s] <;> grind
  refine ⟨⟨I,r,sur,ker⟩,rfl,fun v h => ?_,fun y => ?_⟩
  · change r (v ∘ id) = q v
    simp [r,h]
  constructor
  · rintro ⟨v,hv,rfl⟩
    change ∃ u, InBase M u ∧ dom u ∧ q u = r v
    by_cases d : dom v
    · exact ⟨v,hv,d,by simp [r,d]⟩
    exact ⟨b,hb,bd,by simp [r,d]⟩
  rintro ⟨v,hv,d,rfl⟩
  exact ⟨v,hv,show r v = q v by simp [r,d]⟩

theorem spelling_base [Finite I] (el : ElementaryBase D M) (hf : Spells C f)
    {a : I → W} (ha : InBase M a) : f a ∈ Resident C := by
  have h : Over D M (fun b => f a = C.read b) := over_fix hf id ha
  obtain ⟨b,e⟩ := C.onto (f a)
  obtain ⟨c,hc,g⟩ := el _ _ h ⟨b,e.symm⟩
  exact ⟨c,hc,g.symm⟩

theorem spelling_fiber (hf : Spells C f) {x : X} (hx : x ∈ Resident C) :
    Over D M (fun v => f v = x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact over_fix (binary_flip hf) id ha

theorem spelling_pre (hf : Spells C f) (i : I → J) :
    Spells C (fun v => f (v ∘ i)) := over_pre hf (Sum.map i id)

theorem spelling_change {R : X → (J → W) → Prop} (hf : Spells C f)
    (h : BinaryOver D M (fun x y => R (C.read x) y)) :
    BinaryOver D M (fun x y => R (f x) y) := by
  let a : I → C.slot ⊕ (I ⊕ J) := fun i => .inr (.inl i)
  let b : J → C.slot ⊕ (I ⊕ J) := fun j => .inr (.inr j)
  apply over_congr (over_ex (over_and (over_slice hf a Sum.inl) (over_slice h Sum.inl b)))
  intro v
  constructor
  · rintro ⟨u,e,p⟩
    change f (v ∘ Sum.inl) = C.read u at e
    rw [e]
    exact p
  intro p
  obtain ⟨u,e⟩ := C.onto (f (v ∘ Sum.inl))
  exact ⟨u,e.symm,show R (C.read u) (v ∘ Sum.inr) by rwa [e]⟩

theorem spelling_test {R : X → Y → Prop} (hf : Spells C f) (hg : Spells E g)
    (h : ReadsTwo C E R) : BinaryOver D M (fun a b => R (f a) (g b)) := by
  have a := spelling_change (R := fun x y => R x (E.read y)) hf h
  exact binary_flip (spelling_change (R := fun y x => R (f x) y) hg (binary_flip a))

theorem spelling_eq {v : (J → W) → X} (hf : Spells C f) (hv : Spells C v) :
    BinaryOver D M (fun a b => f a = v b) := spelling_test (R := Eq) hf hv C.kernel

theorem spelling_one {R : X → Prop} (hf : Spells C f) (h : ReadsOne C R) :
    Over D M (fun a => R (f a)) := by
  have t := spelling_change (J := I) (R := fun x _ => R x) hf (over_pre h Sum.inl)
  exact over_pre t (Sum.elim id id)


def PairChart (C : Chart D M X) (E : Chart D M Y) : Chart D M (X × Y) where
  slot := C.slot ⊕ E.slot
  read v := (C.read (v ∘ Sum.inl),E.read (v ∘ Sum.inr))
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨v,rfl⟩ := C.onto x
    obtain ⟨w,rfl⟩ := E.onto y
    exact ⟨Sum.elim v w,rfl⟩
  kernel := by
    apply over_congr (over_and (over_pre C.kernel (Sum.map Sum.inl Sum.inl))
      (over_pre E.kernel (Sum.map Sum.inr Sum.inr)))
    intro v
    exact ⟨fun e => Prod.ext e.1 e.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

theorem pair_spelling (hf : Spells C f) (hg : Spells E g) :
    Spells (PairChart C E) (fun v : I ⊕ J → W => (f (v ∘ Sum.inl),g (v ∘ Sum.inr))) := by
  apply over_congr (over_and (over_pre hf (Sum.map Sum.inl Sum.inl))
    (over_pre hg (Sum.map Sum.inr Sum.inr)))
  intro v
  exact ⟨fun e => Prod.ext e.1 e.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

def TupleChart [Finite A] {B : A → Type} (C : ∀ i, Chart D M (B i)) :
    Chart D M (∀ i, B i) where
  slot := Σ i, (C i).slot
  read v := fun i => (C i).read (fun j => v (⟨i,j⟩ : Σ t, (C t).slot))
  onto := by
    intro x
    choose a h using fun i => (C i).onto (x i)
    exact ⟨fun v => a v.1 v.2,funext h⟩
  kernel := by
    apply over_congr (over_all fun i =>
      over_pre (C i).kernel (Sum.map (fun j => (⟨i,j⟩ : Σ t, (C t).slot)) (fun j => (⟨i,j⟩ : Σ t, (C t).slot))))
    exact fun _ => ⟨fun e => funext e,fun e i => congrFun e i⟩

theorem tuple_spelling [Finite A] {B : A → Type} {C : ∀ i, Chart D M (B i)}
    {H : A → Type} {u : ∀ i, (H i → W) → B i} (h : ∀ i, Spells (C i) (u i)) :
    Spells (TupleChart C) (fun v : (Σ i, H i) → W => fun i => u i (v ∘ Sigma.mk i)) := by
  apply over_congr (over_all fun i => over_pre (h i) (Sum.map (fun j => (⟨i,j⟩ : Σ t, H t)) (fun j => (⟨i,j⟩ : Σ t, (C t).slot))))
  exact fun _ => ⟨fun e => funext e,fun e i => congrFun e i⟩

/-- Turn any formula isolating a point at the specified arguments into
a total definable name, including off the domain of uniqueness. -/
theorem isolate_name (el : ElementaryBase D M) {a : I → W} {x : X}
    {R : (I → W) → X → Prop} (h : BinaryOver D M fun v b => R v (C.read b))
    (at_a : ∀ y, R a y ↔ x = y) :
    ∃ f, Spells C f ∧ f a = x := by
  obtain ⟨b,_⟩ := C.onto x
  have h0 : Over D M (fun _ : C.slot → W => True) :=
    ⟨Empty,inferInstance,.allOf (I := Empty) Empty.elim,Empty.elim,fun p => p.elim,
      fun _ => iff_of_true (fun i => i.elim) trivial⟩
  obtain ⟨d,hd,_⟩ := el _ _ h0 ⟨b,trivial⟩
  let unique := fun v => ∃ y, ∀ z, R v z ↔ y = z
  let hit := fun v y => R v y ∧ ¬ ∃ z, R v z ∧ y ≠ z
  have good : BinaryOver D M fun v b => hit v (C.read b) := by
    let i : I → C.slot ⊕ (I ⊕ C.slot) := fun t => .inr (.inl t)
    let j : C.slot → C.slot ⊕ (I ⊕ C.slot) := fun t => .inr (.inr t)
    apply over_congr (over_and h (over_not (over_ex (over_and (over_slice h i Sum.inl)
      (over_not (over_slice C.kernel j Sum.inl))))))
    intro v
    refine and_congr Iff.rfl (not_congr ?_)
    constructor
    · rintro ⟨z,p⟩
      exact ⟨C.read z,p⟩
    rintro ⟨z,p⟩
    obtain ⟨w,rfl⟩ := C.onto z
    exact ⟨w,p⟩
  have exists_hit : Over D M unique := by
    apply over_congr (over_ex (binary_flip good))
    intro v
    constructor
    · rintro ⟨w,p,r⟩
      exact ⟨C.read w,fun z => ⟨fun t => Classical.byContradiction fun ne => r ⟨z,t,ne⟩,
        fun e => e ▸ p⟩⟩
    rintro ⟨z,gz⟩
    obtain ⟨w,rfl⟩ := C.onto z
    exact ⟨w,(gz _).mpr rfl,fun ⟨y,t,n⟩ => n ((gz y).mp t)⟩
  let f := fun v => if p : unique v then Classical.choose p else C.read d
  have spec (v) (p : unique v) (y) : R v y ↔ f v = y := by
    simp only [f,dite_eq_left p]
    exact Classical.choose_spec p y
  refine ⟨f,?_,(spec a ⟨x,at_a⟩ x).mp ((at_a x).mpr rfl)⟩
  have k : Over D M (fun w => C.read d = C.read w) := over_fix C.kernel id hd
  apply over_congr (over_or (over_and (over_pre exists_hit Sum.inl) h)
    (over_and (over_not (over_pre exists_hit Sum.inl)) (over_pre k Sum.inr)))
  intro v
  by_cases p : unique (v ∘ Sum.inl)
  · simp [p,spec _ p]
  simp [p,f]

end SparseFO
