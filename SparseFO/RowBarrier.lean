module
public import SparseFO.DefinableCuts

@[expose] public section
open Finset Filter Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X U V N : Type} {D : StructureOn L X} {M : Set X}
    {E G : X → X → Prop} {r : ℕ} {x y : X} {a b : ℕ → X}

def FirstHits (D : StructureOn L X) (M : Set X) (E : X → X → Prop) (r : ℕ) (x : X) :=
  {y | InClosure D M y ∧ ∃ z, Within E (fun v => ¬ InClosure D M v) x r z ∧ E z y}

theorem first_finite (h : PairTest D M E) (sym : Simple E)
    (nd : ∀ r, ∃ n, ¬ CliqueMinor E r n) (r : ℕ) (x : X) :
    (FirstHits D M E r x).Finite := by
  by_contra inf
  let A := FirstHits D M E r x
  let _ : Infinite A := Set.Infinite.to_subtype inf
  let f := Infinite.natEmbedding ↥A
  obtain ⟨n,ban⟩ := nd (r+r+1+1)
  let l := fun i : Fin n => (f i.val).val
  let t := fun j : Fin n => (f (n+j.val)).val
  apply ban
  apply bridges_minor l t
  · exact fun i j e => Fin.ext (f.injective (Subtype.ext e))
  · exact fun i j e => Fin.ext (Nat.add_left_cancel (f.injective (Subtype.ext e)))
  · intro i j e
    have le : i.val = n+j.val := f.injective (Subtype.ext e)
    omega
  intro i j
  obtain ⟨m,u,p,g⟩ := (f i.val).property
  obtain ⟨k,v,q,e⟩ := (f (n+j.val)).property
  exact closure_bridges h m k ⟨u,v,sym.2 _ _ g,path_plus (path_back sym p) q le_rfl,e⟩

theorem before_hit {S : Finset X} (out : ¬ InClosure D M x)
    (cover : ∀ y ∈ FirstHits D M E r x, y ∈ S)
    (w : Within E (· ∉ S) x r y) : ¬ InClosure D M y := by
  suffices aux : ∀ d ≤ r, ∀ z, Within E (· ∉ S) x d z →
      Within E (fun v => ¬ InClosure D M v) x d z from
    within_end (P := fun v => ¬ InClosure D M v) (aux r le_rfl _ w)
  intro d
  induction d with
  | zero => exact fun _ z h => ⟨out,h.2⟩
  | succ d ih =>
    intro le z h
    rcases h with h|⟨m,u,k,e⟩
    · exact Or.inl (ih (by omega) z h)
    have p := ih (by omega) _ k
    exact Or.inr ⟨fun bad => m (cover z ⟨bad,u,within_longer p (by omega),e⟩),u,p,e⟩

def SameRows (D : StructureOn L X) (M : Set X) (a : ℕ → X) :=
  ∀ T, Over D M T → ∀ i, T (Point (a i)) ↔ T (Point (a 0))

theorem row_barrier (h : PairTest D M E) (sym : Simple E)
    (nd : ∀ r, ∃ n, ¬ CliqueMinor E r n) (same : SameRows D M a)
    (inj : Injective a) (r : ℕ) :
    ∃ S : Finset X, ∀ i y, Within E (· ∉ S) (a i) r y → y ∉ M := by
  have out : ¬ InClosure D M (a 0) := by
    rintro ⟨S,s,m⟩
    let f := fun i => (⟨a i,(same _ s i).mpr m⟩ : ↥S)
    let _ := Finite.of_injective f (fun _ _ e => inj (congrArg Subtype.val e))
    exact not_finite ℕ
  obtain ⟨S,s,cover⟩ := closure_cover (first_finite h sym nd r (a 0)) (fun _ m => m.1)
  refine ⟨S,fun i y w hy => ?_⟩
  have pred : VariableSet (I := TwoRoles) D M (fun _ z => z ∉ S) :=
    fun _ j => over_not (named_mem s j)
  have p := path_over h (P := fun _ z => z ∉ S) pred r (id : TwoRoles → TwoRoles)
    (.inr ()) (.inl ())
  have q := over_fix p id (a := Point y) (fun _ => hy)
  exact before_hit out cover ((same _ q i).mp w) (closure_mem hy)

theorem path_off_dense (guard : ∀ x y, G x y → x ∈ M ∨ E x y)
    {F : Finset X} (far : ∀ y, Within E (· ∉ F) x r y → y ∉ M)
    (w : Within G (· ∉ F) x r y) : Within E (· ∉ F) x r y := by
  induction r generalizing y with
  | zero => exact w
  | succ r ih =>
    have step := fun z => ih (y := z) (fun v t => far v (Or.inl t))
    rcases w with w|⟨m,z,p,g⟩
    · exact Or.inl (step _ w)
    exact Or.inr ⟨m,z,step z p,(guard _ _ g).resolve_left (far z (Or.inl (step z p)))⟩

theorem no_equal_ladder {H : Facts U V N X} {p : Sentence U V N 2}
    (h : PairTest D M E) (sym : Simple E) (nd : ∀ r, ∃ n, ¬ CliqueMinor E r n)
    (support : ∀ v x y, H.binary v x y → x = y ∨ E x y ∨ x ∈ M ∧ y ∈ M)
    (same : SameRows D M a) (lad : ∀ i j, ProbeAt H p (a i) (b j) ↔ i ≤ j) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let r := Sight p + Sight p
  have inj : Injective a := by
    intro i j e
    exact le_antisymm ((lad i j).mp (by rw [e]; exact (lad j j).mpr le_rfl))
      ((lad j i).mp (by rw [← e]; exact (lad i i).mpr le_rfl))
  obtain ⟨S,far⟩ := row_barrier h sym nd same inj r
  obtain ⟨F,none⟩ := scatter_filter sym nd u a r
  let G := fun v w => E v w ∨ v ∈ M ∧ w ∈ M ∧ v ≠ w
  have gs : Simple G := ⟨fun x e => e.elim (sym.1 x) (fun g => g.2.2 rfl),
    fun x y e => e.imp (sym.2 x y) (fun g => ⟨g.2.1,g.1,g.2.2.symm⟩)⟩
  have guard (v x y) (hit : H.binary v x y) : x = y ∨ G x y := by
    by_cases eq : x = y
    · exact Or.inl eq
    exact Or.inr (((support v x y hit).resolve_left eq).imp_right fun g => ⟨g.1,g.2,eq⟩)
  obtain ⟨y,m⟩ := ladder_ball (u := u) (Ultrafilter.of_le _) lad guard gs (S ∪ F)
  apply none y
  apply Eventually.mono m
  intro i w
  have cut : ∀ z, Within E (· ∉ S ∪ F) (a i) r z → z ∉ M :=
    fun z e => far i z (within_mono e (fun _ g t => g (mem_union_left _ t)))
  have sub : ∀ x y, G x y → x ∈ M ∨ E x y := fun _ _ g => g.symm.imp_left And.left
  exact within_mono (path_off_dense sub cut w) fun _ g t => g (mem_union_right _ t)

end SparseFO
