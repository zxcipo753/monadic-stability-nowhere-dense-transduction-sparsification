module
public import SparseFO.Sequence

@[expose] public section
open Filter
namespace SparseFO

variable {K : Type} {k m n b : ℕ} {T : ℕ → Option FormulaCode}
  {len : K → ℕ} {req : K → FormulaCode}

def PrefixPair (n : ℕ) (x y : Blocks) : Fin (n+2) → Blocks :=
  Fin.append (fun i : Fin n => Early i.val) (Fin.cons x (fun _ : Fin 1 => y))

theorem prefix_pair_increasing {x y : Blocks} (before : ∀ j < n, Early j < x)
    (lt : x < y) : StrictMono (PrefixPair n x y) := by
  have two : StrictMono (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → Blocks) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact lt
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [PrefixPair,Fin.append_left]
    exact Sum.Lex.inl_lt_inl_iff.mpr h
  · rename_i i j
    rw [PrefixPair,Fin.append_left,Fin.append_right]
    exact lt_of_lt_of_le (before i.val i.isLt) (two.monotone (Fin.zero_le j))
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at h
    omega
  · simp only [PrefixPair,Fin.append_right]
    apply two
    simpa using h

variable {u : Ultrafilter (Placement K Blocks)}

theorem shift_pair (law : IndexLaw u) {x y z w : Blocks}
    (x0 : ∀ j < n, Early j < x) (xy : x < y)
    (z0 : ∀ j < n, Early j < z) (zw : z < w)
    (P : ∀ a : StageOf K, (Fin n → Fin a.2) → Fin a.2 → Fin a.2 → Prop) :
    Mean u (fun t => P t.stage (History n t) (t.pos x) (t.pos y)) ↔
    Mean u (fun t => P t.stage (History n t) (t.pos z) (t.pos w)) := by
  have h := law.same _ _ (prefix_pair_increasing x0 xy) (prefix_pair_increasing z0 zw)
    (fun a v => P a (v ∘ Fin.castAdd 2) (v (Fin.natAdd n (0 : Fin 2)))
      (v (Fin.natAdd n (1 : Fin 2))))
  simp only [Function.comp_def,PrefixPair,Fin.append_left,Fin.append_right] at h
  exact h

variable (D : Models T k len req)

def RowExtra (maps : ∀ m, Set (RowMap D m)) : Set (Lifted D) :=
  {x | ∃ m, ∃ f ∈ maps m, ∃ j i, x = AtRow D f (Early j) i}

theorem extra_prefix (maps : ∀ m, Set (RowMap D m)) (x) (hx : x ∈ RowExtra D maps) :
    PrefixOnly D x := by
  obtain ⟨_,f,_,j,i,rfl⟩ := hx
  exact ⟨j+1,fun a v => f a ((D a).row (v (Fin.last j))) i,fun _ => rfl⟩

def PairValues (u : Ultrafilter (Placement K Blocks))
    (F : ∀ a : StageOf K, (Fin k → (D a).dom) → (Fin k → (D a).dom) → (D a).dom)
    (x y : Blocks) : Ambient D u :=
  LiftPoint u fun w => F w.stage ((D w.stage).row (w.pos x)) ((D w.stage).row (w.pos y))

theorem outside_pair (law : IndexLaw u) (maps : ∀ m, Set (RowMap D m))
    (F : ∀ a : StageOf K, (Fin k → (D a).dom) → (Fin k → (D a).dom) → (D a).dom)
    (diff : ∀ x y z w, x < y → y < z → z < w → PairValues D u F x y ≠ PairValues D u F z w)
    {p q : ℕ} (lt : p < q) :
    PairValues D u F (Late p) (Late q) ∉ FirstHull D u (RowExtra D maps) := by
  rintro ⟨x,hx,e⟩
  obtain ⟨n,f,hf⟩ := generated_history D (extra_prefix D maps) hx
  let P := fun a v i j => f a v = F a ((D a).row i) ((D a).row j)
  have hit := (lift_equal u _ _).mp e
  have first : Mean u (fun t => P t.stage (History n t) (t.pos (Late p)) (t.pos (Late q))) :=
    Filter.Eventually.mono hit fun t h => (hf t).symm.trans h
  have early : ∀ j < n, Early j < Early n := fun _ h => Sum.Lex.inl_lt_inl_iff.mpr h
  have step : Early n < Early (n+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
  have last : Late p < Late q := Sum.Lex.inr_lt_inr_iff.mpr lt
  have move := (shift_pair law (fun j _ => Sum.Lex.inl_lt_inr j p) last early step P).mp first
  apply diff _ _ _ _ step (Sum.Lex.inl_lt_inr _ _) last
  exact Eq.trans ((lift_equal u _ _).mpr (Filter.Eventually.mono move
    fun t h => (hf t).trans h)).symm e

theorem outside_single (law : IndexLaw u) (maps : ∀ m, Set (RowMap D m))
    (F : ∀ a : StageOf K, (Fin k → (D a).dom) → (D a).dom)
    (diff : Function.Injective (fun x : Blocks =>
      LiftPoint u (X := AtPlace D) fun w => F w.stage ((D w.stage).row (w.pos x)))) (p : ℕ) :
    (LiftPoint u (X := AtPlace D) fun w => F w.stage ((D w.stage).row (w.pos (Late p)))) ∉
      FirstHull D u (RowExtra D maps) :=
  outside_pair D law maps (fun a x _ => F a x)
    (fun _ _ _ _ a b _ => diff.ne (ne_of_lt (a.trans b))) (Nat.lt_succ_self p)

theorem earlier_witness (law : IndexLaw u) (maps : ∀ m, Set (RowMap D m))
    {f : RowMap D m} (hf : f ∈ maps m) (g : RowMap D b)
    {p q : ℕ} (lt : p < q) (v : List (Ambient D u))
    (hv : ∀ x ∈ v, x ∈ FirstHull D u (RowExtra D maps)) (φ : FormulaCode)
    (hit : CodeSat (SequenceModel D u) φ
      (v ++ RowValues D u f (Late p) ++ RowValues D u g (Late q))) :
    ∃ j, (∀ x ∈ RowValues D u f (Early j), x ∈ FirstHull D u (RowExtra D maps)) ∧
      CodeSat (SequenceModel D u) φ
        (v ++ RowValues D u f (Early j) ++ RowValues D u g (Late q)) := by
  obtain ⟨a,ha,rfl⟩ := hull_list D u _ _ hv
  obtain ⟨n,F,hF⟩ := list_history D a (fun x hx =>
    generated_history D (extra_prefix D maps) (ha x hx))
  let P := fun d v i j => CodeSat (D d).model φ
    (F d v ++ List.ofFn (f d ((D d).row i)) ++ List.ofFn (g d ((D d).row j)))
  have bridge (r : Blocks) :
      CodeSat (SequenceModel D u) φ
        (a.map (LiftPoint u) ++ RowValues D u f r ++ RowValues D u g (Late q)) ↔
      Mean u (fun t => P t.stage (History n t) (t.pos r) (t.pos (Late q))) := by
    have h := ultra_truth u (Factors D) φ
      (a ++ List.ofFn (AtRow D f r) ++ List.ofFn (AtRow D g (Late q)))
    simp only [List.map_append,List.map_ofFn,Fiber] at h
    apply h.trans
    apply mean_congr
    intro t
    unfold P
    rw [← hF]
    rfl
  refine ⟨n,?_,(bridge _).mpr ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨_,fun _ sub _ _ _ => sub ⟨m,f,hf,n,i,rfl⟩,rfl⟩
  exact (shift_pair law (fun j _ => Sum.Lex.inl_lt_inr j p) (Sum.Lex.inr_lt_inr_iff.mpr lt)
    (fun _ h => Sum.Lex.inl_lt_inl_iff.mpr h) (Sum.Lex.inl_lt_inr n q) P).mp
      ((bridge _).mp hit)

theorem arbitrary_lengths (h : ∀ (s : Finset K) (n : ℕ),
    ∃ m ≥ n, Nonempty (ListModel T k len req (s,m))) :
    Nonempty (Models T k len req) := by
  classical
  refine ⟨fun a => Classical.choice ?_⟩
  obtain ⟨m,ge,⟨d⟩⟩ := h a.1 a.2
  exact ⟨⟨d.dom,d.model,d.theory,d.row ∘ Fin.castLE ge,fun j hj f hf =>
    d.schemes j hj (Fin.castLE ge ∘ f) (fun _ _ lt => hf lt)⟩⟩

theorem sequence_exists (h : ∀ (s : Finset K) (n : ℕ),
    ∃ m ≥ n, Nonempty (ListModel T k len req (s,m))) :
    ∃ (d : Models T k len req) (v : Ultrafilter (Placement K Blocks)), IndexLaw v ∧
      (∀ i p, T i = some p → CodeSat (SequenceModel d v) p []) ∧
      (∀ j (f : Fin (len j) → Blocks), StrictMono f →
        CodeSat (SequenceModel d v) (req j) (FlattenRows (SequenceEntry d v ∘ f))) ∧
      (∀ n (f g : Fin n → Blocks), StrictMono f → StrictMono g → ∀ p,
        CodeSat (SequenceModel d v) p (FlattenRows (SequenceEntry d v ∘ f)) ↔
        CodeSat (SequenceModel d v) p (FlattenRows (SequenceEntry d v ∘ g))) ∧
      ∀ maps, ElementaryPart (SequenceModel d v) (FirstHull d v (RowExtra d maps)) ∧
        ∀ j i, SequenceEntry d v (Early j) i ∈ FirstHull d v (RowExtra d maps) := by
  obtain ⟨d⟩ := arbitrary_lengths h
  obtain ⟨v,law⟩ := index_limit K Blocks
  exact ⟨d,v,law,still_models d v,extracted_schemes d v law,
    fun _ => indiscernible d v law,fun maps => ⟨hull_elementary d v _,early_in_hull d v _⟩⟩

end SparseFO
