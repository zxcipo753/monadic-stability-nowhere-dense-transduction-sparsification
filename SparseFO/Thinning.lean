module
public import SparseFO.Limits

@[expose] public section
open Filter
namespace SparseFO

variable {C : Type} [Finite C]

theorem frequent_color (U : Ultrafilter ℕ) (f : ℕ → C) :
    ∃ c, ∀ᶠ i in (U : Filter ℕ), f i = c :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun i => ⟨f i,rfl⟩)

theorem select_triples (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop)
    (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → Prop)
    (hp : ∀ᶠ i in (U : Filter ℕ), P i)
    (hq : ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), Q i j)
    (hr : ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), ∀ᶠ k in (U : Filter ℕ), R i j k)
    (m : ℕ) : ∃ f : Fin m → ℕ, StrictMono f ∧ (∀ i, P (f i)) ∧
      (∀ i j, i < j → Q (f i) (f j)) ∧ ∀ i j k, i < j → j < k → R (f i) (f j) (f k) := by
  induction m generalizing P Q with
  | zero => exact ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨x,a,b,d⟩ := (hp.and (hq.and hr)).exists
    obtain ⟨f,mono,p,q,r⟩ := ih (fun y => P y ∧ Q x y ∧ x < y)
      (fun y z => Q y z ∧ R x y z)
      (hp.and (b.and ((eventually_gt_atTop x).filter_mono top)))
      ((hq.and d).mono fun _ h => h.1.and h.2)
    refine ⟨Fin.cons x f,?_,Fin.cases a (fun i => (p i).1),?_,?_⟩
    · intro i j lt
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at lt ⊢
      · exact (p _).2.2
      · exact mono lt
    · intro i j lt
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at lt ⊢
      · exact (p _).2.1
      · exact (q _ _ lt).1
    · intro i j k ij jk
      cases k using Fin.cases
      · exact (Fin.not_lt_zero _ jk).elim
      cases j using Fin.cases
      · exact (Fin.not_lt_zero _ ij).elim
      cases i using Fin.cases
      · exact (q _ _ (Fin.succ_lt_succ_iff.mp jk)).2
      · exact r _ _ _ (Fin.succ_lt_succ_iff.mp ij) (Fin.succ_lt_succ_iff.mp jk)

def Homogeneous (m : ℕ) (f : ℕ → ℕ → ℕ → C) (N : ℕ) :=
  ∃ (v : Fin m → ℕ) (c : C), StrictMono v ∧ (∀ i, v i < N) ∧
    ∀ i j k, i < j → j < k → f (v i) (v j) (v k) = c

theorem triple_ramsey (C : Type) [Finite C] (m : ℕ) :
    ∃ N, ∀ f : ℕ → ℕ → ℕ → C, Homogeneous m f N := by
  classical
  by_contra! h
  choose bad fail using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have top : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose g hg using fun i j k => frequent_color U (fun N => bad N i j k)
  choose b hb using fun i j => frequent_color U (g i j)
  choose a ha using fun i => frequent_color U (b i)
  obtain ⟨c,hc⟩ := frequent_color U a
  have ht : ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), ∀ᶠ k in (U : Filter ℕ),
      g i j k = c :=
    hc.mono fun i hi => (ha i).mono fun j hj =>
      (hb i j).mono fun k hk => hk.trans (hj.trans hi)
  obtain ⟨v,mv,_,_,hv⟩ := select_triples U top (fun _ => True) (fun _ _ => True)
    _ (Eventually.of_forall fun _ => trivial)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial) ht m
  have large : ∀ᶠ N in (U : Filter ℕ), ∀ i, v i < N :=
    eventually_all.mpr fun i => (eventually_gt_atTop (v i)).filter_mono top
  have matchAll : ∀ᶠ N in (U : Filter ℕ), ∀ i j k,
      bad N (v i) (v j) (v k) = g (v i) (v j) (v k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => hg _ _ _
  obtain ⟨N,lt,eq⟩ := (large.and matchAll).exists
  exact fail N ⟨v,c,mv,lt,fun i j k ij jk => (eq i j k).trans (hv i j k ij jk)⟩

end SparseFO
