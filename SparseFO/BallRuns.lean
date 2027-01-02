module
public import SparseFO.LadderBalls
public import SparseFO.Deletion

@[expose] public section
open Filter Finset Function
open scoped Classical
namespace SparseFO

variable {X U V N : Type} {E : X → X → Prop} {P : X → Prop} {a : ℕ → X}
    {r n : ℕ} {u : Ultrafilter ℕ} {x y : X}

theorem path_support (w : Within E P x r y) :
    ∃ S : Finset X, S.card ≤ r+1 ∧ (∀ z ∈ S, P z) ∧ Within E (· ∈ S) x r y := by
  induction r generalizing y with
  | zero => exact ⟨{x},by simp,by simpa using w.1,mem_singleton_self _,w.2⟩
  | succ r ih =>
    rcases w with h|⟨m,z,h,e⟩
    · obtain ⟨S,c,t,p⟩ := ih h
      exact ⟨S,by omega,t,Or.inl p⟩
    obtain ⟨S,c,t,p⟩ := ih h
    refine ⟨insert y S,(card_insert_le ..).trans (by omega),?_,
      Or.inr ⟨mem_insert_self _ _,z,within_mono p (fun _ => mem_insert_of_mem),e⟩⟩
    intro v hv
    rcases mem_insert.mp hv with rfl|g
    · exact m
    exact t _ g

def ClustersAt (u : Ultrafilter ℕ) (a : ℕ → X) (E : X → X → Prop) (r : ℕ)
    (F : Finset X) (x : X) :=
  Mean u fun i => Within E (· ∉ F) (a i) r x

theorem cluster_runs (sym : Simple E) (h : ∀ F, ∃ x, ClustersAt u a E r F x)
    (n : ℕ) : ∃ (d : DeletionRun E (r+r) n) (F : Fin n → Finset X),
      ∀ i, d.live i = (· ∉ F i) ∧ ClustersAt u a E r (F i) (d.c i) := by
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
      Fin.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨d,F,good⟩ := ih
    let G := univ.biUnion fun i => insert (d.c i) (F i ∪ univ.biUnion (d.path i))
    obtain ⟨x,hx⟩ := h G
    have mem (i) : insert (d.c i) (F i ∪ univ.biUnion (d.path i)) ⊆ G :=
      fun _ e => mem_biUnion.mpr ⟨i,mem_univ _,e⟩
    have leg (i) : Within E (d.live i) x (r+r) (d.c i) := by
      obtain ⟨j,w,v⟩ := (Eventually.and hx (good i).2).exists
      rw [(good i).1]
      exact path_plus (within_mono (path_back sym w)
        (fun _ m g => m (mem i (mem_insert_of_mem (mem_union_left _ g))))) v le_rfl
    choose S size sub paths using fun i => path_support (leg i)
    let c : Fin (n+1) → X := Fin.lastCases x d.c
    let K : Fin (n+1) → Finset X := Fin.lastCases G F
    let L : Fin (n+1) → X → Prop := Fin.lastCases (· ∉ G) d.live
    let T : Fin (n+1) → Fin (n+1) → Finset X :=
      Fin.lastCases (fun _ => ∅) (fun i => Fin.lastCases (S i) (d.path i))
    have last (i : Fin (n+1)) : ¬ Fin.last n < i := not_lt.mpr (Fin.le_last _)
    refine ⟨⟨c,L,T,?_,?_,?_,?_,?_,?_⟩,K,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
        obtain ⟨_,w⟩ := Eventually.exists hx
        simpa [c,L] using within_end (P := (· ∉ G)) w
      | cast i => simpa [c,L] using d.present i
    · intro i j lt
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,c,L] at lt ⊢
      · exact mem _ (mem_insert_self _ _)
      exact d.gone _ _ lt
    · intro i j lt
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,T,L] at lt ⊢
      · exact sub _
      exact d.inside _ _ lt
    · intro i j lt
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,T] at lt ⊢
      · exact size _
      exact d.length _ _ lt
    · intro i j lt
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,c,T] at lt ⊢
      · exact paths _
      exact d.walks _ _ lt
    · intro i j k lt gt
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        cases k using Fin.lastCases <;> simp [last,T,L] at lt gt ⊢
      · exact fun _ e => mem _ (mem_insert_of_mem
          (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,e⟩)))
      exact d.deleted _ _ _ lt gt
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [c,L,K] using hx
      | cast i => simpa [c,L,K] using good i

theorem scatter_filter (sym : Simple E) (nd : ∀ r, ∃ k, ¬ CliqueMinor E r k)
    (u : Ultrafilter ℕ) (a : ℕ → X) (r : ℕ) :
    ∃ F, ∀ x, ¬ ClustersAt u a E r F x := by
  by_contra! h
  obtain ⟨k,ban⟩ := nd (r+r)
  obtain ⟨d,_⟩ := cluster_runs sym h
    (RunBudget (r+r) k ((k + k*(1+k*(r+r+1)))*(k+1)+1))
  exact ban (deletion_minor d sym le_rfl)

end SparseFO
