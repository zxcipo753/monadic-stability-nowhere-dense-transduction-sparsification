module
public import SparseFO.SequentialTape

@[expose] public section
open Function Finset
namespace SparseFO
abbrev SymbolSet (L : ℕ → Type) := Σ k, L k
abbrev TapeKey (L : ℕ → Type) (m : ℕ) := Σ z : SymbolSet L, Fin z.1 → Fin m

variable {L : ℕ → Type} (c : SymbolIndex L) {w m : ℕ}

/-- Both dense and sparse tables use the same typed addresses. -/
structure InputRecords (L : ℕ → Type) (m : ℕ) where
  entries : List (TapeKey L m × Bool)
  once : (entries.map Prod.fst).Nodup

def packLine (x : TapeKey L m × Bool) : TapeLine m := (c x.1.1,List.ofFn x.1.2,x.2)

def recordsTape (R : InputRecords L m) := R.entries.map (packLine c)

def recordsInput (R : InputRecords L m) : StructureOn L (Fin m) :=
  fun k r v => (⟨⟨k,r⟩,v⟩,true) ∈ R.entries

theorem records_input (R : InputRecords L m) (x : Fin m) :
    SuppliedData c (tapeTable (recordsTape c R) x) = recordsInput R := by
  funext k r v
  apply propext
  apply (tape_read (c ⟨k,r⟩) (List.ofFn v) (recordsTape c R)).1.trans
  constructor
  · intro e
    obtain ⟨⟨⟨i,u⟩,b⟩,g,t⟩ := List.mem_map.mp e
    obtain ⟨a,d,f⟩ := Prod.mk.inj t |>.imp_right Prod.mk.inj
    have j : i = ⟨k,r⟩ := c.injective a
    subst i
    cases List.ofFn_injective d
    cases f
    exact g
  exact fun g => List.mem_map.mpr ⟨_,g,rfl⟩

variable [Fintype (SymbolSet L)]

def recordsCount (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) : LoopBound :=
  ⟨Fintype.card (SymbolSet L),w+1⟩

def lineBound (w : ℕ) : LoopBound :=
  ⟨2*(univ.sup c+1)+3*(w+1)+8,1⟩

def recordsBound (w : ℕ) :=
  ((recordsCount L w).times (lineBound c w)).plus (.fixed 1)

theorem records_count (a : Fits L w) (R : InputRecords L m) :
    R.entries.length ≤ (recordsCount L w).atSize m := by
  classical
  have h : (R.entries.map Prod.fst).length ≤ Fintype.card (TapeKey L m) :=
    List.Nodup.length_le_card R.once
  rw [List.length_map] at h
  refine h.trans ?_
  unfold TapeKey
  rw [Fintype.card_sigma]
  have len (z : SymbolSet L) : z.1 ≤ w+1 := by
    rcases z with ⟨_|k,r⟩
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (a k r)
  refine (sum_le_sum (s := univ) (g := fun _ => (m+1)^(w+1)) (fun z _ => ?_)).trans ?_
  · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) (len z))
  rw [sum_const,card_univ,smul_eq_mul]
  exact le_rfl

theorem line_bound (a : Fits L w) (x : TapeKey L m × Bool) :
    lineSpace (packLine c x) ≤ (lineBound c w).atSize m := by
  have h : c x.1.1 ≤ univ.sup c := le_sup (mem_univ _)
  have ar : x.1.1.1 ≤ w+1 := by
    rcases x with ⟨⟨⟨_|k,r⟩,v⟩,b⟩
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (a k r)
  simp only [lineSpace,packLine,List.length_ofFn,lineBound,LoopBound.atSize,pow_one]
  have d := Nat.mul_le_mul (show 2*m+3 ≤ 3*(m+1) by omega) ar
  have f := Nat.mul_le_mul_right (m+1) (show 2*(c x.1.1+1) ≤ 2*(univ.sup c+1) by omega)
  nlinarith

theorem records_bound (a : Fits L w) (R : InputRecords L m) :
    tapeSpace (recordsTape c R) ≤ (recordsBound c w).atSize m := by
  have h (s : List (TapeKey L m × Bool)) :
      ((s.map (packLine c)).map lineSpace).sum ≤ s.length * (lineBound c w).atSize m := by
    induction s with
    | nil => simp
    | cons x s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add ih (line_bound c a x)
  exact loops_plus ((h _).trans (loops_times (records_count a R) le_rfl)) (loops_fixed 1 _)

end SparseFO
