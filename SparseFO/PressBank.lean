module
public import SparseFO.PressRun
public import SparseFO.NumericScan

@[expose] public section
open Function Finset
namespace SparseFO

variable {n m C e : ℕ} {I J : Type}

noncomputable def positions (p : Assembly n I) :=
  panelVisits (fun _ => 0) (fun _ => 0) p

def Makes (C e : ℕ) (a : Press n (Assembly n I)) (p : Assembly n I) :=
  a.out = p ∧ a.cost ≤ e+C*positions p

theorem makes_extra {a : Press n (Assembly n I)} {p : Assembly n I} {b : ℕ}
    (h : Makes C e a p) (u : e ≤ b) : Makes C b a p :=
  ⟨h.1,h.2.trans (Nat.add_le_add_right u _)⟩

variable [Fintype J] (o : BinderOrder J)

/-- Write subprograms into a numerical bank, then compile its body. -/
def pressBank (src : J → Press n (Assembly n I))
    (body : Press n (Assembly n (Fin (Fintype.card J)))) : Press n (Assembly n I) :=
  (fillBank fun i => src (o.symm i)).join body (.bank _)

theorem bank_account (src : J → Press n (Assembly n I))
    (body : Press n (Assembly n (Fin (Fintype.card J))))
    (f : J → Assembly n I) (q : Assembly n (Fin (Fintype.card J))) (a : J → ℕ)
    (v : ∀ j, Makes C (a j) (src j) (f j)) (w : Makes C e body q) (big : 2 ≤ C) :
    (pressBank o src body).out = namedBank o f q ∧
      (pressBank o src body).cost + (C-2) + (C-1)*Fintype.card J ≤
        (∑ j, a j) + e + C*positions (namedBank o f q) := by
  have t : (∑ j, (src j).cost) ≤ (∑ j, a j) + C*(∑ j, positions (f j)) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => (v j).2
  have p : positions (namedBank o f q) =
      1 + (Fintype.card J + ∑ j, positions (f j)) + positions q := by
    rw [positions,namedBank,panelVisits,sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    simp only [positions]
    rw [Fintype.sum_equiv o.symm _ (fun j => panelVisits (fun _ => 0) (fun _ => 0) (f j)) (fun _ => rfl)]
  rw [pressBank,join_result,bank_result,join_cost,bank_cost,sum_add_distrib]
  refine ⟨?_,?_⟩
  · simp only [w.1,fun j => (v j).1,namedBank]
  rw [Fintype.sum_equiv o.symm _ (fun j => (src j).cost) (fun _ => rfl)]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,p,mul_add,Nat.sub_mul,one_mul]
  have u := w.2
  have z := Nat.le_mul_of_pos_left (Fintype.card J) (show 0 < C by omega)
  omega

theorem press_bank (src : J → Press n (Assembly n I))
    (body : Press n (Assembly n (Fin (Fintype.card J))))
    (f : J → Assembly n I) (q : Assembly n (Fin (Fintype.card J))) (a : J → ℕ)
    (v : ∀ j, Makes C (a j) (src j) (f j)) (w : Makes C e body q) (big : 2 ≤ C) :
    Makes C ((∑ j, a j)+e) (pressBank o src body) (namedBank o f q) := by
  obtain ⟨h,t⟩ := bank_account o src body f q a v w big
  exact ⟨h,by omega⟩

end SparseFO
