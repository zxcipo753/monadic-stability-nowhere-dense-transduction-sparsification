module
public import SparseFO.ListFormulas
import all SparseFO.Role

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

abbrev GridArgs (I : Type) (k : ℕ) := (I × Fin k) ⊕ I

def CallBody (r : Bare L I) (k : ℕ) : List I → (I → GridArgs I k) → Bare L (GridArgs I k)
  | [],f => .subst id f r
  | i::t,f => BitRule (k := k) Vote (fun j => CallBody r k t (update f i (.inl (i,j))))

omit [Fintype I] in
theorem call_body (r : Bare L I) (k : ℕ) (t : List I) (f : I → GridArgs I k)
    (D : StructureOn L X) (v : GridArgs I k → X) :
    Interp D (CallBody r k t f) v ↔
    Eval (FlatMatrix D r) (fun i j => v (.inl (i,j))) t (v ∘ f) := by
  induction t generalizing f with
  | nil => exact Iff.rfl
  | cons i t ih =>
    rw [CallBody,bit_rule,Eval]
    apply iff_of_eq
    apply congrArg Vote
    funext j
    rw [propext (ih _)]
    have e : v ∘ update f i (.inl (i,j)) = update (v ∘ f) i (v (.inl (i,j))) := by
      funext z
      by_cases h : z = i <;> simp [h]
    rw [e]; rfl

def HasLists (D : StructureOn L X) (g : I → Bare L (Fin k ⊕ Unit)) (s : Finset I)
    (x : I → X) (p : I → Fin k → X) := ∀ i ∈ s, RuleGraph D (g i) (p i) (x i)

def PromotedCall (r : Bare L I) (g : I → Bare L (Fin k ⊕ Unit)) (s : Finset I) : Bare L I :=
  .ex (I := I × Fin k) (.conj (.allOf fun i : ↥s =>
      .subst id (Sum.elim (fun j => Sum.inl (i.val,j)) (fun _ => Sum.inr i.val)) (g i.val))
    (CallBody r k s.toList Sum.inr))

omit [Fintype I] [DecidableEq I] in
theorem graph_at_list (g : Bare L (Fin k ⊕ Unit)) (i : I)
    (D : StructureOn L X) (x : I → X) (v : I × Fin k → X) :
    Interp D (.subst id (Sum.elim (fun j => .inl (i,j)) (fun _ => .inr i)) g) (Sum.elim v x) ↔
    RuleGraph D g (fun j => v (i,j)) (x i) := by
  have e : Sum.elim v x ∘ Sum.elim (fun j => Sum.inl (i,j)) (fun _ : Unit => Sum.inr i) =
      Sum.elim (fun j => v (i,j)) (Point (x i)) := by funext a; cases a <;> rfl
  simp only [Interp,RealSat,comp_id,e,RuleGraph]

theorem call_formula (D : StructureOn L X) (r : Bare L I) (g : I → Bare L (Fin k ⊕ Unit))
    (s : Finset I) (x : I → X) :
    Interp D (PromotedCall r g s) x ↔
      ∃ p, HasLists D g s x p ∧ Eval (FlatMatrix D r) p s.toList x := by
  have e (v : I × Fin k → X) := call_body r k s.toList Sum.inr D (Sum.elim v x)
  constructor
  · rintro ⟨v,h,t⟩
    exact ⟨fun i j => v (i,j),fun i hi => (graph_at_list _ _ _ _ _).mp (h ⟨i,hi⟩),(e v).mp t⟩
  rintro ⟨p,h,t⟩
  exact ⟨fun z => p z.1 z.2,fun i => (graph_at_list _ _ _ _ _).mpr (h i i.property),(e _).mpr t⟩

omit [Fintype I] in
theorem list_validity (img : ProfileData D u q r g l)
    {s : Finset I} {x : I → X} {p : I → Fin k → X} (h : HasLists D g s x p) :
    ∀ i ∈ s.toList, Valid l (FlatMatrix D r) i (p i) :=
  fun i hi => ((img i).typed _ _ (h i (mem_toList.mp hi))).1.2.2

theorem eval_call (img : ProfileData D u q r g l) (big : 2*(l^2+l) < k)
    {s : Finset I} {x : I → X} {p : I → Fin k → X} (h : HasLists D g s x p)
    {t : List I} (perm : s.toList.Perm t) :
    Interp D (PromotedCall r g s) x ↔ Eval (FlatMatrix D r) p t x := by
  rw [call_formula]
  have e (w) (a : HasLists D g s x w) :
      Eval (FlatMatrix D r) w s.toList x = Eval (FlatMatrix D r) p t x :=
    simultaneous big (nodup_toList _) perm (list_validity img a) (list_validity img h)
      (fun i hi => ((img i).kernel _ _ _ _ (a i (mem_toList.mp hi)) (h i (mem_toList.mp hi))).mp rfl)
      (fun _ _ => rfl)
  exact ⟨fun ⟨w,a,b⟩ => (e w a).mp b,fun b => ⟨p,h,(e p h).mpr b⟩⟩

def GuardedOn (D : StructureOn L X) (u : I → Bare L Unit) (r : Bare L I) :=
  ∀ x, Interp D r x → InRoles D u x

omit [Fintype I] in
theorem eval_origin (typed : GuardedOn D u r) (p : I → Fin k → X) (t : List I) (x : I → X)
    (yes : Eval (FlatMatrix D r) p t x) :
    ∀ i ∉ t, InsideTag D (u i) (x i) := by
  induction t generalizing x with
  | nil => exact fun i _ => typed x yes i
  | cons j t ih =>
    let a := Line (Eval (FlatMatrix D r) p t) j (p j) x
    have pos : 0 < (univ.filter a).card := by
      change k < 2*(univ.filter a).card at yes
      omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    intro i hi
    obtain ⟨ne,ht⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    have h := ih (update x j (p j z)) (mem_filter.mp hz).2 i ht
    rwa [update_of_ne ne] at h

def NextRoles (u q : I → Bare L Unit) (s : Finset I) (i : I) :=
  if i ∈ s then q i else u i

theorem call_guarded (img : ProfileData D u q r g l) (typed : GuardedOn D u r) (s : Finset I) :
    GuardedOn D (NextRoles u q s) (PromotedCall r g s) := by
  intro x hit i
  obtain ⟨p,h,b⟩ := (call_formula _ _ _ _ _).mp hit
  unfold NextRoles
  split
  next m => exact ((img i).typed _ _ (h i m)).2
  next m => exact eval_origin typed p _ _ b i (mt mem_toList.mp m)

end
end SparseFO
