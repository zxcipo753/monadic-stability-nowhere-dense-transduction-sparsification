module
public import SparseFO.ChildTables

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (L 0)] [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    {n k m w : ℕ} (c : SymbolIndex L) (a : Fits L w)

variable (R : InputFamily L (m+1)) (i : Fin m)

def sentPrefix := loadInput c (0 : Fin (i.val+1)) (sendInput (restrictionInput R i.castSucc))
def sentIndex := codeIndex c a (0 : Fin (i.val+1)) (sendInput (restrictionInput R i.castSucc))

omit [Fintype (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem sent_prefix :
    tapeModel c (sentPrefix c R i) (0 : Fin (i.val+1)) = prefixReduct (extensionData R i.succ) := by
  have e := load_correct c (0 : Fin (i.val+1)) (restrictionInput R i.castSucc)
  refine e.trans ?_
  funext d r u
  exact propext (preceding_input R i.succ i.castSucc rfl d r u).symm

omit [Fintype (L 0)] in
theorem sent_index (j : Fin (k+2))
    (h : DecodedAt (UniversalSchedule a) k (prefixReduct (extensionData R i.succ)) j) :
    j.val = sentIndex c a R i + 1 := by
  apply selected_unique h.1
  refine .inr ⟨⟨(0 : Fin (i.val+1))⟩,sentIndex c a R i,?_,rfl⟩
  have u := code_index c a (0 : Fin (i.val+1)) (restrictionInput R i.castSucc)
  have b := (load_correct c (0 : Fin (i.val+1)) (restrictionInput R i.castSucc)).symm.trans
    (sent_prefix c R i)
  exact b ▸ u

def TransferRows (S : ℕ → SchemeData L) (t : ℕ) [SchemeWiring (S t)]
    (s : InputTape (i.val+1)) (k : ℕ) (v : ℕ) (j : Fin (k+2)) :=
  let x := (0 : Fin (i.val+1))
  let D := tapeModel c s x
  ∃ (hi : t ≤ k) (u w : ℕ) (p : TestBank t (i.val+1)) (q : RowBank (S t) (i.val+1)),
    j = handoffIndex hi ∧ Installations D (testQuestions S t) u p ∧
    Installations D (rowQuestions (S t)) w q ∧ FindsFirst t p ∧
    v = u+w+(testVisits t p + rowVisits (S t) c s x q) ∧
    (∀ l, l ∈ (runDirectory (S t) q).1 ↔ ∃ y : KeptRow (rowTests (S t) c s x), y.val.val = l) ∧
    (runDirectory (S t) q).1.Pairwise (· < ·) ∧
    SendsChild c S t hi R i.succ s x q

omit [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] in
theorem transfer_rows (S : ℕ → SchemeData L) (t : ℕ) [SchemeWiring (S t)]
    (s : InputTape (i.val+1)) (v : ℕ) (j : Fin (k+2))
    (idx : j.val = t+1)
    (e : tapeModel c s 0 = prefixReduct (extensionData R i.succ))
    (cost : RealizedPrefix S t c s 0 v) :
    TransferRows c R i S t s k v j := by
  have l : t ≤ k := by omega
  obtain ⟨u,w,p,q,f,b,d,r,o,z,hv⟩ := cost
  exact ⟨l,u,w,p,q,Fin.ext idx,f,b,d,hv,r,o,sends_child c S t l R i.succ s (0 : Fin (i.val+1)) q e z⟩

theorem successor_input {v : Fin (m+1) → ℕ} (g : prefixRows c a R v) (j : Fin (k+2))
    (h : DecodedAt (UniversalSchedule a) k (prefixReduct (extensionData R i.succ)) j) :
    TransferRows c R i (UniversalSchedule a) (sentIndex c a R i) (sentPrefix c R i) k (v i.castSucc) j :=
  transfer_rows c R i (UniversalSchedule a) (sentIndex c a R i) (sentPrefix c R i)
    (v i.castSucc) j (sent_index c a R i j h) (sent_prefix c R i) (g i.castSucc)

end
end SparseFO
