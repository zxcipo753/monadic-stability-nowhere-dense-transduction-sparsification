module
public import SparseFO.MaskBranches

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n l k r b Q : ℕ} {P I J : Type} {S : Finset (Fin n)} {g : BitStore}
    {E : Fin n → Fin n → Prop}

/-- The branch count is taken from the length of the block list.
Reading a default is possible on a malformed file. -/
def branchPanel [Fintype J] (x₀ : Fin n) (g d : BitStore) (F : TrailStack n l) (Q b : ℕ)
    (B : Array (List (Fin n))) (m : ℕ) (src : J → Assembly n I)
    (sub : TrailStack n (l+1) → BitStore → Option (Fin (dropSlots Q l)) →
      ReplyBits J (dropSlots Q l) Q → PinMap n (Frozen J (dropSlots Q l) Q)
        (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) : Assembly n I :=
  if t : 0 < m then
    let r := Radius Q
    let w := fun i : Fin m => memberList B i
    let route := fun x => (routeIndex m d B x).getD ⟨0,t⟩
    let a := (siteCode (3*r)).eval n g d
    forkPanel x₀ (readSet n d) (portVector fun i => blockFile g d F x₀ Q b (w i)) route
      (fun x => holeNumber g d F Q (w (route x)) x) src
      (fun i => sub (stepStack g d F x₀ r (w i)) (keepBits F a r (w i)))
  else .put (.wire (.fixed false)) []

theorem branch_panel [Fintype J] (e : ShowsGraph g E) (x₀ : Fin n)
    {H : PrefixRun E (3*Radius Q) l S} {F : TrailStack n l} (h : TracksTrail g H F)
    (A : Layout E (Radius Q) S) (m : S.Nonempty) (b : ℕ) (src : J → Assembly n I)
    (sub : TrailStack n (l+1) → BitStore → Option (Fin (dropSlots Q l)) →
      ReplyBits J (dropSlots Q l) Q → PinMap n (Frozen J (dropSlots Q l) Q)
        (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    let p := rankPaths H A
    let u := fun i => sortedNames (p i)
    let w := fun i => (A.blocks.get i).map Subtype.val
    let route := blockOwner A m
    branchPanel x₀ g (maskWord S) F Q b (plainBlocks A).toArray (plainBlocks A).length src sub =
      forkPanel x₀ S (portVector fun i => siteBlock g b (u i)) route
        (fun x => firstGone (u (route x)) x) src
        (fun i => sub (stepStack g (maskWord S) F x₀ (Radius Q) (w i))
          (maskWord (NextSet (p i)))) := by
  have len : (plainBlocks A).length = A.blocks.length := List.length_map _
  rw [len]
  simp only [branchPanel,dite_eq_left (live_blocks A m),read_set,member_list A,route_index A m,
    Option.getD_some,block_file e h x₀ A,hole_number e h A,keep_bits e h A]

/-- No graph predicate, ranked layout, block owner, path history proof
or deletion map is an argument of this function. -/
def maskedScan (g : BitStore) (b : ℕ) (x₀ : Fin n) :
    {l : ℕ} → {P I : Type} → ScanRecipe Q l P → TrailStack n l → BitStore →
      PinMap n P I → Assembly n I
  | _,_,_,.read j,_,d,f => putSlots x₀ (readSet n d) (fun x => .wire (f j x))
  | _,_,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,F,d,f =>
    combinePanel x₀ (readSet n d) (fun j => maskedScan g b x₀ (src j) F d f) tab
  | _,_,_,.any src,F,d,f =>
    lookupPanel x₀ (readSet n d) (readSet n d) (maskedScan g b x₀ src F d f) (fun _ _ => true)
  | _,_,_,.around z src,F,d,f =>
    lookupPanel x₀ (readSet n d) (readSet n d) (maskedScan g b x₀ src F d f)
      (siteBall g (readSet n d) b z)
  | _,P,_,@ScanRecipe.split _ _ _ _ _ _ src sub,F,d,f =>
    if readLive n d then
      let B := traceBlocks n g d (Radius Q)
      branchPanel x₀ g d F Q b B.toArray B.length
        (fun j => maskedScan g b x₀ (src j) F d f)
        (fun t w z r a => maskedScan g b x₀ (sub z r) t w a)
    else lowerRows x₀ (vacant n Q P) (readSet n d) f

theorem masked_scan (e : ShowsGraph g E) (s : Simple E)
    (x₀ : Fin n) (r : ScanRecipe Q l P) (H : PrefixRun E (3*Radius Q) l S)
    (F : TrailStack n l) (h : TracksTrail g H F) (f : PinMap n P I) :
    maskedScan g b x₀ r F (maskWord S) f = arrayScan g s b x₀ r H f := by
  induction r generalizing I S with
  | read => rw [maskedScan,arrayScan,read_set]
  | combine src tab ih =>
    rw [maskedScan,arrayScan,read_set]
    exact congrArg (fun a => combinePanel x₀ _ a tab) (funext fun j => ih j H F h f)
  | any src ih => rw [maskedScan,arrayScan,read_set,ih H F h f]
  | around z src ih => rw [maskedScan,arrayScan,read_set,ih H F h f]
  | split src sub ih tail =>
    rw [maskedScan,arrayScan]
    simp only [read_live,read_set]
    by_cases t : S.Nonempty
    · rw [ite_eq_left t,dite_eq_left t]
      simp only [trace_blocks e,branch_panel e x₀ h _ t,fun i => ih i H F h f]
      congr 1
      funext i z r a
      exact tail z r _ _ (step_stack s h x₀ _ _) _
    rw [ite_eq_right t,dite_eq_right t]

end
end SparseFO
