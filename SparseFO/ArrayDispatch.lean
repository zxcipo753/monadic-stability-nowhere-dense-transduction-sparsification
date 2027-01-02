module
public import SparseFO.MaskAssembly
public import SparseFO.NumberedForks

@[expose] public section
open Function Finset
namespace SparseFO
variable {n l k r b Q : ℕ} {P I J : Type} {S : Finset (Fin n)} {g : BitStore}
    {E : Fin n → Fin n → Prop}

def stageBlock (g : BitStore) (F : TrailStack n l) (x₀ : Fin n)
    (Q b : ℕ) (a : SiteData n) (v : List (Fin n)) : BlockData n (dropSlots Q l) :=
  let r := Radius Q
  let c := bitRow (clusterBit a r v)
  let t := keepBits F a r v
  let z := ((List.finRange n).filter (droppedBits F a r v)).toArray
  let names := fun i : Fin (dropSlots Q l) => z[i.val]?.or z[0]?
  ⟨readSet n c,readSet n t,fun i => (names i).getD x₀,
    fun x y => readStore g x.val y.val,((siteCode b).eval n g c).bit⟩

def dropIndex (a : BlockData n k) := pinPosition k (fun j => some (a.gone j))

theorem drop_index {C T : Finset (Fin n)} (g : BitStore) (d : CutNames C T k) (b : ℕ) :
    dropIndex (siteBlock g b d) = firstGone d :=
  funext (pin_position d _ (fun _ => rfl))

def arrayDispatch [Fintype J] [DecidableEq J] (x₀ : Fin n) (g d : BitStore)
    (F : TrailStack n l) (Q b : ℕ) (B : Array (List (Fin n))) (m : ℕ)
    (e : BinderOrder J) (u : BinderOrder (Selection J (dropSlots Q l) Q))
    (src : J → Assembly n I)
    (sub : TrailStack n (l+1) → BitStore → Option (Fin (dropSlots Q l)) →
      ReplyBits J (dropSlots Q l) Q → PinMap n (Frozen J (dropSlots Q l) Q)
        (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) : Assembly n I :=
  if t : 0 < m then
    let r := Radius Q
    let w := fun i : Fin m => memberList B i
    let route := fun x => (routeIndex m d B x).getD ⟨0,t⟩
    let a := (siteCode (3*r)).eval n g d
    let cells := portVector fun i => stageBlock g F x₀ Q b a (w i)
    let next := portVector fun i => keepBits F a r (w i)
    let pushed := fun i => Fin.lastCases (motive := fun _ => Footprint n) ⟨(w i).headD x₀,a⟩ F
    numberedFork e u x₀ (readSet n d) cells route (fun x => dropIndex (cells (route x)) x)
      src (fun i => sub (pushed i) (next i))
  else .put (.wire (.fixed false)) []

theorem stage_block (e : ShowsGraph g E) {H : PrefixRun E (3*Radius Q) l S} {F : TrailStack n l}
    (h : TracksTrail g H F) (x₀ : Fin n) (A : Layout E (Radius Q) S) (b : ℕ) (i : BlockId A) :
    stageBlock g F x₀ Q b ((siteCode (3*Radius Q)).eval n g (maskWord S))
      ((A.blocks.get i).map Subtype.val) = siteBlock g b (sortedNames (rankPaths H A i)) :=
  block_file e h x₀ A b i

theorem array_dispatch [Fintype J] [DecidableEq J] (e : ShowsGraph g E) (x₀ : Fin n)
    {H : PrefixRun E (3*Radius Q) l S} {F : TrailStack n l} (h : TracksTrail g H F)
    (A : Layout E (Radius Q) S) (m : S.Nonempty) (b : ℕ)
    (d : BinderOrder J) (u : BinderOrder (Selection J (dropSlots Q l) Q)) (src : J → Assembly n I)
    (sub : TrailStack n (l+1) → BitStore → Option (Fin (dropSlots Q l)) →
      ReplyBits J (dropSlots Q l) Q → PinMap n (Frozen J (dropSlots Q l) Q)
        (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    let p := rankPaths H A
    let name := fun i => sortedNames (p i)
    let w := fun i => (A.blocks.get i).map Subtype.val
    let route := blockOwner A m
    arrayDispatch x₀ g (maskWord S) F Q b (plainBlocks A).toArray (plainBlocks A).length d u src sub =
      numberedFork d u x₀ S (fun i => siteBlock g b (name i)) route
        (fun x => firstGone (name (route x)) x) src
        (fun i => sub (stepStack g (maskWord S) F x₀ (Radius Q) (w i))
          (maskWord (NextSet (p i)))) := by
  have len : (plainBlocks A).length = A.blocks.length := List.length_map _
  rw [len]
  simp only [arrayDispatch,dite_eq_left (live_blocks A m),read_set,member_list A,route_index A m,
    Option.getD_some,stage_block e h x₀ A,drop_index,keep_bits e h A,port_vector,stepStack]

end SparseFO
