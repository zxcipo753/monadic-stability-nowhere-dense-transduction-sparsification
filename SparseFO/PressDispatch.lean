module
public import SparseFO.PressBoards
public import SparseFO.PressFork

@[expose] public section
open Function Finset
namespace SparseFO


variable {n l Q C : ℕ} {I J : Type} [Fintype J] [DecidableEq J]

abbrev PressPorts (J : Type) [Fintype J] := Fin (Fintype.card J)

abbrev ChildWriter (n l Q : ℕ) (J : Type) [Fintype J] :=
  TrailStack n (l+1) → BitStore → ForkCalls J (dropSlots Q l) Q
    (PinJobs n (Frozen J (dropSlots Q l) Q) (PressPorts J) → Press n (Assembly n (PressPorts J)))

abbrev ChildFile (n l Q : ℕ) (J : Type) [Fintype J] :=
  TrailStack n (l+1) → BitStore → ForkCalls J (dropSlots Q l) Q
    (PinMap n (Frozen J (dropSlots Q l) Q) (PressPorts J) → Assembly n (PressPorts J))

abbrev ChildTime (n l Q : ℕ) (J : Type) :=
  TrailStack n (l+1) → BitStore → ForkCalls J (dropSlots Q l) Q ℕ

def dispatchBody (d g : BitStore) (F : TrailStack n l) (x : Fin n) (Q : ℕ)
    (e : BinderOrder J) (o : BinderOrder (Selection J (dropSlots Q l) Q))
    (src : J → Press n (Assembly n I)) (sub : ChildWriter n l Q J)
    (B : List (List (Fin n))) (a : SiteData n) (z : Fin B.length → BlockImage n) : Press n (Assembly n I) :=
    if t : 0 < B.length then
      pressFork e o g d x B.toArray t z src fun i j v =>
        let m := (memberList B.toArray i).headD x
        let G := Fin.lastCases (motive := fun _ => Footprint n) ⟨m,a⟩ F
        sub G (z i).child j v (freezeJob e g d x (z i))
    else deposit (.put (.wire (.fixed false)) [])

def pressDispatch (g d : BitStore) (F : TrailStack n l) (x : Fin n) (Q b : ℕ)
    (e : BinderOrder J) (o : BinderOrder (Selection J (dropSlots Q l) Q))
    (src : J → Press n (Assembly n I)) (sub : ChildWriter n l Q J) :=
  withBoards g d F (Radius Q) b (dispatchBody d g F x Q e o src sub)

open scoped Classical in
noncomputable def descendants (g d : BitStore) (F : TrailStack n l) (x : Fin n) (Q : ℕ)
    (q : ChildTime n l Q J) :=
  let r := Radius Q
  let a := (siteCode (3*r)).eval n g d
  let B := traceBlocks n g d r
  let w := fun i : Fin B.length => memberList B.toArray i
  ∑ i, ∑ z, ∑ t, q (stepStack g d F x r (w i)) (keepBits F a r (w i)) z t

def ChildWorks (C : ℕ) (sub : ChildWriter n l Q J) (file : ChildFile n l Q J)
    (q : ChildTime n l Q J) :=
  ∀ G d, ShortStack G (Radius Q) → PackedMask n d → ∀ z r a f, PinBudget C a f →
    Makes C (q G d z r) (sub G d z r a) (file G d z r f)

omit [Fintype J] [DecidableEq J] in
theorem blocks_positive {g d : BitStore} {E : Fin n → Fin n → Prop} (e : ShowsGraph g E)
    (h : PackedMask n d) (live : readLive n d = true) (r : ℕ) :
    0 < (traceBlocks n g d r).length := by
  obtain ⟨S,rfl⟩ := h
  rw [trace_blocks e,plainBlocks,List.length_map]
  exact live_blocks _ ((read_live _).mp live)

open scoped Classical in
theorem press_dispatch {g d : BitStore} {E : Fin n → Fin n → Prop}
    (F : TrailStack n l) (x : Fin n) (Q b : ℕ)
    (e : BinderOrder J) (o : BinderOrder (Selection J (dropSlots Q l) Q))
    (jobs : J → Press n (Assembly n I)) (sub : ChildWriter n l Q J)
    (src : J → Assembly n I) (file : ChildFile n l Q J)
    (p : J → ℕ) (q : ChildTime n l Q J)
    (old : ∀ j, Makes C (p j) (jobs j) (src j)) (child : ChildWorks C sub file q)
    (good : ShowsGraph g E) (h : PackedMask n d) (t : ShortStack F (Radius Q))
    (live : readLive n d = true) (big : 8*n+2*dropSlots Q l+8 ≤ C) :
    let r := Radius Q
    let B := traceBlocks n g d r
    let a := (siteCode (3*r)).eval n g d
    let job := pressDispatch g d F x Q b e o jobs sub
    let y := arrayDispatch x g d F Q b B.toArray B.length e o src file
    job.out = y ∧ job.cost + (C-2) ≤ 8*(forkVisits n g d l r + clusterBank g a r b B)
      + ((∑ j, p j) + descendants g d F x Q q + C*positions y) := by
  intro r B a job y
  let w := fun i : Fin B.length => memberList B.toArray i
  let G := fun i => stepStack g d F x r (w i)
  let D := fun i => keepBits F a r (w i)
  let z := fun i => blockImage g F a r b (w i)
  let A := fun i => (z i).data g x (dropSlots Q l)
  have pos := blocks_positive good h live r
  have ch (i : Fin B.length) (j u) :=
    child (G i) (D i) (push_short F t g d ((w i).headD x)) (packed_row _) j u _ _
      (freeze_job e g d x (z i) (by omega))
  obtain ⟨same,time⟩ := press_fork e o g d x B.toArray pos z jobs _ src _ p
    (fun i => q (G i) (D i)) old ch (short_order good h r) big
  have eq : y = forkFile e o g d x B.toArray pos z src (fun i j u =>
      file (G i) (D i) j u (freezePins (A i) (tapped e (readSet n d)))) := by
    dsimp only [y]
    rw [arrayDispatch,dite_eq_left pos]
    simp only [port_vector]
    rfl
  rw [eq]
  unfold job pressDispatch
  obtain ⟨out,cost⟩ := with_boards g d F r b (dispatchBody d g F x Q e o jobs sub) t
  unfold dispatchBody at out cost
  simp only [dite_eq_left pos] at out cost
  exact ⟨out.trans same,(Nat.add_le_add_right cost _).trans
    (by rw [add_assoc]; exact Nat.add_le_add_left time _)⟩

end SparseFO
