module
public import SparseFO.PrivateHosts

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {I : Type} (S : ChainSum)

def BlockCenters : Finset (BlockPoint S) := (Set.toFinite {y : BlockPoint S | y.2 = 0}).toFinset
def IsCenter (y : BlockPoint S) := y.2 = 0
def CenterMark (i : I) : RealFO OrderedLang Unit I := .mark () i
def CenterPalette : Unit → Finset (BlockPoint S) := fun _ => BlockCenters S
def SumRead (p : RealFO OrderedLang Unit I) (v : I → BlockPoint S) :=
  RealSat (SumData S) p (CenterPalette S) v

theorem center_mark (i : I) (v : I → BlockPoint S) :
    SumRead S (CenterMark i) v ↔ IsCenter S (v i) := Set.Finite.mem_toFinset _

/-- In both the separated and the concatenated orders, a point belongs
to the block of the last center at or below it. -/
def OwnTest (i j : I) : RealFO OrderedLang Unit I :=
  .conj (CenterMark i) (.conj (.neg (CenterMark j)) (.conj (OrdAtom true i j) (.neg (.ex (I := Unit)
    (.conj (CenterMark (.inl ())) (.conj (OrdAtom true (.inr i) (.inl ()))
      (OrdAtom true (.inl ()) (.inr j))))))))

def Owns (x y : BlockPoint S) := IsCenter S x ∧ ¬ IsCenter S y ∧ x.1 = y.1

theorem read_owner (h : ForestOrder S.order) (i j : I) (v : I → BlockPoint S) :
    SumRead S (OwnTest i j) v ↔ Owns S (v i) (v j) := by
  let x := v i
  let y := v j
  have step : SumRead S (OwnTest i j) v ↔
      IsCenter S x ∧ ¬ IsCenter S y ∧ BlockLine S x y ∧ ¬ ∃ z, IsCenter S z ∧ BlockLine S x z ∧ BlockLine S z y := by
    refine and_congr (center_mark S i v) (and_congr (not_congr (center_mark S j v)) (and_congr Iff.rfl (not_congr ?_)))
    exact ⟨fun ⟨z,a,t⟩ => ⟨z (),(center_mark (I := Unit ⊕ I) S (.inl ()) (Sum.elim z v)).mp a,t⟩,
      fun ⟨z,a,t⟩ => ⟨Point z,(center_mark (I := Unit ⊕ I) S (.inl ()) (Sum.elim (Point z) v)).mpr a,t⟩⟩
  rw [step]
  constructor
  · rintro ⟨a,diff,t,w⟩
    have ne : y.2.val ≠ 0 := fun g => diff (Fin.ext g)
    have eq : x.1 = y.1 := by
      rcases t with u|u
      · exact (w ⟨⟨y.1,0⟩,rfl,.inl u,.inr ⟨rfl,Nat.pos_of_ne_zero ne⟩⟩).elim
      exact u.1
    exact ⟨a,diff,eq⟩
  rintro ⟨a,b,e⟩
  change IsCenter S x at a
  change ¬ IsCenter S y at b
  change x.1 = y.1 at e
  have ax : x.2.val = 0 := congrArg Fin.val a
  have by' : y.2.val ≠ 0 := fun g => b (Fin.ext g)
  refine ⟨a,b,.inr ⟨e,by omega⟩,?_⟩
  rintro ⟨z,a',t,u⟩
  have az : z.2.val = 0 := congrArg Fin.val a'
  have g := t.resolve_right (fun s => by omega)
  exact h.irrefl _ (e ▸ (u.elim (h.trans g) fun l => l.1 ▸ g))



def FiberLT (x y : BlockPoint S) :=
  ¬ IsCenter S x ∧ ¬ IsCenter S y ∧ x.1 = y.1 ∧ x.2.val < y.2.val

def FiberTest (i j : I) : RealFO OrderedLang Unit I :=
  .conj (OrdAtom true i j) (.ex (I := Unit)
    (.conj (OwnTest (.inl ()) (.inr i)) (OwnTest (.inl ()) (.inr j))))

theorem read_fiber (h : ForestOrder S.order) (i j : I) (v : I → BlockPoint S) :
    SumRead S (FiberTest i j) v ↔ FiberLT S (v i) (v j) := by
  have step : SumRead S (FiberTest i j) v ↔
      BlockLine S (v i) (v j) ∧ ∃ z, Owns S z (v i) ∧ Owns S z (v j) := by
    have t (z : Unit → BlockPoint S) (k : I) :
        SumRead S (OwnTest (.inl ()) (.inr k)) (Sum.elim z v) ↔ Owns S (z ()) (v k) :=
      read_owner S h _ _ _
    refine and_congr Iff.rfl ?_
    exact ⟨fun ⟨z,a,b⟩ => ⟨_,(t z i).mp a,(t z j).mp b⟩,
      fun ⟨z,a,b⟩ => ⟨Point z,(t _ i).mpr a,(t _ j).mpr b⟩⟩
  rw [step]
  constructor
  · rintro ⟨o,z,⟨_,u,e⟩,_,t,w⟩
    have eq := e.symm.trans w
    exact ⟨u,t,eq,(o.resolve_left fun g => h.irrefl _ (eq ▸ g)).2⟩
  rintro ⟨a,b,e,t⟩
  exact ⟨.inr ⟨e,t⟩,⟨(v i).1,0⟩,⟨rfl,a,rfl⟩,rfl,b,e⟩

inductive PrivateLang : ℕ → Type where
  | center : PrivateLang 1
  | edge : PrivateLang 2
  | owner : PrivateLang 2
  | lt : PrivateLang 2

def PrivateData : StructureOn PrivateLang (BlockPoint S)
  | _,.center,v => IsCenter S (v 0)
  | _,.edge,v => BlockGraph S (v 0) (v 1)
  | _,.owner,v => Owns S (v 0) (v 1)
  | _,.lt,v => FiberLT S (v 0) (v 1)

def PrivateDecoder : OrderedScheme PrivateLang Unit 1 where
  domain _ := .eq () ()
  rel
    | _,.center,_ => CenterMark 0
    | _,.edge,_ => OrdAtom false 0 1
    | _,.owner,_ => OwnTest 0 1
    | _,.lt,_ => FiberTest 0 1

theorem private_output (h : ForestOrder S.order) :
    OrderedOutput PrivateDecoder (BlockGraph S) (BlockLine S) (PrivateData S) := by
  refine ⟨CenterPalette S,fun y => (0,y),fun _ _ e => congrArg Prod.snd e,
    fun i y => ⟨fun _ => ⟨y,Prod.ext (Subsingleton.elim _ _) rfl⟩,fun _ => rfl⟩,?_⟩
  intro n j v
  cases j with
  | center => exact center_mark S 0 v
  | edge => exact Iff.rfl
  | owner => exact read_owner S h 0 1 v
  | lt => exact read_fiber S h 0 1 v

end
end SparseFO
