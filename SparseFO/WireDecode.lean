module
public import SparseFO.WireHosts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {B X Y P : Type} {J : ℕ → Type} {O : X → X → Prop} {E : B → X → X → Prop}
  {c : ℕ} {H : Structures J}

def WireRead (b : B) : RealFO OrderedLang (Jack B) (Fin 2) :=
  let x := Sum.inr 0
  let y := Sum.inr 1
  let l := Sum.inl false
  let r := Sum.inl true
  .ex (I := Bool) (.conj (.mark (.inr (.inl b)) l) (.conj (.mark (.inr (.inr b)) r)
    (.conj (OrdAtom false x l) (.conj (OrdAtom false y r) (OrdAtom false l r)))))

def ReadNetwork (B : Type) : CopyScheme OrderedLang (LineLang (WireLang B)) (Jack B) 1 where
  domain _ := .mark (.inl ()) ()
  rel
    | _,.inl (.edge b),_ => WireRead b
    | _,.inr (i,j),_ => OrdAtom true i j

def PortMarks (B X : Type) [Finite X] (s : Jack B) : Finset (Plug B X) :=
  let _ := Fintype.ofFinite X
  univ.image fun x => (s,x)

theorem port_mark [Finite X] (s : Jack B) (p : Plug B X) : p ∈ PortMarks B X s ↔ p.1 = s := by
  let _ := Fintype.ofFinite X
  unfold PortMarks
  exact ⟨fun h => by obtain ⟨x,_,rfl⟩ := mem_image.mp h; rfl,
    fun h => mem_image.mpr ⟨p.2,mem_univ _,Prod.ext h.symm rfl⟩⟩

theorem read_network [Finite X] (E : B → X → X → Prop) (O : X → X → Prop) :
    ReadsCopy (ReadNetwork B) (OrderedData (Network E) (HubOrder O)) (PortMarks B X)
      (fun x => (0,Hub x)) (LineData (WireData E) O) := by
  refine ⟨fun _ _ h => congrArg (fun z : Fin 1 × Plug B X => z.2.2) h,?_,?_⟩
  · intro i z
    refine (port_mark (.inl ()) z).trans ⟨fun h => ⟨z.2,Prod.ext (Subsingleton.elim _ _)
      (Prod.ext h.symm rfl)⟩,?_⟩
    rintro ⟨y,e⟩
    exact congrArg (fun p : Fin 1 × Plug B X => p.2.1) e.symm
  rintro n (r|⟨i,j⟩) v
  · cases r
    rename_i b
    change (∃ f : Bool → Plug B X, f false ∈ PortMarks B X (.inr (.inl b)) ∧
      f true ∈ PortMarks B X (.inr (.inr b)) ∧ Network E (Hub (v 0)) (f false) ∧
      Network E (Hub (v 1)) (f true) ∧ Network E (f false) (f true)) ↔ E b (v 0) (v 1)
    constructor
    · rintro ⟨f,l,r,g⟩
      have a := (port_mark _ _).mp l
      have d := (port_mark _ _).mp r
      simp only [Network,Hub,a,d,Connect] at g
      rw [g.1,g.2.1]
      exact g.2.2.2
    intro h
    let w : Bool → Plug B X := fun t =>
      if t then (.inr (.inr b),v 1) else (.inr (.inl b),v 0)
    exact ⟨w,(port_mark _ _).mpr rfl,(port_mark _ _).mpr rfl,rfl,rfl,rfl,h⟩
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,rfl,h⟩⟩

end
end SparseFO
