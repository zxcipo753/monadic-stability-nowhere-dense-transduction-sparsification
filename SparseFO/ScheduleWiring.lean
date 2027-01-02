module
public import SparseFO.WiredDescription

@[expose] public section
open Function Encodable
namespace SparseFO
variable {L : ℕ → Type} {t w u b : ℕ}

class SchemeWiring (G : SchemeData L) where
  [ti : Fintype G.tags]
  [te : Encodable G.tags]
  [si : Fintype G.slots]
  [se : Encodable G.slots]
  [mi : Fintype G.marks]
  [me : Encodable G.marks]
  [li : Fintype G.labels]
  [le : Encodable G.labels]
  [de : DecidableEq G.labels]
  data : DescriptionWiring G.desc

attribute [instance_reducible, instance] SchemeWiring.ti SchemeWiring.te SchemeWiring.si SchemeWiring.se
  SchemeWiring.mi SchemeWiring.me SchemeWiring.li SchemeWiring.le SchemeWiring.de

@[instance_reducible] def wireProduct [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (a : Fits L w) (n : ℕ) : SchemeWiring (ProductScheme a n) := by
  unfold ProductScheme
  let h : BookWiring (ProductBook L w) := ⟨fun i => .allOf fun _ => .eq,fun i => .allOf fun _ => .eq⟩
  refine { data := ⟨h,?_,fun _ _ => .atom,fun _ _ => .conj wireConst .eq⟩ }
  intro i
  change Wiring (EntryCheck (ProductLevel L w n i))
  cases i using Fin.cases with
  | zero => exact wireConst
  | succ j =>
    rw [ProductLevel,Fin.cases_succ]
    let g : TableWiring (AppendTable L j) :=
      fun _ => .conj (.allOf fun _ => wireConst) (.allOf fun _ => .eq)
    exact .conj (wireTyped h g _) (wirePair h (wireLift h g) _ _ _ _)

variable [Encodable (Σ n, L n)]

@[instance_reducible] def wireWritten (z : WrittenData L t u b) (G : SchemeData L)
    (e : DecodeWritten L w z = some G) : SchemeWiring G := by
  rcases z with ⟨i,d,r,l,s,g,h,m,p⟩
  let P := ReadBook L w i d r
  let v : BookWiring P := ⟨fun j => wireNumber (d j),fun j => wireNumber (r j)⟩
  unfold DecodeWritten GatherSteps at e
  dsimp only at e
  split at e
  next good =>
    cases e
    dsimp only [WrittenScheme]
    refine { data := ⟨v,fun j => wireEntry v l j (s j) (good j),
      fun j => wireTableNumber Unit (g j),fun j => wireTableNumber TwoRoles (h j)⟩ }
  contradiction

variable [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)]

@[instance_reducible] def wireParsed (x : ℕ) (G : SchemeData L) (e : ParseScheme L x = some G) :
    SchemeWiring G := by
  unfold ParseScheme at e
  split at e
  · contradiction
  split at e
  · contradiction
  next _ _ _ _ _ _ z _ => exact wireWritten z G e

@[instance_reducible] def wireSchedule (a : Fits L w) (x : ℕ) : SchemeWiring (UniversalSchedule a x) := by
  unfold UniversalSchedule
  split
  · exact wireProduct a _
  · next j _ =>
      cases e : ParseScheme L j with
      | none => exact wireProduct a 0
      | some G => exact wireParsed j G e
  exact wireProduct a 0

attribute [instance] wireSchedule

end SparseFO
