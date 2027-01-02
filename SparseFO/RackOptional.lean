module
public import SparseFO.RackPlotPrice

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} {X I A Y P : Type} {n : ℕ}

def shapeId (c : SymbolIndex L) (i : Σ n, L n) (mask : List Bool) :=
  2 * encode (c i,mask)

def shaped (c : SymbolIndex L) (H : CountModel X) : StructureOn L (Option X) :=
  fun n r v => let w := List.ofFn v
    H.pred (shapeId c ⟨n,r⟩ (w.map Option.isSome)) (w.filterMap id)

def oldSymbols (c : SymbolIndex L) : SymbolIndex L where
  toFun i := shapeId c i (List.ofFn fun _ : Fin i.1 => true)
  inj' := by
    intro i j e
    simp only [shapeId,Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)] at e
    exact c.injective (Prod.mk.inj (encode_injective e)).1

theorem shape_old (c : SymbolIndex L) (H : CountModel X) :
    DecodedModel (oldSymbols c) H = prefixReduct (shaped c H) := by
  funext n r v
  simp only [DecodedModel,oldSymbols,Function.Embedding.coeFn_mk,prefixReduct,shaped,
    ← List.map_ofFn,List.filterMap_map,List.map_map]
  simp [Function.comp_def,List.map_ofFn]

theorem shape_list {u v : List (Option X)}
    (m : u.map Option.isSome = v.map Option.isSome)
    (e : u.filterMap id = v.filterMap id) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at m
    | cons y v =>
      cases x <;> cases y <;> simp_all
      · exact ih rfl rfl
      exact ih rfl rfl

def shapeTable (c : SymbolIndex L) (D : StructureOn L (Option X)) (x : X) : CountModel X where
  point := x
  func _ _ := x
  pred i l := ∃ (n : ℕ) (s : L n) (a : Fin n → Option X),
    shapeId c ⟨n,s⟩ ((List.ofFn a).map Option.isSome) = i ∧
    (List.ofFn a).filterMap id = l ∧ D n s a

theorem shape_table (c : SymbolIndex L) (D : StructureOn L (Option X)) (x : X) :
    shaped c (shapeTable c D x) = D := by
  funext n s v
  apply propext
  constructor
  · rintro ⟨k,r,u,e,l,t⟩
    unfold shapeId at e
    have a := Prod.mk.inj (encode_injective (Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) e))
    obtain ⟨rfl,b⟩ := Sigma.mk.inj (c.injective a.1)
    have := eq_of_heq b
    subst r
    have z := List.ofFn_injective (shape_list a.2 l)
    rwa [← z]
  exact fun t => ⟨_,_,_,rfl,rfl,t⟩

theorem shaped_over [Fintype A] [Encodable A] [Encodable P] [Encodable I]
    (c : SymbolIndex L) (H : CountModel X) (R : I → (A → X) → Y → Prop) (M : P → Set Y) :
    shaped c (colorOver H R M) = shaped c H :=
  funext fun _ => funext fun _ => funext fun _ => propext (even_over R M _ _)

def fillMode (b : Bool) (x : X) : Option X := if b then some x else none

def shapedCell (c : SymbolIndex L) (r : L n) (t : Fin n → Bool) : RawCheck (Fin n) :=
  fun f => .rel (shapeId c ⟨n,r⟩ (List.ofFn t))
    ((List.ofFn fun i => fillMode (t i) (f i)).filterMap id)

theorem shaped_cell (c : SymbolIndex L) (r : L n) (t : Fin n → Bool) (H : CountModel X) :
    Accurate H (shapedCell c r t) (fun a => shaped c H n r (fun i => fillMode (t i) (a i))) := by
  intro f u
  have eq (w : List (Option ℕ)) :
      ArgsAt H.point u (w.filterMap id) =
        (w.map (Option.map (Lookup H.point u))).filterMap id := by
    induction w with
    | nil => rfl
    | cons x w ih => cases x <;> simp_all [ArgsAt]
  have mask (a : Fin n → X) :
      (List.ofFn fun i => fillMode (t i) (a i)).map Option.isSome = List.ofFn t := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    cases g : t i <;> simp [fillMode,g]
  simp only [shapedCell,CodeSat,eq,shaped,mask,List.map_ofFn]
  apply iff_of_eq
  apply congrArg (H.pred _)
  apply congrArg (List.filterMap id)
  apply congrArg List.ofFn
  funext i
  cases g : t i <;> simp [fillMode,g]

end SparseFO
