module
public import SparseFO.RackShapeRules

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A U B X V T P : Type} [DecidableEq I] [Fintype I]
    [Fintype A] [Encodable A] [DecidableEq B] {F : Description L I A U B}
    {D : StructureOn L X} (c : SymbolIndex L) (d : DescriptionWiring F) (H : CountModel X)

abbrev StepTag (B I : Type) := Option (PortLabels B) × I

def stepPort (s : Option (PortLabels B)) (y : X) := s.map (fun i => PortVertex i y)

def stepRep (F : Description L I A U B) (D : StructureOn L X)
    (t : StepTag B I) (w : A → X) (v : Option (Vertex B (QNode F.book D))) :=
  ∃ y, PresentsNode F.book D t.2 w y ∧ stepPort t.1 y = v

omit [Encodable A] [DecidableEq B] [Fintype I] in
theorem step_onto [Nonempty X] (v : Option (Vertex B (QNode F.book D))) :
    ∃ t w, stepRep F D t w v := by
  let y := QReal F.book D (Classical.arbitrary X)
  have a : ∃ s z, stepPort s z = v := by
    cases v with
    | none => exact ⟨none,y,rfl⟩
    | some x => exact ⟨some (PortOf x),ForgetPort y x,congrArg some (port_vertex y x)⟩
  obtain ⟨s,z,e⟩ := a
  obtain ⟨w,h⟩ := code_onto F.book z
  exact ⟨(s,z.1),w,z,h,e⟩

omit [Encodable A] [DecidableEq B] [Fintype I] in
theorem step_single {i : StepTag B I} {a : A → X} {x y : Option (Vertex B (QNode F.book D))}
    (h : stepRep F D i a x) (g : stepRep F D i a y) : x = y := by
  obtain ⟨u,p,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := g
  rw [code_single F.book p q]

omit [Encodable A] [DecidableEq B] [Fintype I] in
theorem chart_nodes {t : V → StepTag B I} {w : V × A → X}
    {v : V → Option (Vertex B (QNode F.book D))} (e : InChart (stepRep F D) t w v) :
    ∃ y, Shows F.book D (Prod.snd ∘ t) w y ∧ ∀ i, stepPort (t i).1 (y i) = v i := by
  choose y h g using fun i => e i
  exact ⟨y,h,g⟩

omit [DecidableEq B] in
theorem tag_domain (i : StepTag B I) :
    Accurate H (rWire c (wireDom d.book i.2))
      (fun w => ∃ v, stepRep F (DecodedModel c H) i w v) :=
  (acc_wire H _ _).iff fun _ => ⟨fun u => ⟨_,_,⟨u,rfl⟩,rfl⟩,fun ⟨_,_,⟨u,_⟩,_⟩ => u⟩

def stepSame (t : TwoRoles → StepTag B I) : RawCheck (TwoRoles × A) :=
  match (t (.inl ())).1, (t (.inr ())).1 with
  | some s,some r => rWire c (wireAgree d.book s r (.inl ()) (.inr ()) (Prod.snd ∘ t))
  | none,none => rBool true
  | _,_ => rBool false

theorem step_same (t : TwoRoles → StepTag B I) :
    AccurateOn H (stepRep F (DecodedModel c H)) t (stepSame c d t)
      (fun v => v (.inl ()) = v (.inr ())) := by
  intro f u v h
  obtain ⟨y,p,e⟩ := chart_nodes h
  dsimp only
  rw [← e,← e (.inr ()),stepSame]
  cases (t (.inl ())).1 <;> cases (t (.inr ())).1
  · exact (r_bool H _ f u).trans (by simp [stepPort])
  · exact (r_bool H _ f u).trans (by simp [stepPort])
  · exact (r_bool H _ f u).trans (by simp [stepPort])
  next s r =>
    apply (acc_Q c H (wireAgree d.book s r (.inl ()) (.inr ())) _ f u y p).trans
    simp only [port_agree,stepPort,Option.map_some,Option.some.injEq]

end SparseFO
