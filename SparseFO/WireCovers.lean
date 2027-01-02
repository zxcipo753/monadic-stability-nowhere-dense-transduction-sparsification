module
public import SparseFO.WireDecode

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {B X Y P : Type} {J : ℕ → Type} {O : X → X → Prop} {E : B → X → X → Prop}
  {c : ℕ} {H : Structures J}

variable {K : WireSource B} {T : CopyScheme (LineLang (WireLang B)) J P c}

def ViaHubs (T : CopyScheme (LineLang (WireLang B)) J P c) :
    OrderedScheme J (Jack B ⊕ (P × Fin 1)) c where
  domain i := .conj (.mark (.inl (.inl ())) ()) (CopyLift (ReadNetwork B) (T.domain i) (fun _ => 0))
  rel n j a := CopyLift (ReadNetwork B) (T.rel n j a) (fun _ => 0)

theorem hub_output [Finite X] {M : P → Finset X} {e : Y → Fin c × X} {D : StructureOn J Y}
    (h : ReadsCopy T (LineData (WireData E) O) M e D) :
    OrderedOutput (ViaHubs T) (Network E) (HubOrder O) D := by
  let p := fun x : X => ((0 : Fin 1),Hub (B := B) x)
  let f := fun y => ((e y).1,Hub (B := B) (e y).2)
  have back := read_network E O
  refine ⟨LiftPalette (PortMarks B X) p M,f,?_,?_,fun n j v =>
    (copy_lift_truth back (T.rel n j (Prod.fst ∘ e ∘ v)) M (Prod.snd ∘ e ∘ v)).trans
      (h.atom n j v)⟩
  · exact fun _ _ a => h.inj (congrArg (fun z : Fin c × Plug B X => (z.1,z.2.2)) a)
  intro i z
  have t (x) := (copy_lift_truth back (T.domain i) M (Point x)).trans (h.dom i x)
  constructor
  · rintro ⟨a,b⟩
    have u : Hub z.2 = z := Prod.ext ((port_mark _ _).mp a).symm rfl
    obtain ⟨y,r⟩ := (t z.2).mp (by
      change RealSat _ _ _ (Point (Hub z.2))
      rw [u]
      exact b)
    exact ⟨y,by simp [f,r,u]⟩
  rintro ⟨y,r⟩
  have a : Hub (e y).2 = z := congrArg Prod.snd r
  subst z
  exact ⟨(port_mark _ _).mpr rfl,(t _).mpr ⟨y,Prod.ext
    (congrArg (fun z : Fin c × Plug B X => z.1) r) rfl⟩⟩

theorem wires_to_sparse [Finite B] [Finite P] (pos : 0 < c)
    (h : ∀ X E O, K X E O → Finite X ∧ ForestOrder O)
    (dep : MonadicallyDependent (WireClass K)) (n : ℕ)
    (small : ∀ X E O, K X E O → ∀ b, ¬ RectangleOf (E b) n)
    (via : ContainsCopy T (WireClass K) H) : SparseOrderCover H := by
  have hosts := network_hosts h dep
  obtain ⟨m,ban⟩ := network_bound B n
  refine ⟨NetworkClass K,hosts,weak_ordered_sparse hosts m ?_,c,pos,_,inferInstance,ViaHubs T,?_⟩
  · rintro Y G R ⟨X,E,O,k,r⟩
    cases r
    exact ban X E (small _ _ _ k)
  intro Y D a
  obtain ⟨X,_,⟨E,O,k,rfl⟩,M,e,g⟩ := via _ _ a
  let _ := (h _ _ _ k).1
  exact ⟨_,_,_,⟨X,E,O,k,rfl⟩,hub_output g⟩

theorem wires_to_matching [Finite B] [Finite P] (pos : 0 < c)
    (h : ∀ X E O, K X E O → Finite X ∧ ForestOrder O)
    (dep : MonadicallyDependent (WireClass K)) (n : ℕ)
    (small : ∀ X E O, K X E O → ∀ b, ¬ RectangleOf (E b) n)
    (via : ContainsCopy T (WireClass K) H) : MatchingOrderCover H :=
  sparse_to_matching (wires_to_sparse pos h dep n small via)

end
end SparseFO

