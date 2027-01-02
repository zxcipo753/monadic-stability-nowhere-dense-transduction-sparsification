module
public import SparseFO.WordInputs

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
  {m : ℕ} {v : List ℕ} (c : SymbolIndex L)

def askSymbol (r : ℕ) (l : List ℕ) (f : ℕ → Prog) (s : SymbolSet L) : Prog :=
  if h : c s = r ∧ l.length = s.1 then
    Prog.ask (symbolPos s) fun i : Fin s.1 => f (l.get ⟨i.val,by rw [h.2]; exact i.isLt⟩)
  else Prog.flag false

def askRelation (r : ℕ) (l : List ℕ) (f : ℕ → Prog) :=
  (Prog.onAll (letters L) (askSymbol c r l f)).any

variable (D : InputFamily L m) (x : Fin m)

def regMatch (f : ℕ → Prog) (v : List ℕ) (u : List (Fin m)) :=
  ∀ j, (f j).eval m (dataFiles D) v = tallyBits (Lookup x u j).val

theorem ask_symbol (r : ℕ) (l : List ℕ) (s : SymbolSet L) {f : ℕ → Prog}
    {u : List (Fin m)} (h : regMatch D x f v u) :
    ∃ b : Bool, (askSymbol c r l f s).eval m (dataFiles D) v = [b] ∧
      (b = true ↔ ∃ y, c s = r ∧ List.ofFn y = ArgsAt x u l ∧ relationTruth (D s) y) := by
  rw [askSymbol]
  split
  next t =>
    let a := fun i : Fin s.1 => l.get ⟨i.val,by rw [t.2]; exact i.isLt⟩
    let y := fun i => Lookup x u (a i)
    have eq : List.ofFn y = ArgsAt x u l := by
      apply List.ext_getElem
      · simp [ArgsAt,t.2]
      intro i u₁ u₂
      simp [ArgsAt,y,a]
    obtain ⟨b,z,g⟩ := ask_field (data_address D s) (fun i => f (a i)) y (fun i => h _)
    refine ⟨b,z,g.trans ⟨fun p => ⟨y,t.1,eq,p⟩,?_⟩⟩
    rintro ⟨w,_,e,p⟩
    exact (List.ofFn_injective (e.trans eq.symm) : w = y) ▸ p
  next t =>
    refine ⟨false,prog_flag _,iff_of_false (by decide) ?_⟩
    rintro ⟨y,a,e,_⟩
    exact t ⟨a,by simpa [ArgsAt] using congrArg List.length e.symm⟩

abbrev sourceTable := tapeTable (loadInput c x (sendInput D)) x

theorem ask_relation (r : ℕ) (l : List ℕ) {f : ℕ → Prog}
    {u : List (Fin m)} (h : regMatch D x f v u) :
    (askRelation c r l f).eval m (dataFiles D) v =
      [(sourceTable c D x).table r (ArgsAt x u l)] := by
  choose b val sound using fun s => ask_symbol c D x r l s h
  rw [askRelation,on_exists _ _ b val]
  apply congrArg (fun z => [z])
  apply Bool.eq_iff_iff.mpr
  rw [sourceTable,load_input]
  apply Iff.trans _ (tape_read _ _ _).1.symm
  simp only [List.any_eq_true,(letters_once L).2,true_and,sound,recordsTape,List.mem_map]
  constructor
  · rintro ⟨s,y,a,e,p⟩
    have t : recordsInput (collectInput D) s.1 s.2 y := by rw [collect_input]; exact p
    exact ⟨(⟨s,y⟩,true),t,Prod.ext a (Prod.ext e rfl)⟩
  rintro ⟨⟨⟨s,y⟩,b'⟩,p,z⟩
  obtain ⟨a,e,rfl⟩ := Prod.mk.inj z |>.imp_right Prod.mk.inj
  refine ⟨s,y,a,e,?_⟩
  have t : recordsInput (collectInput D) s.1 s.2 y := p
  rw [collect_input] at t
  exact t

end SparseFO
