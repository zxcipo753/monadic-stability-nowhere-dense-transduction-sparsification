module
public import SparseFO.WordGirth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X : Type} {E G : X → X → Prop} {S : X → Prop} {r n : ℕ} {x y : X}

theorem path_subrel (h : Within E S x n y) (g : ∀ a b, S a → S b → E a b → G a b) :
    Within G S x n y := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih =>
    rcases h with h|⟨t,w,h,e⟩
    · exact Or.inl (ih h)
    exact Or.inr ⟨t,w,ih h,g _ _ (within_end h) t e⟩

def WithoutArc (E : X → X → Prop) (a b x y : X) := E x y ∧ (x = a → y ≠ b)

theorem edge_detour (tree : NoReturn E n) (e : E x y) (ne : y ≠ x)
    (h : Within (WithoutArc E x y) (fun _ => True) x (n+1) y) : False := by
  obtain ⟨w,a,t⟩ := last_departure h ne
  exact a.2 rfl (tree x w y a.1 e (path_subrel t (fun _ _ _ _ p => p.1)))

theorem no_triangle_minor (sym : Simple E) (girth : NoReturn E (6*r+3)) :
    ¬ CliqueMinor E r 3 := by
  rintro ⟨S,c,_,sep,walk,adj⟩
  obtain ⟨x,y,hx,hy,xy⟩ := adj 0 1 (by decide)
  obtain ⟨u,z,hu,hz,uz⟩ := adj 0 2 (by decide)
  obtain ⟨w,v,hw,hv,wv⟩ := adj 2 1 (by decide)
  let G := WithoutArc E x y
  let P := fun _ : X => True
  have block (i) (a b) (ha : S i a) (hb : S i b) : Within G P a (r+r) b := by
    have t : Within E (S i) a (r+r) b :=
      path_plus (path_back sym (walk i a ha)) (walk i b hb) le_rfl
    apply within_mono (P := S i) _ (fun _ _ => trivial)
    apply path_subrel t
    rintro _ _ p q edge
    refine ⟨edge,?_⟩
    rintro rfl rfl
    exact (show (0 : Fin 3) ≠ 1 by decide) ((sep _ _ _ hx p).trans (sep _ _ _ q hy))
  have l : Within G P x (r+r+1) z :=
    Or.inr ⟨trivial,u,block _ _ _ hx hu,uz,fun _ eq =>
      (show (2 : Fin 3) ≠ 1 by decide) (sep _ _ _ (eq ▸ hz) hy)⟩
  have m : Within G P x (r+r+1+(r+r)+1) v :=
    Or.inr ⟨trivial,w,path_plus l (block _ _ _ hz hw) le_rfl,wv,fun eq =>
      ((show (2 : Fin 3) ≠ 0 by decide) (sep _ _ _ (eq ▸ hw) hx)).elim⟩
  exact edge_detour girth xy (fun t => sym.1 x (t ▸ xy))
    (path_plus m (block _ _ _ hv hy) (by omega))

theorem minor_smaller (le : n ≤ r) {t : ℕ} (h : CliqueMinor E t r) : CliqueMinor E t n := by
  obtain ⟨S,c,p,g,w,e⟩ := h
  let f := Fin.castLEOrderEmb le
  exact ⟨S ∘ f,c ∘ f,fun i => p _,fun i j _ a b => f.injective (g _ _ _ a b),
    fun i => w (f i),fun i j h => e _ _ (f.injective.ne h)⟩

end SparseFO
