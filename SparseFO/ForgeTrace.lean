module
public import SparseFO.Forge
public import SparseFO.FeedTrace

@[expose] public section
open Function Finset
namespace SparseFO


inductive ForgeTrace : Forge → ℕ → Prog → Prop where
  | lit (n : ℕ) : ForgeTrace (.lit n) (n+2) (.lit n)
  | arg (n : ℕ) : ForgeTrace (.arg n) (n+2) (.arg n)
  | size : ForgeTrace .size 1 .size
  | op {o p q x y u v} : ForgeTrace p u x → ForgeTrace q v y →
      ForgeTrace (.op o p q) (1+u+v) (.op o x y)
  | branch {t p q a x y h u v} : ForgeTrace t h a → ForgeTrace p u x → ForgeTrace q v y →
      ForgeTrace (.branch t p q) (1+h+u+v) (.branch a x y)
  | collect {p q x y u v} : ForgeTrace p u x → ForgeTrace q v y →
      ForgeTrace (.collect p q) (1+u+v) (.collect x y)
  | run {p} {k : Prog → Forge} {x y u v} : ForgeTrace p u x → ForgeTrace (k x) v y →
      ForgeTrace (.run p k) (1+u+v) y
  | read {I} {p : Feed I} {k : I → Forge} {x y u v} : FeedTrace p u x → ForgeTrace (k x) v y →
      ForgeTrace (.read p k) (1+u+v) y

theorem forge_trace (p : Forge) : ForgeTrace p p.moves p.tree := by
  induction p with
  | lit => exact .lit _
  | arg => exact .arg _
  | size => exact .size
  | op _ _ _ a b => exact .op a b
  | branch _ _ _ a b c => exact .branch a b c
  | collect _ _ a b => exact .collect a b
  | run p _ a b => exact .run a (b p.tree)
  | read p _ b => exact .read (feed_trace p) (b p.result)

theorem feed_deterministic {A} {p : Feed A} {t x} (h : FeedTrace p t x) :
    p.ticks = t ∧ p.result = x := by
  induction h with
  | save | unzip | parity | order => exact ⟨rfl,rfl⟩
  | read _ _ a b =>
    rw [Feed.ticks,Feed.result,a.1,a.2,b.1,b.2]
    exact ⟨rfl,rfl⟩
  | branch _ a =>
    rw [Feed.ticks,Feed.result,a.1,a.2]
    exact ⟨rfl,rfl⟩
  | cells _ ih =>
    rw [Feed.ticks,Feed.result]
    exact ⟨congrArg (1+·) (Finset.sum_congr rfl fun i _ => congrArg (1+·) (ih i).1),
      funext fun i => (ih i).2⟩

theorem forge_deterministic {p t x} (h : ForgeTrace p t x) : p.moves = t ∧ p.tree = x := by
  induction h with
  | lit | arg | size => exact ⟨rfl,rfl⟩
  | op _ _ a b | collect _ _ a b =>
    simp only [Forge.tree,Forge.moves,a,b,true_and]
  | branch _ _ _ a b c =>
    simp only [Forge.tree,Forge.moves,a,b,c,true_and]
  | run _ _ a b =>
    rw [Forge.tree,Forge.moves,a.1,a.2,b.1,b.2]
    exact ⟨rfl,rfl⟩
  | read h _ b =>
    obtain ⟨u,v⟩ := feed_deterministic h
    rw [Forge.tree,Forge.moves,u,v,b.1,b.2]
    exact ⟨rfl,rfl⟩

end SparseFO
