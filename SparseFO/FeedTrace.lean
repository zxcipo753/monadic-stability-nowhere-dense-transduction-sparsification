module
public import SparseFO.FeedRecords

@[expose] public section
open Function Finset
namespace SparseFO


/-- Big-step rules. Only the selected alternative is evaluated. A table
has one premise for every cell, even if a subsequent read fails. -/
inductive FeedTrace : {A : Type} → Feed A → ℕ → A → Prop where
  | save {A} (v : A) : FeedTrace (.save v) 1 v
  | read {A B} {p : Feed A} {k : A → Feed B} {x y u v} :
      FeedTrace p u x → FeedTrace (k x) v y → FeedTrace (.read p k) (1+u+v) y
  | unzip (n : ℕ) : FeedTrace (.unzip n) ((n+2)^3) n.unpair
  | parity (n : ℕ) : FeedTrace (.parity n) (n+2) (n.bodd,n.div2)
  | order (I : Type) [Fintype I] [Encodable I] :
      FeedTrace (.order I) (orderTraffic I) Encodable.fintypeEquivFin
  | cells {I : Type} [Fintype I] {D : I → Type} {p : ∀ i, Feed (D i)} {v : ∀ i, D i} {t : I → ℕ} :
      (∀ i, FeedTrace (p i) (t i) (v i)) → FeedTrace (.cells p) (1+∑ i, (1+t i)) v
  | branch {A} {b : Bool} {k : Bool → Feed A} {t v} :
      FeedTrace (k b) t v → FeedTrace (.branch b k) (1+t) v

theorem feed_trace {A} (p : Feed A) : FeedTrace p p.ticks p.result := by
  induction p with
  | save => exact .save _
  | read p _ a b => exact .read a (b p.result)
  | unzip => exact .unzip _
  | parity => exact .parity _
  | order => exact .order _
  | cells p h => exact .cells (t := fun i => (p i).ticks) (v := fun i => (p i).result) h
  | branch b _ h => exact .branch (h b)

inductive RecordTrace : {A : Type 1} → RecordFeed A → ℕ → A → Prop where
  | store {A} (x : A) : RecordTrace (.store x) 1 x
  | low {I A} {p : Feed I} {k : I → RecordFeed A} {x y u v} :
      FeedTrace p u x → RecordTrace (k x) v y → RecordTrace (.low p k) (1+u+v) y
  | take {A B} {p : RecordFeed A} {k : A → RecordFeed B} {x y u v} :
      RecordTrace p u x → RecordTrace (k x) v y → RecordTrace (.take p k) (1+u+v) y
  | family {I : Type} [Fintype I] {D : I → Type 1} {p : ∀ i, RecordFeed (D i)}
      {v : ∀ i, D i} {t : I → ℕ} :
      (∀ i, RecordTrace (p i) (t i) (v i)) → RecordTrace (.family p) (1+∑ i, (1+t i)) v

theorem record_trace {A} (p : RecordFeed A) : RecordTrace p p.ticks p.value := by
  induction p with
  | store => exact .store _
  | low p _ b => exact .low (feed_trace p) (b p.result)
  | take p _ a b => exact .take a (b p.value)
  | family p h => exact .family (t := fun i => (p i).ticks) (v := fun i => (p i).value) h

end SparseFO
