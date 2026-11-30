import BoundaryCompression.Main

namespace BoundaryCompressionChallenge

open BoundaryCompression
open scoped BigOperators

theorem span_inter_lift (f : ℕ → ℕ) (hf : StrictMono f) (s t : Span) :
    (s.inter t).lift f = (s.lift f).inter (t.lift f) := by
  exact BoundaryCompression.span_inter_lift f hf s t

theorem mergeGap_lift (f : ℕ → ℕ) (hf : StrictMono f) (g h : Gap) :
    mergeGap (g.lift f) (h.lift f) = (mergeGap g h).map (Gap.lift f) := by
  exact BoundaryCompression.mergeGap_lift f hf g h

theorem bottomUp_lift (f : ℕ → ℕ) (hf : StrictMono f) (T : GapTree) :
    bottomUp (T.lift f) = (bottomUp T).map (Gap.lift f) := by
  exact BoundaryCompression.bottomUp_lift f hf T

theorem rowRule_inflate_iff {A B G : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (inside : G → B → Prop) (kind : G → Kind)
    (parent row : B → Bool) :
    RowRule (fun g a => inside g (π a)) kind (inflate π parent) (inflate π row) ↔
      RowRule inside kind parent row := by
  exact BoundaryCompression.rowRule_inflate_iff π σ hsec inside kind parent row

theorem rowRule_fiberConstant {A B G : Type*} (π : A → B)
    (inside : G → B → Prop) (kind : G → Kind) (parent row : A → Bool)
    (hp : FiberConstant π parent)
    (h : RowRule (fun g a => inside g (π a)) kind parent row) :
    FiberConstant π row := by
  exact BoundaryCompression.rowRule_fiberConstant π inside kind parent row hp h

theorem generated_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind) (H : N → B → Bool) :
    Generated O (pullInside π inside) kind (inflateHistory π H) ↔
      Generated O inside kind H := by
  exact BoundaryCompression.generated_inflate_iff O π σ hsec inside kind H

theorem generated_fiberConstant {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∀ v, FiberConstant π (H v) := by
  exact BoundaryCompression.generated_fiberConstant O π inside kind H h

theorem generated_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∃! K, Generated O inside kind K ∧ inflateHistory π K = H := by
  exact BoundaryCompression.generated_unique_quotient O π σ hsec inside kind H h

theorem optimum_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (K : N → B → Bool) :
    rawOptimal (inflateHistory π K) ↔ blockOptimal K := by
  exact BoundaryCompression.optimum_inflate_iff O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec K

theorem optimum_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (H : N → A → Bool) (hH : rawOptimal H) :
    ∃! K, blockOptimal K ∧ inflateHistory π K = H := by
  exact BoundaryCompression.optimum_unique_quotient O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec H hH

theorem marginal_graph_transfer {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (v : N) (paths : (B → Bool) → Prop)
    (graphSpec : ∀ r, paths r ↔ ∃ K, blockOptimal K ∧ K v = r)
    (row : A → Bool) :
    (∃ H, rawOptimal H ∧ H v = row) ↔ ∃ r, paths r ∧ inflate π r = row := by
  exact BoundaryCompression.marginal_graph_transfer O π σ hsec inside kind rawOptimal blockOptimal rawSpec blockSpec v paths graphSpec row

theorem step_idempotent (s : Bool × ℕ) (e : Event) :
    step (step s e) e = step s e := by
  exact BoundaryCompression.step_idempotent s e

theorem scan_stutter (s : Bool × ℕ) (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    scan s (stutter xs) = scan s (xs.map Prod.fst) := by
  exact BoundaryCompression.scan_stutter s xs h

theorem events_stutter (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    events (stutter xs) = events (xs.map Prod.fst) := by
  exact BoundaryCompression.events_stutter xs h

theorem deletion_cost_stutter {E : Type*} [DecidableEq E] (edges : Finset E)
    (words : E → List (Event × ℕ))
    (h : ∀ e ∈ edges, PositiveWidths (words e)) :
    (∑ e ∈ edges, events (stutter (words e))) =
      ∑ e ∈ edges, events ((words e).map Prod.fst) := by
  exact BoundaryCompression.deletion_cost_stutter edges words h

theorem vertex_storage_bound (n b q : ℕ) (hq : q ≤ b + 1) :
    n * (q + 2) ≤ n * (b + 3) := by
  exact BoundaryCompression.vertex_storage_bound n b q hq

end BoundaryCompressionChallenge
