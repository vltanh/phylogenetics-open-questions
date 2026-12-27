module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m t : ℕ}
abbrev Sides (n m : ℕ) := Fin m → Finset (Fin n)
def Proper (B : Sides n m) : Prop := ∀ i, (B i).Nonempty ∧ B i ≠ univ
def Hit (B : Sides n m) (Y : Finset (Fin n)) (i : Fin m) : Prop :=
  (Y ∩ B i).Nonempty ∧ (Y \ B i).Nonempty
noncomputable def score (B : Sides n m) (w : Fin m → ℚ) (Y : Finset (Fin n)) : ℚ :=
  by classical exact ∑ i ∈ univ.filter (Hit B Y), w i
def oriented (B : Sides n m) (flips : Finset (Fin m)) : Sides n m :=
  fun i => if i ∈ flips then univ \ B i else B i
def away (B : Sides n m) (a : Fin n) : Sides n m :=
  fun i => if a ∈ B i then univ \ B i else B i
def Load (B : Sides n m) (r : ℕ) : Prop :=
  ∀ x : Fin n, (univ.filter (fun i => x ∈ B i)).card ≤ r
def Interval (A : Finset ℕ) : Prop := ∀ x ∈ A, ∀ z ∈ A, ∀ y, x ≤ y → y ≤ z → y ∈ A
def Live (A : Finset ℕ) (i : ℕ) : Prop := ¬Interval A ∧ (∃ x ∈ A, x ≤ i) ∧ (∃ x ∈ A, i < x)
noncomputable def memory (A : Fin m → Finset ℕ) (i : ℕ) (Y : Finset ℕ) : Finset (Fin m) := by
  classical exact univ.filter fun s => Live (A s) i ∧ (Y ∩ A s).Nonempty
noncomputable def covered (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (Y : Finset ℕ) : ℚ := by
  classical exact ∑ s ∈ univ.filter (fun s => (Y ∩ A s).Nonempty), w s
noncomputable def gain (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (last j : ℕ)
    (H : Finset (Fin m)) : ℚ := by
  classical exact ∑ s ∈ univ.filter (fun s => j ∈ A s ∧
    (if Interval (A s) then ∀ l ∈ A s, last < l else s ∉ H)), w s
def permitted (A : Fin m → Finset ℕ) : Prop := ∀ s, 0 ∉ A s
/-- An order starting at the named anchor. Removing the anchor leaves the linear order. -/
def Starts (p : Fin n ≃ Fin n) (a : Fin n) : Prop := (p a).val = 0
def Runs (B : Sides n m) (a : Fin n) (p : Fin n ≃ Fin n) (i : Fin m) : Prop :=
  Interval (((away B a i).image p).image Fin.val)
def CircleAfter (B : Sides n m) (D : Finset (Fin m)) : Prop :=
  ∃ p : Fin n ≃ Fin n, ∀ i, i ∉ D → ∃ a : Fin n, Starts p a ∧ Runs B a p i
def Earn (items : Fin t → Finset (Fin m)) (Y : Finset (Fin t)) : Finset (Fin m) :=
  Y.biUnion items
def Matching (items : Fin t → Finset (Fin m)) (M : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ M, e.Nonempty ∧ e.card ≤ 2 ∧ ∃ x, e ⊆ items x) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
def ordinaryScore (B : Sides n m) (w : Fin m → ℚ) (a : Fin n) (Y : Finset (Fin n)) : ℚ :=
  ∑ i ∈ univ.filter (fun i => a ∉ B i ∧ (Y ∩ B i).Nonempty), w i
def Branch (B : Sides n m) (a : Fin n) (F : Finset (Fin n)) : Prop :=
  ∃ W : Fin m → Option (Fin n),
    (∀ i x, W i = some x → a ∈ B i ∧ x ∉ B i) ∧
    F = insert a (univ.filter (fun x => ∃ i, W i = some x))
def FourCut {α : Type*} [DecidableEq α] (Q A : Finset α) : Finset (Finset α) :=
  {Q ∩ A, Q \ A}
def Weak {α : Type*} [DecidableEq α] (X : Finset α) (rows : Finset (Finset α)) : Prop :=
  ∀ Q ⊆ X, Q.card = 4 →
    (((rows.filter fun A => (Q ∩ A).card = 2).image (FourCut Q)).card ≤ 2)
def Triangle (edges : Finset (Finset (Fin n))) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ({a,b} : Finset (Fin n)) ∈ edges ∧ ({b,c} : Finset (Fin n)) ∈ edges ∧
    ({a,c} : Finset (Fin n)) ∈ edges
def Stars (edges : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  univ.image fun v : Fin n => edges.filter fun e => v ∈ e
end SplitDiversity
-- END SHARED DEFINITIONS

namespace SplitDiversityChallenge
open Finset
variable {n m t : ℕ}
open scoped Classical
open SplitDiversity

/-- Anchored split diversity equals a coverage score. -/
theorem anchored_hits (B : Sides n m) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) (i : Fin m) :
    Hit B Y i ↔ (Y ∩ away B a i).Nonempty := by
  sorry

/-- Theorem 1, exact score increment for the next taxon. -/
theorem charge_next (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (valid : permitted A)
    (Y : Finset ℕ) (i : ℕ) («prefix» : ∀ y ∈ Y, y ≤ i) :
    covered A w (insert (i+1) Y) = covered A w Y + gain A w (Y.sup id) (i+1) (memory A i Y) := by
  sorry

/-- Theorem 1, skip transition. -/
theorem project_skip (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    («prefix» : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) Y = (memory A i Y).filter (fun s => Live (A s) (i+1)) := by
  sorry

/-- Theorem 1, take transition. -/
theorem project_take (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    («prefix» : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) (insert (i+1) Y) =
      ((memory A i Y) ∪ univ.filter (fun s => i+1 ∈ A s)).filter (fun s => Live (A s) (i+1)) := by
  sorry

/-- Theorem 1, circular deletion equals consecutive-ones row deletion. -/
theorem opening_at_any_anchor (B : Sides n m) (valid : Proper B) (a : Fin n) (D : Finset (Fin m)) :
    CircleAfter B D ↔ ∃ p : Fin n ≃ Fin n, Starts p a ∧ ∀ i, i ∉ D → Runs B a p i := by
  sorry

/-- Theorem 3, sparse orientation recognition. -/
theorem two_flip_recognition (B : Sides n m) (a : Fin n) :
    (∃ flips, Load (oriented B flips) 2) ↔
    ∃ flips : Finset (Fin m), flips.card ≤ 2 ∧ Load (oriented (away B a) flips) 2 := by
  sorry

/-- Lemma 2, matching and incidence-two coverage thresholds coincide. -/
theorem matching_threshold (items : Fin t → Finset (Fin m)) (w : Fin m → ℚ)
    (h : ∀ x, (items x).card ≤ 2) (positive : ∀ i, 0 ≤ w i) (r : ℕ) (v : ℚ) :
    (∃ Y : Finset (Fin t), Y.card ≤ r ∧ v ≤ ∑ u ∈ Earn items Y, w u) ↔
    ∃ M : Finset (Finset (Fin m)), Matching items M ∧ M.card ≤ r ∧
      v ≤ ∑ u ∈ M.biUnion id, w u := by
  sorry

/-- Theorem 3, forcing at most two exceptional witnesses. -/
theorem witness_branches (B : Sides n m) (w : Fin m → ℚ) (positive : ∀ i, 0 ≤ w i)
    (h : Load B 2) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) :
    ∃ F ⊆ Y, Branch B a F ∧ F.card ≤ 3 ∧
      ∀ Z : Finset (Fin n), F ⊆ Z → ordinaryScore B w a Y ≤ ordinaryScore B w a Z →
        score B w Y ≤ score B w Z := by
  sorry

/-- Boundary of the vertex-cover reduction for weakly compatible edge splits. -/
theorem edge_side_characterization (edges : Finset (Finset (Fin n)))
    (large : 5 ≤ n) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak univ edges ↔ ¬Triangle edges ∧ ∀ x : Fin n, (edges.filter fun e => x ∈ e).card ≤ 2 := by
  sorry

/-- Corollary 4, graph-star weak compatibility is triangle freeness. -/
theorem star_characterization (edges : Finset (Finset (Fin n))) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak (insert ∅ edges) (Stars edges) ↔ ¬Triangle edges := by
  sorry

/-- Hardness boundary, threshold equality in the exact-cover reduction. -/
theorem exact_cover_reduction (U : Finset ℕ) (T : Finset (Finset ℕ)) (q : ℕ)
    (hq : 2 ≤ q) (size : U.card = 3*q) (triples : ∀ C ∈ T, C ⊆ U ∧ C.card = 3) :
    (∃ Y ⊆ insert ∅ T, Y.card = q ∧ ∀ u ∈ U,
      (∃ C ∈ Y, u ∈ C) ∧ (∃ C ∈ Y, u ∉ C)) ↔
    ∃ Y ⊆ T, Y.card = q ∧ Y.biUnion id = U ∧ ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → Disjoint A B := by
  sorry

theorem exchange (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (A B : Finset (Fin n)) (ne : B.Nonempty)
    (lt : B.card < A.card) :
    ∃ P Q : Finset (Fin n), P.card+1 = A.card ∧ Q.card = B.card+1 ∧
      P ∪ Q = A ∪ B ∧ P ∩ Q = A ∩ B ∧ score D w A + score D w B ≤ score D w P + score D w Q := by sorry

theorem diminishing (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (f : ℕ → ℚ)
    (upper : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y ≤ f Y.card)
    (attain : ∀ k, 1 ≤ k → k ≤ n → ∃ Y, Y.card = k ∧ score D w Y = f k)
    (k l : ℕ) (hk : 1 ≤ k) (hl : l < n) (ord : k ≤ l) :
    f (l+1) - f l ≤ f (k+1) - f k := by sorry

theorem optimal_price (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (X : Finset (Fin n)) (ne : X.Nonempty)
    (best : ∀ Y, Y.card = X.card → score D w Y ≤ score D w X) :
    ∃ c : ℚ, ∀ Y : Finset (Fin n), Y.Nonempty →
      score D w Y - c*Y.card ≤ score D w X - c*X.card := by sorry

theorem price_interpolation (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (c : ℚ) (A B : Finset (Fin n)) (k : ℕ)
    (lo : B.Nonempty) (b : B.card ≤ k) (a : k ≤ A.card)
    (bestA : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w A - c*A.card)
    (bestB : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w B - c*B.card) :
    ∃ X : Finset (Fin n), X.card = k ∧
      ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y - c*Y.card ≤ score D w X - c*X.card := by sorry

end SplitDiversityChallenge
