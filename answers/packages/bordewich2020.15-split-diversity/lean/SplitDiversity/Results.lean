module
public import SplitDiversity.Defs
public section
noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m t : ℕ}

theorem anchored_hits (B : Sides n m) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) (i : Fin m) :
    Hit B Y i ↔ (Y ∩ away B a i).Nonempty := by
  sorry

theorem charge_next (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (valid : permitted A)
    (Y : Finset ℕ) (i : ℕ) («prefix» : ∀ y ∈ Y, y ≤ i) :
    covered A w (insert (i+1) Y) = covered A w Y + gain A w (Y.sup id) (i+1) (memory A i Y) := by
  sorry

theorem project_skip (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    («prefix» : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) Y = (memory A i Y).filter (fun s => Live (A s) (i+1)) := by
  classical
  sorry

theorem project_take (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    («prefix» : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) (insert (i+1) Y) =
      ((memory A i Y) ∪ univ.filter (fun s => i+1 ∈ A s)).filter (fun s => Live (A s) (i+1)) := by
  classical
  sorry

theorem opening_at_any_anchor (B : Sides n m) (valid : Proper B) (a : Fin n) (D : Finset (Fin m)) :
    CircleAfter B D ↔ ∃ p : Fin n ≃ Fin n, Starts p a ∧ ∀ i, i ∉ D → Runs B a p i := by
  sorry

theorem two_flip_recognition (B : Sides n m) (a : Fin n) :
    (∃ flips, Load (oriented B flips) 2) ↔
    ∃ flips : Finset (Fin m), flips.card ≤ 2 ∧ Load (oriented (away B a) flips) 2 := by
  sorry

theorem matching_threshold (items : Fin t → Finset (Fin m)) (w : Fin m → ℚ)
    (h : ∀ x, (items x).card ≤ 2) (positive : ∀ i, 0 ≤ w i) (r : ℕ) (v : ℚ) :
    (∃ Y : Finset (Fin t), Y.card ≤ r ∧ v ≤ ∑ u ∈ Earn items Y, w u) ↔
    ∃ M : Finset (Finset (Fin m)), Matching items M ∧ M.card ≤ r ∧
      v ≤ ∑ u ∈ M.biUnion id, w u := by
  sorry

theorem witness_branches (B : Sides n m) (w : Fin m → ℚ) (positive : ∀ i, 0 ≤ w i)
    (h : Load B 2) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) :
    ∃ F ⊆ Y, Branch B a F ∧ F.card ≤ 3 ∧
      ∀ Z : Finset (Fin n), F ⊆ Z → ordinaryScore B w a Y ≤ ordinaryScore B w a Z →
        score B w Y ≤ score B w Z := by
  sorry

theorem edge_side_characterization (edges : Finset (Finset (Fin n)))
    (large : 5 ≤ n) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak univ edges ↔ ¬Triangle edges ∧ ∀ x : Fin n, (edges.filter fun e => x ∈ e).card ≤ 2 := by
  sorry

theorem star_characterization (edges : Finset (Finset (Fin n))) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak (insert ∅ edges) (Stars edges) ↔ ¬Triangle edges := by
  sorry

theorem exact_cover_reduction (U : Finset ℕ) (T : Finset (Finset ℕ)) (q : ℕ)
    (hq : 2 ≤ q) (size : U.card = 3*q) (triples : ∀ C ∈ T, C ⊆ U ∧ C.card = 3) :
    (∃ Y ⊆ insert ∅ T, Y.card = q ∧ ∀ u ∈ U,
      (∃ C ∈ Y, u ∈ C) ∧ (∃ C ∈ Y, u ∉ C)) ↔
    ∃ Y ⊆ T, Y.card = q ∧ Y.biUnion id = U ∧ ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → Disjoint A B := by
  sorry

end SplitDiversity
