module
public import LocalAlignmentRegions.Cells
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {k : ℕ}

def representative (S : Finset (Item k)) := plan (exampleMatrix S) (pairs k)

theorem constantPlan {S : Finset (Item k)} {s : Scores k} (h : ScoreCell S s) :
    plan s (pairs k) = representative S := by
  have e (ts : List (Item k)) (sublist : ∀ a ∈ ts, a ∈ pairs k) :
      plan s ts = plan (exampleMatrix S) ts := by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      have ha := sublist a (by simp)
      have eq := ((conditions h).2 a ha).2
      have we := ((conditions (exampleCell S)).2 a ha).2
      specialize ih (fun b hb => sublist b (by simp [hb]))
      simp only [plan,pick,eq,we,ih]
  exact e _ fun _ hi => hi

theorem repSummary {S : Finset (Item k)} {s : Scores k} (h : ScoreCell S s)
    (p : Alignment k) (win : Optimal s p) : summary p = summary (representative S) := by
  have same := unique h p win
  rw [constantPlan h] at same
  exact Prod.ext (funext fun i => funext fun j => (same.2 i j).symm) same.1.symm

theorem separate {A B : Finset (Item k)}
    (ha : A ⊆ (pairs k).toFinset) (hb : B ⊆ (pairs k).toFinset)
    (e : summary (representative A) = summary (representative B)) : A = B := by
  ext ⟨i,j⟩
  by_cases le : i ≤ j
  · have x := chosen (exampleCell A) i j le
    have y := chosen (exampleCell B) i j le
    have eq := congrArg (fun s : Summary k => s.1 (some i) (some j)) e
    change pairCount (plan (exampleMatrix A) (pairs k)) _ _ =
      pairCount (plan (exampleMatrix B) (pairs k)) _ _ at eq
    rw [x,y] at eq
    split_ifs at eq <;> simp_all
  · have m : (i,j) ∉ (pairs k).toFinset := by simp [listed,le]
    exact iff_of_false (fun p => m (ha p)) (fun p => m (hb p))

theorem many_cells (k : ℕ) (_hk : 1 ≤ k) :
    ∃ f : Fin (2 ^ (k * (k + 1) / 2)) → Summary k,
      Function.Injective f ∧ ∀ h,
        ∃ S : Finset (Fin k × Fin k), (∀ p ∈ S, p.1 ≤ p.2) ∧
          (∃ s, ScoreCell S s) ∧
          (∀ s, ScoreCell S s →
            (∃ path, Optimal s path) ∧
            (∀ path, Optimal s path → summary path = f h)) := by
  let T := (pairs k).toFinset.powerset
  have size : Fintype.card T = 2 ^ (k * (k + 1) / 2) := by
    rw [Fintype.card_coe, card_powerset, List.toFinset_card_of_nodup (distinct k), numPairs]
  let e := (Fintype.equivFinOfCardEq size).symm
  have subT (i) : (e i).val ⊆ (pairs k).toFinset := mem_powerset.mp (e i).property
  refine ⟨fun i => summary (representative (e i).val), ?_, ?_⟩
  · intro i j eq
    exact e.injective (Subtype.ext (separate (subT i) (subT j) eq))
  · intro i
    refine ⟨(e i).val,fun p hp => ?_, ⟨_,exampleCell _⟩, fun s h =>
      ⟨⟨_,optimalPlan s (conditions h).1⟩,repSummary h⟩⟩
    exact (listed _).mp (List.mem_toFinset.mp (subT i hp))

end LocalAlignmentRegions
