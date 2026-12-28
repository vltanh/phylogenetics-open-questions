module

public import AggregateSplits.Core
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

variable {i k j : ℕ} {L R S : Finset (ℕ × ℕ)}

theorem diagonal_bounds (h : IntervalTriangulation i j S) {e : ℕ × ℕ} (he : e ∈ S) :
    i ≤ e.1 ∧ e.1 + 1 < e.2 ∧ e.2 ≤ j := by
  induction h with
  | side => simp at he
  | split hik hkj _ _ hL hR =>
    rcases mem_insert.mp he with rfl | h'
    · simp only
      omega
    rcases mem_union.mp h' with hl | hr
    · have := hL hl
      omega
    · have := hR hr
      omega

theorem decompose_triangle (hL : IntervalTriangulation i k L) (hR : IntervalTriangulation k j R)
    (hik : i < k) (hkj : k < j) : (i,j) ∉ L ∪ R ∧ Disjoint L R := by
  constructor
  · intro he
    rcases mem_union.mp he with h | h
    · exact hkj.not_ge (diagonal_bounds hL h).2.2
    · exact hik.not_ge (diagonal_bounds hR h).1
  refine disjoint_left.mpr fun e hl hr => ?_
  have := diagonal_bounds hL hl
  have := diagonal_bounds hR hr
  omega

theorem triangle_card (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    S.card = j - i - 1 := by
  induction h with
  | side => simp
  | split hik hkj hL hR el er =>
    obtain ⟨h0, hd⟩ := decompose_triangle hL hR hik hkj
    rw [card_insert_of_notMem h0, card_union_of_disjoint hd, el, er]
    omega

theorem noncrossing (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) := by
  induction h with
  | side => simp
  | @split i k j L R hik hkj hL hR il ir =>
    have hs := IntervalTriangulation.split hik hkj hL hR
    intro a ha b hb
    have aa := diagonal_bounds hs ha
    have bb := diagonal_bounds hs hb
    rcases mem_insert.mp ha with rfl | hl
    · simp only at *
      omega
    rcases mem_insert.mp hb with rfl | hr
    · simp only at *
      omega
    rcases mem_union.mp hl with hal | har <;> rcases mem_union.mp hr with hbl | hbr
    · exact il _ hal _ hbl
    · have := diagonal_bounds hL hal
      have := diagonal_bounds hR hbr
      omega
    · have := diagonal_bounds hR har
      have := diagonal_bounds hL hbl
      omega
    · exact ir _ har _ hbr

open BinaryTree

def drawing : BinaryTree Unit → ℕ → Finset (ℕ × ℕ)
  | .nil, _ => ∅
  | .node _ l r, i =>
    insert (i, i+l.numNodes+r.numNodes+2) (drawing l i ∪ drawing r (i+l.numNodes+1))

theorem shape (h : IntervalTriangulation i j S) :
    ∃ b : BinaryTree Unit, b.numNodes = j-i-1 ∧ drawing b i = S := by
  induction h with
  | side => exact ⟨.nil, by simp [numNodes], rfl⟩
  | @split i k j L R hik hkj _ _ hl hr =>
    obtain ⟨l, el, dl⟩ := hl
    obtain ⟨r, er, dr⟩ := hr
    refine ⟨.node () l r, by simp only [numNodes]; omega, ?_⟩
    simp only [drawing, dl]
    rw [show i + l.numNodes + 1 = k by omega]
    rw [dr]
    congr 2
    omega

theorem triangle_count (i j : ℕ) (F : Finset (Finset (ℕ × ℕ)))
    (h : ∀ S ∈ F, IntervalTriangulation i j S) : F.card ≤ 4^(j-i-1) := by
  let D := (treesOfNumNodesEq (j-i-1)).image fun b => drawing b i
  have hs : F ⊆ D := by
    intro S hS
    obtain ⟨b, hb, he⟩ := shape (h S hS)
    exact mem_image.mpr ⟨b, mem_treesOfNumNodesEq.mpr hb, he⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _)

theorem triangle_sum (hL : IntervalTriangulation i k L) (hR : IntervalTriangulation k j R)
    (hik : i < k) (hkj : k < j) (w : ℕ → ℕ → ℝ) :
    (∑ e ∈ insert (i,j) (L ∪ R), w e.1 e.2) =
      w i j + (∑ e ∈ L, w e.1 e.2) + ∑ e ∈ R, w e.1 e.2 := by
  obtain ⟨h0, hd⟩ := decompose_triangle hL hR hik hkj
  rw [sum_insert h0, sum_union hd, add_assoc]

theorem weighted_interval_dp (weights table : ℕ → ℕ → ℝ) (n i j : ℕ)
    (hB : BellmanMax weights table n) (hij : i < j) (hjn : j < n) :
    (∀ S, IntervalTriangulation i j S → ∑ e ∈ S, weights e.1 e.2 ≤ table i j) ∧
    (∃ S, IntervalTriangulation i j S ∧ ∑ e ∈ S, weights e.1 e.2 = table i j) := by
  constructor
  · intro S h
    induction h with
    | side i => simp [hB.1 _ hjn]
    | split hik hkj hL hR hl hr =>
      rw [triangle_sum hL hR hik hkj]
      exact le_trans (add_le_add (add_le_add le_rfl (hl hik (by omega))) (hr hkj hjn))
        ((hB.2 _ _ (by omega) hjn).1 _ hik hkj)
  · suffices h : ∀ d i j, j-i = d → i < j → j < n →
        ∃ S, IntervalTriangulation i j S ∧ ∑ e ∈ S, weights e.1 e.2 = table i j from h _ _ _ rfl hij hjn
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hi hj
      by_cases he : j = i + 1
      · subst j
        exact ⟨∅, .side i, by simp [hB.1 _ hj]⟩
      obtain ⟨k, hik, hkj, ht⟩ := (hB.2 i j (by omega) hj).2
      obtain ⟨L, hl, el⟩ := ih (k-i) (by omega) i k rfl hik (by omega)
      obtain ⟨R, hr, er⟩ := ih (j-k) (by omega) k j rfl hkj hj
      exact ⟨_, .split hik hkj hl hr, by rw [triangle_sum hl hr hik hkj, el, er, ht]⟩

end AggregateSplits
