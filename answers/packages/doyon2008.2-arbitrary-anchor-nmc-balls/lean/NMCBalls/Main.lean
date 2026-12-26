module

public import NMCBalls.Counting

@[expose] public section

namespace NMCBalls

open GDLCount
open GDLCount.Tree

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem card_filter_sum {A : Type*} (u : Finset A) (p : A → Prop)
    [DecidablePred p] :
    (u.filter p).card = ∑ a ∈ u, if p a then (1 : ℕ) else 0 := by
  simpa using (Finset.natCast_card_filter (R := ℕ) p u)

theorem cellRank_le (s : SpeciesTree) (t : GDLCount.Tree) (c : s.State) :
    cellRank s t c ≤ Fintype.card s.State := by
  classical
  unfold cellRank
  simpa using Finset.card_filter_le (Finset.univ : Finset s.State)
    (fun d => covers s t d ∧ cellLevel d.val < cellLevel c.val)

theorem coordinateDistance_le (s : SpeciesTree) (t : GDLCount.Tree) (b c : s.State) :
    coordinateDistance s t b c ≤ Fintype.card s.State := by
  have hb := cellRank_le s t b
  have hc := cellRank_le s t c
  unfold coordinateDistance
  omega

theorem distance_bound (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) :
    nmcDistance s t b a ≤ t.size * Fintype.card s.State := by
  exact Tree.cost_bound (coordinateDistance s) (Fintype.card s.State)
    (coordinateDistance_le s) t b a

theorem histogramAt_coeff (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    (histogramAt s t b c).coeff k = (sphere s t b c k).card := by
  classical
  unfold histogramAt
  rw [Tree.dp_eq_specification s.allowed
    (fun c d : s.State => compatible c.val d.val)
    (fun {a b c} h1 h2 => compatible_trans h1 h2)]
  unfold Tree.specification sphere
  rw [Polynomial.finsetSum_coeff, card_filter_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : Global s.allowed (fun c d => compatible c.val d.val) t a ∧ root t a = c
  · simp only [h, true_and, ite_true]
    have hw := Tree.weight_X_eq (coordinateDistance s) (fun _ _ => 0) t b a
    have hw' : Tree.weight
        (fun t b c => (Polynomial.X : Polynomial ℕ) ^ coordinateDistance s t b c)
        (fun _ _ => 1) t b a = Polynomial.X ^ nmcDistance s t b a := by
      simpa only [pow_zero, nmcDistance] using hw
    rw [hw', Polynomial.coeff_X_pow]
    by_cases hk : nmcDistance s t b a = k
    · simp [h.1, h.2, hk]
    · simp [h.1, h.2, hk, Ne.symm hk]
  · have hh : ¬ (Global s.allowed (fun c d => compatible c.val d.val) t a ∧
        root t a = c ∧ nmcDistance s t b a = k) := by
      intro hh
      exact h ⟨hh.1, hh.2.1⟩
    simp [h, hh]

theorem histogram_coeff (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (k : ℕ) :
    (histogram s t b).coeff k = (sphere s t b (root t b) k).card :=
  histogramAt_coeff s t b (root t b) k

theorem histogram_budget (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (histogram s t b).coeff k) =
      (ball s t b K).card := by
  classical
  simp_rw [histogram_coeff]
  unfold sphere ball
  simp_rw [card_filter_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hg : Global s.allowed (fun c d => compatible c.val d.val) t a
  <;> by_cases hr : root t a = root t b
  <;> simp [hg, hr, Finset.sum_ite_eq', Nat.lt_succ_iff]

theorem histogram_coeff_eq_zero (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (k : ℕ)
    (hk : t.size * Fintype.card s.State < k) :
    (histogram s t b).coeff k = 0 := by
  classical
  rw [histogram_coeff]
  unfold sphere
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  have hb := distance_bound s t b a
  omega

end NMCBalls
