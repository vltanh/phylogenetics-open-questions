module

public import Discordance.History
public import Discordance.Attribution

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {I J H Y : Type*} [Fintype Y] [Fintype H]

lemma valid_closed : IsClosed {K : History I H Y | valid K} := by
  apply IsClosed.and
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun B => isClosed_iInter fun h => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun B => isClosed_eq (by fun_prop) continuous_const

lemma valid_convex : Convex ℝ {K : History I H Y | valid K} := by
  intro K hk L hl s u hs hu hsum
  change valid K at hk
  change valid L at hl
  refine ⟨fun B h y => add_nonneg (mul_nonneg hs (hk.1 B h y)) (mul_nonneg hu (hl.1 B h y)),
    fun B => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hk.2, hl.2, mul_one, hsum]

lemma valid_compact [Fintype I] : IsCompact {K : History I H Y | valid K} := by
  have cube : IsCompact (Set.Icc (0 : History I H Y) 1) := isCompact_Icc
  apply cube.of_isClosed_subset valid_closed
  intro K hk
  change valid K at hk
  exact ⟨hk.1, fun B h y =>
    (single_le_sum (f := K B h) (fun j _ => hk.1 B h j) (mem_univ y)).trans
      ((single_le_sum (f := fun i => ∑ j, K B i j)
        (fun i _ => sum_nonneg (fun j _ => hk.1 B i j)) (mem_univ h)).trans (hk.2 B).le)⟩

variable {I' H' : Type*} [Fintype I'] [DecidableEq I'] [Fintype H']
    [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype Y] in
lemma matches_closed (a : I → J → ℝ) (K : History I H Y) (b : I' → J → ℝ) :
    IsClosed {L : History I' H' Y | matchesData a K b L} := by
  unfold matchesData
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun y => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq continuous_const ?_
  unfold observation expected report
  exact continuous_finsetSum _ (fun B _ =>
    continuous_const.mul (continuous_finsetSum _ (fun h _ => by fun_prop)))

omit [Fintype Y] in
lemma matches_convex (a : I → J → ℝ) (K : History I H Y) (b : I' → J → ℝ) :
    Convex ℝ {L : History I' H' Y | matchesData a K b L} := by
  intro L hl M hm s u _ _ hsum y n hn
  have hmix :
      observation (survival b) (report (s • L + u • M) y) n =
      s * observation (survival b) (report L y) n + u * observation (survival b) (report M y) n := by
    simp only [observation, expected, report, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => sum_congr rfl fun h _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmix, ← hl y n hn, ← hm y n hn, ← add_mul, hsum, one_mul]

omit [Fintype Y] in
lemma denominator_fixed (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (L : History I' H' Y) (hm : matchesData a K b L)
    (D : Finset Y) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    responseAt b (selected D L) t = ∑ y ∈ D, dataLaw a K t y := by
  rw [selected_data, (matches_law _ _ _ _).mp hm t ht]

/-- `thm:historyinterval` At a compatible rate vector, every intermediate posterior is attainable. -/
theorem history_interval (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (F : Set (History I' H' Y)) (hc : IsClosed F) (hv : Convex ℝ F)
    (h : (fits a K b F).Nonempty) (D : Finset Y) (g : History I' H' Y)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (hd : 0 < ∑ y ∈ D, dataLaw a K t y) :
    ∃ l u, l ≤ u ∧ (fun L => attribution b D g L t) '' (fits a K b F) = Set.Icc l u := by
  have hk : IsCompact (fits a K b F) :=
    (valid_compact.inter_right (matches_closed a K b)).inter_left hc
  have hcv : Convex ℝ (fits a K b F) := hv.inter (valid_convex.inter (matches_convex a K b))
  refine compact_range hk hcv h ?_
  have hn : Continuous (fun L => responseAt b (marked D g L) t) := by
    unfold responseAt expected marked
    fun_prop
  have hden : Continuous (fun L : History I' H' Y => responseAt b (selected D L) t) := by
    unfold responseAt expected selected report
    fun_prop
  exact hn.continuousOn.div hden.continuousOn (fun L hl =>
    ((denominator_fixed a K b L hl.2.2 D t ht).symm ▸ hd : 0 < responseAt b (selected D L) t).ne')

end Discordance.Proof
