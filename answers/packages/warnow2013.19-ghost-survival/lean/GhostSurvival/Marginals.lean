module
public import GhostSurvival.Model

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

theorem native_determinant_vanishes {X : Type} (M : PureRoot X) (p q : Pair X)
    (s t : ℝ) (hs : M.root ≤ s) (ht : M.root ≤ t) :
    crossProduct M.native p q s t = 0 := by
  rw [GhostSurvival.crossProduct,M.factors _ _ hs,M.factors _ _ hs,M.factors _ _ ht,M.factors _ _ ht]
  ring

section
variable {X : Type} (M : PureRoot X)

lemma ancestry_lt (t : ℝ) (ht : M.root < t) : M.ancestral t < 1 := by
  simpa [M.ancestral_at_root] using M.ancestral_decreases le_rfl ht.le ht

lemma route_range (g t : ℝ) (hg : M.root < g) : 0 < route M g t ∧ route M g t ≤ 1 := by
  unfold route
  split
  · simp
  rename_i h
  have lt := lt_of_not_ge h
  have gt := hg.trans lt
  have a := M.ancestral_positive _ gt.le
  have b := M.ancestral_positive _ hg.le
  exact ⟨div_pos a b,(div_le_one b).mpr (M.ancestral_decreases hg.le gt.le lt).le⟩

lemma axis_strict : StrictMonoOn (transformed M) (Set.Ici M.root) := by
  intro s hs t ht h
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt
    (M.ancestral_positive t ht) (M.ancestral_decreases hs ht h)) _

lemma axis_pos (t : ℝ) (h : M.root < t) : 0 < transformed M t := by
  simpa [transformed,M.ancestral_at_root] using axis_strict M le_rfl h.le h

lemma route_change (t g : ℝ) (ht : M.root ≤ t) :
    route M g t / M.ancestral t - 1 = transformed M (min t g) := by
  unfold route transformed
  split
  · rename_i h; rw [min_eq_left h]
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    have := M.ancestral_positive _ ht
    field_simp

lemma route_above (t g : ℝ) (ht : M.root < t) (hg : M.root < g) :
    M.ancestral t < route M g t := by
  have h := axis_pos M _ (lt_min ht hg)
  rw [← route_change M _ _ ht.le] at h
  exact (one_lt_div (M.ancestral_positive t ht.le)).mp (sub_pos.mp h)
end

section
variable {X : Type} (A : BasalMixture X)

lemma total_pos : 0 < A.total := A.positive

lemma total_lt : A.total < 1 := A.subunit

lemma sum_route_early (t : ℝ) (ht : t ≤ A.base.root) :
    ∑ g ∈ A.ages, A.mass g * route A.base g t = A.total := by
  apply sum_congr rfl
  intro g hg
  simp [route,ht.trans (A.older _ hg).le]

variable [DecidableEq X]

lemma mixed_range (p : Pair X) (t : ℝ) :
    0 < mixedSurvival A p t ∧ mixedSurvival A p t ≤ 1 := by
  have c := A.base.native_range p t
  rw [mixedSurvival]
  split
  · have pos : 0 < 1-A.total := sub_pos.mpr (total_lt A)
    have a : 0 ≤ ∑ g ∈ A.ages, A.mass g * route A.base g t :=
      sum_nonneg fun g hg => mul_nonneg (A.nonneg _ hg) (route_range _ _ _ (A.older _ hg)).1.le
    have b : (∑ g ∈ A.ages, A.mass g * route A.base g t) ≤ A.total :=
      sum_le_sum fun g hg => mul_le_of_le_one_right (A.nonneg _ hg)
        (route_range _ _ _ (A.older _ hg)).2
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos pos c.1) a,by
      linarith [mul_le_of_le_one_right pos.le c.2]⟩
  exact c
end

theorem mixed_onsets {X : Type} [DecidableEq X] (A : BasalMixture X)
    (p : Pair X) (t : ℝ) : mixedSurvival A p t < 1 ↔ A.base.onset p < t := by
  rw [mixedSurvival]
  split
  · constructor
    · intro h
      by_contra! bad
      have a : A.base.native p t = 1 := le_antisymm (A.base.native_range _ _).2
        (not_lt.mp (fun x => bad.not_gt ((A.base.native_onset p t).mp x)))
      rw [a,sum_route_early A _ (bad.trans (A.base.onset_le p))] at h
      linarith
    · intro h
      have b : (∑ g ∈ A.ages, A.mass g * route A.base g t) ≤ A.total :=
        sum_le_sum fun g hg => mul_le_of_le_one_right (A.nonneg _ hg)
          (route_range _ _ _ (A.older _ hg)).2
      linarith [mul_lt_of_lt_one_right (sub_pos.mpr (total_lt A))
        ((A.base.native_onset p t).mpr h)]
  exact A.base.native_onset _ _

theorem centered_profile {X : Type} [DecidableEq X] (A : BasalMixture X)
    (p : Pair X) (hp : A.recipient ∈ p.val) (t : ℝ) (ht : A.base.root ≤ t) :
    mixedSurvival A p t / A.base.ancestral t - mixedSurvival A p A.base.root =
      ∑ g ∈ A.ages, A.mass g * transformed A.base (min t g) := by
  have pos := A.base.ancestral_positive _ ht
  rw [mixedSurvival,mixedSurvival,ite_eq_left hp,ite_eq_left hp,
    A.base.factors p _ ht,sum_route_early A _ le_rfl,add_div,Finset.sum_div]
  rw [show (1-A.total)*(A.base.native p A.base.root * A.base.ancestral t) /
    A.base.ancestral t = (1-A.total)*A.base.native p A.base.root by field_simp]
  rw [add_sub_add_left_eq_sub]
  unfold BasalMixture.total
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← route_change A.base t g ht]
  ring

theorem mixed_normalized {X : Type} [DecidableEq X] (A : BasalMixture X) (p : Pair X)
    (t : ℝ) (ht : A.base.root < t) :
    A.base.ancestral t ≤ rootNormalized (mixedSurvival A) A.base.root p t ∧
    (A.recipient ∈ p.val ↔
        A.base.ancestral t < rootNormalized (mixedSurvival A) A.base.root p t) := by
  have pos := (mixed_range A p A.base.root).1
  by_cases ha : A.recipient ∈ p.val
  · have strict : A.base.ancestral t < rootNormalized (mixedSurvival A) A.base.root p t := by
      rw [rootNormalized,lt_div_iff₀ pos,mixedSurvival,mixedSurvival,ite_eq_left ha,ite_eq_left ha,
        A.base.factors p t ht.le,sum_route_early A _ le_rfl]
      have some : ∃ g ∈ A.ages, 0 < A.mass g := by
        by_contra! non
        exact (not_lt.mpr (sum_nonpos non)) A.positive
      have diff : A.total * A.base.ancestral t <
          ∑ g ∈ A.ages, A.mass g * route A.base g t := by
        unfold BasalMixture.total
        rw [sum_mul]
        obtain ⟨g,hg,pg⟩ := some
        exact sum_lt_sum (fun a h => mul_le_mul_of_nonneg_left
          (route_above _ _ _ ht (A.older _ h)).le (A.nonneg _ h))
          ⟨g,hg,mul_lt_mul_of_pos_left (route_above _ _ _ ht (A.older _ hg)) pg⟩
      linarith
    exact ⟨strict.le,iff_of_true ha strict⟩
  · have eq : rootNormalized (mixedSurvival A) A.base.root p t = A.base.ancestral t := by
      rw [rootNormalized,mixedSurvival,mixedSurvival,ite_eq_right ha,ite_eq_right ha,
        A.base.factors p _ ht.le]
      have := (A.base.native_range p A.base.root).1
      field_simp
    simp [eq,ha]

end GhostSurvivalProof
