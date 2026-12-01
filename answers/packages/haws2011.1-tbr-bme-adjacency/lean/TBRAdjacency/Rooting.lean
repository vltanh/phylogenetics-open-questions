import TBRAdjacency.Defs

namespace TBRAdjacency

variable {A : Type*} [DecidableEq A]

/-- Lemma 5.1(a): literal rooted-tree profiles are nonnegative. -/
theorem rootProfile_nonneg (t : RTree A) (a : A) : 0 ≤ rootProfile t a := by
  induction t with
  | leaf b => simp only [rootProfile]; split <;> norm_num
  | fork l r hl hr => simp only [rootProfile]; positivity

theorem rootProfile_pos_iff (t : RTree A) (a : A) :
    0 < rootProfile t a ↔ a ∈ leafset t := by
  induction t with
  | leaf b => by_cases hab : a = b <;> simp [rootProfile, leafset, hab]
  | fork l r hl hr =>
    have hln := rootProfile_nonneg l a
    have hrn := rootProfile_nonneg r a
    simp only [rootProfile, leafset, Finset.mem_union, ← hl, ← hr]
    constructor
    · intro h
      by_cases hL : 0 < rootProfile l a
      · exact Or.inl hL
      · right
        have hL' : rootProfile l a ≤ 0 := le_of_not_gt hL
        linarith
    · rintro (h | h) <;> linarith

theorem rootProfile_zero_of_not_mem (t : RTree A) (a : A) (h : a ∉ leafset t) :
    rootProfile t a = 0 := by
  have hn := rootProfile_nonneg t a
  have hp : ¬0 < rootProfile t a := fun hp => h ((rootProfile_pos_iff t a).mp hp)
  exact le_antisymm (le_of_not_gt hp) hn

theorem exists_positive_profile (t : RTree A) : ∃ a, 0 < rootProfile t a := by
  induction t with
  | leaf b => exact ⟨b, by simp [rootProfile]⟩
  | fork l r hl hr =>
    obtain ⟨a,ha⟩ := hl
    refine ⟨a, ?_⟩
    have hn := rootProfile_nonneg r a
    simp only [rootProfile]
    linarith

/-- Lemma 5.1(b): Kraft normalization, allowing arbitrary rooted shape. -/
theorem rootProfile_sum [Fintype A] (t : RTree A) : ∑ a, rootProfile t a = 1 := by
  induction t with
  | leaf b => simp [rootProfile]
  | fork l r hl hr =>
    simp only [rootProfile, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hl, hr]
    norm_num

theorem encode_normalized [Fintype A] (t : RTree A) : Normalized (encode t) := by
  exact rootProfile_sum t

theorem rightComb_zero (ss : List (RTree A)) (r : RTree A) (a : A)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (rightComb ss r) a = 0 := by
  induction ss with
  | nil => exact hr
  | cons s ss ih =>
    simp only [rightComb, rootProfile]
    rw [hs s (by simp), ih (fun t ht => hs t (by simp [ht]))]
    norm_num

theorem leftComb_profile (ss : List (RTree A)) (l : RTree A) (a : A)
    (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (leftComb l ss) a = rootProfile l a * (1/2:ℝ)^ss.length := by
  induction ss generalizing l with
  | nil => simp [leftComb]
  | cons s ss ih =>
    rw [leftComb, ih (.fork l s) (fun t ht => hs t (by simp [ht]))]
    simp only [rootProfile, hs s (by simp), add_zero, List.length_cons, pow_succ]
    ring

/-- Lemma 5.2: moving the root along the explicit component spine changes
the weight of a leaf behind the first attachment edge by exactly 2^{-k}. -/
theorem reroot_profile_formula (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (oldRoot l ss r) a = rootProfile l a / 2 ∧
    rootProfile (newRoot l ss r) a =
      (rootProfile l a / 2) * (1/2:ℝ)^ss.length := by
  constructor
  · simp only [oldRoot, rootProfile, rightComb_zero ss r a hr hs, add_zero]
  · simp only [newRoot, rootProfile, leftComb_profile ss l a hs, hr, add_zero]
    ring

theorem half_pow_lt_one (n : ℕ) (hn : 0 < n) : (1/2:ℝ)^n < 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have hle : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

/-- Theorem 5.3: profile injectivity for every nonempty root-relocation
spine. In a leaf-labelled phylogenetic tree choose any leaf of the left end
component; disjoint labels discharge the zero-profile hypotheses. -/
theorem reroot_profile_strict (l r : RTree A) (ss : List (RTree A)) (a : A)
    (hss : ss ≠ []) (hl : 0 < rootProfile l a)
    (hr : rootProfile r a = 0) (hs : ∀ s ∈ ss, rootProfile s a = 0) :
    rootProfile (newRoot l ss r) a < rootProfile (oldRoot l ss r) a := by
  obtain ⟨ho,hn⟩ := reroot_profile_formula l r ss a hr hs
  have hlen : 0 < ss.length := List.length_pos_iff_ne_nil.mpr hss
  have hp := half_pow_lt_one ss.length hlen
  rw [ho,hn]
  nlinarith

/-- Corollary 5.4: every genuine edge-root move on a labelled component
has distinct attachment profiles. The two end components and the side
components are the literal subtrees met along the unique path of the move. -/
theorem reroot_profiles_differ (l r : RTree A) (ss : List (RTree A))
    (hss : ss ≠ []) (hlr : Disjoint (leafset l) (leafset r))
    (hls : ∀ s ∈ ss, Disjoint (leafset l) (leafset s)) :
    ∃ a, rootProfile (oldRoot l ss r) a ≠ rootProfile (newRoot l ss r) a := by
  obtain ⟨a,ha⟩ := exists_positive_profile l
  have hal : a ∈ leafset l := (rootProfile_pos_iff l a).mp ha
  have hr : rootProfile r a = 0 :=
    rootProfile_zero_of_not_mem r a (fun har => Finset.disjoint_left.mp hlr hal har)
  have hs : ∀ s ∈ ss, rootProfile s a = 0 := by
    intro s hsm
    exact rootProfile_zero_of_not_mem s a
      (fun has => Finset.disjoint_left.mp (hls s hsm) hal has)
  exact ⟨a, ne_of_gt (reroot_profile_strict l r ss a hss ha hr hs)⟩

end TBRAdjacency
