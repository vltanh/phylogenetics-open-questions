import MSTCertificates.Traversal

open scoped BigOperators

namespace MSTCertificates

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

theorem mst_nonnegative (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) : 0 ≤ M := by
  rcases hM.1 with ⟨t, _, ht⟩
  rw [← ht]
  exact t.cost_nonneg hd

theorem diameter_nonnegative (hd : DistanceLaw d) {S : Finset α} {D : ℝ}
    (hD : IsDiameter d S D) : 0 ≤ D := by
  rcases hD.2 with ⟨a, _, b, _, he⟩
  rw [← he]
  exact hd.nonneg a b

/-- An explicit finite star; no graph algorithm or existence theorem is assumed. -/
theorem finite_star (a : α) (S : Finset α) : ∃ t : Tree α,
    t.root = a ∧ t.nodes = insert a S ∧ t.cost d = ∑ b ∈ S, d a b := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨Tree.tip a, rfl, by simp [Tree.nodes], by simp [Tree.cost]⟩
  | @insert b S hb ih =>
      rcases ih with ⟨t, hr, hn, hc⟩
      refine ⟨Tree.graft t (Tree.tip b), hr, ?_, ?_⟩
      · ext x
        simp [Tree.nodes, hn, or_assoc, or_left_comm, or_comm]
      · simp [Tree.cost, Tree.root, hr, hc, hb, add_comm]

theorem mst_star_upper (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D) :
    M ≤ ((S.card : ℝ) - 1) * D := by
  rcases hD.2 with ⟨a, ha, b, hb, hab⟩
  rcases finite_star (d := d) a (S.erase a) with ⟨t, _, hn, hc⟩
  have hn' : t.nodes = S := by simpa [Finset.insert_erase ha] using hn
  have h₁ := hM.2 t hn'
  rw [hc] at h₁
  have h₂ : (∑ x ∈ S.erase a, d a x) ≤ ∑ _x ∈ S.erase a, D := by
    apply Finset.sum_le_sum
    intro x hx
    exact hD.1 a ha x (Finset.mem_of_mem_erase hx)
  have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  have hcast : ((S.erase a).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  have h₃ : (∑ _x ∈ S.erase a, D) = ((S.card : ℝ) - 1) * D := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1
    linarith
  linarith

/-- Paper Theorem 2(a): a terminal MST plus any terminal separation is bounded
by twice the cost of every evolutionary tree. -/
theorem mst_endpoint_bound (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (t : Tree α) (hS : S ⊆ t.nodes)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) :
    M + d a b ≤ 2 * t.cost d := by
  rcases t.open_walk hd a (hS ha) b (hS hb) with ⟨p, hp, hc⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans hS hp) with ⟨q, hn, he⟩
  have hm := hM.2 q.asTree (by simpa using hn)
  rw [Route.asTree_cost] at hm
  linarith

/-- Paper Theorem 2(b): the computable diameter certificate. -/
theorem mst_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (t : Tree α) (hS : S ⊆ t.nodes) : certificate M D ≤ t.cost d := by
  rcases hD.2 with ⟨a, ha, b, hb, he⟩
  have h := mst_endpoint_bound hd hM t hS a b ha hb
  rw [he] at h
  unfold certificate
  linarith

theorem optimum_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) : certificate M D ≤ W := by
  rcases hW.1 with ⟨t, ht, he⟩
  simpa [he] using mst_diameter_bound hd hM hD t ht

/-- Paper Corollary 3(a): a ratio is reported only when its denominator is positive. -/
theorem certified_ratio (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) (hpos : 0 < M + D) :
    0 < W ∧ M / W ≤ ratioCertificate M D := by
  have hm := mst_nonnegative hd hM
  have hb := optimum_diameter_bound hd hM hD hW
  have hw : 0 < W := by unfold certificate at hb; linarith
  refine ⟨hw, ?_⟩
  unfold ratioCertificate
  apply (div_le_div_iff₀ hw hpos).2
  unfold certificate at hb
  nlinarith

/-- Paper Corollary 3(b): the new ratio never exceeds Gusfield's a priori ratio. -/
theorem ratio_improves_prior (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hk : 2 ≤ S.card) (hpos : 0 < M + D) :
    ratioCertificate M D ≤ 2 * ((S.card : ℝ) - 1) / (S.card : ℝ) := by
  have hs := mst_star_upper hd hM hD
  have hk' : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  unfold ratioCertificate
  apply (div_le_div_iff₀ hpos hk').2
  nlinarith

/-- Paper Corollary 3(c): the improvement is strict precisely away from equality
in the elementary MST-versus-diameter inequality. -/
theorem ratio_strict_iff {k M D : ℝ} (hk : 0 < k) (hpos : 0 < M + D) :
    ratioCertificate M D < 2 * (k - 1) / k ↔ M < (k - 1) * D := by
  unfold ratioCertificate
  rw [div_lt_div_iff₀ hpos hk]
  constructor <;> intro h <;> nlinarith

/-- Paper Corollary 3(d): when M=D, the given terminal MST is itself optimal. -/
theorem mst_is_optimal_of_diameter (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S M) : IsSteinerOptimum d S M := by
  constructor
  · rcases hM.1 with ⟨t, ht, hc⟩
    exact ⟨t, by simpa [ht], hc⟩
  · intro t ht
    have h := mst_diameter_bound hd hM hD t ht
    unfold certificate at h
    linarith

/-- Paper Theorem 4: endpoint-aware path lower bounds yield stronger tree
certificates. The covering walk is constructed from the actual tree. -/
theorem endpoint_path_certificate (hd : DistanceLaw d) {S : Finset α}
    {a b : α} {H : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hH : PathLowerBound d S a b H) (t : Tree α) (ht : S ⊆ t.nodes) :
    (H + d a b) / 2 ≤ t.cost d := by
  rcases t.open_walk hd a (ht ha) b (ht hb) with ⟨p, hp, hc⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans ht hp) with ⟨q, hq, he⟩
  have hh := hH q hq
  linarith

end MSTCertificates
