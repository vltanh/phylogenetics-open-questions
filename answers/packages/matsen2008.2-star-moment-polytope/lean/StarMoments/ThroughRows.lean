module

public import StarMoments.Automatic
public import StarMoments.PositiveTables

@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace StarMoments

variable {n : ℕ}

theorem separating_weights (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    ∃ w : Profile n, 0 < ∑ S, w S ∧ pair p w = -1 ∧
      (∀ r ∈ fullRows n, r ≠ p → 1 ≤ pair r w) ∧
      ((∀ z, ∃ S, p S = 0 ∧ monochromatic z S) → ∀ z, 0 < ∑ S, w S * starTable (endpoint S) z) := by
  obtain ⟨hs, δ, hδ, hgap⟩ := escape_data hn hp
  let N : ℝ := Fintype.card (Subsets n)
  let K := max (2 / δ) ((N+1)*2^n)
  have hK : (N+1)*2^n ≤ K := le_max_right _ _
  have hN : N < K := by
    have hpow : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    exact (lt_add_one N).trans_le
      ((le_mul_of_one_le_right (by unfold N; positivity) hpow).trans hK)
  have hpos : 0 < K := lt_of_le_of_lt (by unfold N; positivity) hN
  let w : Profile n := fun S => K * outside p S - 1
  have hr (r) (h : r ∈ fullRows n) : pair r w = K * pair r (outside p) - 1 := by
    rw [show w = fun S => K * outside p S - 1 from rfl,
      pair_subtract ((full_rows_iff _).mp h).1]
    simp only [pair, Finset.mul_sum, mul_left_comm]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact sub_pos.mpr (hN.trans_le (le_mul_of_one_le_right hpos.le hs))
  · rw [hr _ hp, pair_outside ((full_rows_iff _).mp hp).1, mul_zero, zero_sub]
  · intro r h he
    rw [hr _ h]
    have h2 := (div_le_iff₀ hδ).mp (show 2 / δ ≤ K from le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_left (hgap r h he) hpos.le]
  intro hp0 z
  have hl (S : Subsets n) := site_law (endpoint_parameter S)
  have hsum : (∑ S : Subsets n, starTable (endpoint S) z) ≤ N := by
    calc
      _ ≤ ∑ _ : Subsets n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro S _
        exact (Finset.single_le_sum (f := starTable (endpoint S))
          (fun i _ => (hl S).1 i) (Finset.mem_univ z)).trans_eq (hl S).2
      _ = N := by simp [N]
  have hb : 1 / (2:ℝ)^n ≤ ∑ S, outside p S * starTable (endpoint S) z := by
    obtain ⟨S,hS,hm⟩ := hp0 z
    have ht := Finset.single_le_sum (f := fun A => outside p A * starTable (endpoint A) z)
      (fun A _ => mul_nonneg (by unfold outside; split <;> norm_num) ((hl A).1 z))
      (Finset.mem_univ S)
    rw [show outside p S = 1 by simp [outside,hS], one_mul] at ht
    exact (monochromatic_weight _ _ hm).trans ht
  have hc : N + 1 ≤ K * (1/(2:ℝ)^n) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr hK
  simp only [w, sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact sub_pos.mpr (hsum.trans_lt ((lt_add_one N).trans_le
    (hc.trans (mul_le_mul_of_nonneg_left hb hpos.le))))

private theorem homogeneous_rows {T : Type} [Fintype T] (hn : 3 ≤ n)
    (R : Finset (Profile n)) (hR : R ⊆ fullRows n) (D : Profile n → Prop)
    (hd : ∀ p ∈ R, ∀ w : Profile n,
      ((∀ z, ∃ S, p S = 0 ∧ monochromatic z S) → ∀ z, 0 < ∑ S, w S * starTable (endpoint S) z) → D w)
    (hplus : ∀ u v, D u → D v → D (fun i => u i + v i))
    (a : T → Profile n)
    (hdesc : ∀ w, 0 < (∑ i, w i) → D w →
      ((∀ r ∈ fullRows n, 0 ≤ pair r w) ↔ ∀ j, 0 ≤ pair (a j) w)) :
    R.card ≤ Fintype.card T := by
  choose w hw using fun p : R => separating_weights hn (hR p.property)
  have hD (p : R) := hd _ p.property (w p) (hw p).2.2.2
  have bad (p : R) : ∃ j, pair (a j) (w p) < 0 := by
    by_contra! hg
    have h := (hdesc (w p) (hw p).1 (hD p)).mpr hg _ (hR p.property)
    rw [(hw p).2.1] at h
    norm_num at h
  choose code hc using bad
  have hi : Function.Injective code := by
    intro p q he
    by_contra hpq
    have hnq : (p : Profile n) ≠ q := fun h => hpq (Subtype.ext h)
    have hs : 0 < ∑ i, (w p i + w q i) := by
      rw [Finset.sum_add_distrib]
      exact add_pos (hw p).1 (hw q).1
    have heq (r : Profile n) :
        pair r (fun i => w p i + w q i) = pair r (w p) + pair r (w q) := by
      simp only [pair, mul_add, Finset.sum_add_distrib]
    have hgood : ∀ r ∈ fullRows n, 0 ≤ pair r (fun i => w p i + w q i) := by
      intro r hr
      rw [heq]
      by_cases hrp : r = p
      · rw [hrp, (hw p).2.1]
        linarith [(hw q).2.2.1 p (hR p.property) hnq]
      have ha := (hw p).2.2.1 r hr hrp
      by_cases hrq : r = q
      · rw [hrq] at ha ⊢
        rw [(hw q).2.1]
        linarith
      linarith [(hw q).2.2.1 r hr hrq]
    have h := (hdesc _ hs (hplus _ _ (hD p) (hD q))).mp hgood (code p)
    rw [heq] at h
    have hq := hc q
    rw [← he] at hq
    exact (add_neg (hc p) hq).not_ge h
  simpa using Fintype.card_le_of_injective code hi

private theorem scaled_test {ι : Type} [Fintype ι] (c : ι → ℝ) (b : ℝ)
    (v : Subsets n → ι → ℝ) (w : Profile n) (hw : 0 < ∑ S, w S) :
    b ≤ pair c (fun i => ∑ S, (w S / (∑ A, w A)) * v S i) ↔
      0 ≤ pair (fun S => pair c (v S) - b) w := by
  have he : pair c (fun i => ∑ S, (w S / (∑ A, w A)) * v S i) =
      pair (fun S => pair c (v S)) w / (∑ A, w A) := by
    simp only [pair, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, le_div_iff₀ hw]
  simp only [pair, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonneg]

private theorem scaled_star (w : Profile n) (hw : 0 < ∑ S, w S) :
    (∀ r ∈ fullRows n, 0 ≤ pair r w) ↔
      InStar n (endpointSum (fun S => w S / (∑ A, w A))) := by
  have hsum : (∑ S, w S / (∑ A, w A)) = 1 := by
    rw [← Finset.sum_div, div_self hw.ne']
  rw [full_iff_halfspaces, fullHalfspaces, and_iff_right (endpoint_sum_normalized _ hsum)]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  rw [score_endpoints hr]
  have he : pair r (fun S => w S / (∑ A, w A)) = pair r w / (∑ A, w A) := by
    simp only [pair, Finset.sum_div, mul_div_assoc]
  rw [he, le_div_iff₀ hw, zero_mul]

/-- `lem:expose` Each remaining row needs a distinct test that is slack on some endpoint. -/
theorem positive_site_count {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    (positiveRows n).card ≤ (Finset.univ \ tightTests c b).card := by
  let J := Finset.univ \ tightTests c b
  rw [← Fintype.card_coe J]
  let v (S : Subsets n) := starTable (endpoint S)
  let D (w : Profile n) := ∀ z, 0 < ∑ S, w S * v S z
  refine homogeneous_rows hn _ (Finset.filter_subset _ _) D
    (fun _ hp _ h => h (Finset.mem_filter.mp hp).2) ?_
    (fun (j : J) S => pair (c j) (v S) - b j) ?_
  · intro u w hu hw z
    simp only [add_mul, Finset.sum_add_distrib]
    exact add_pos (hu z) (hw z)
  intro w hw hd
  let u (S : Subsets n) := w S / (∑ A, w A)
  let t : Table n := fun z => ∑ S, u S * v S z
  have ht (z) : 0 < t z := by
    simp only [t, u, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_pos (hd z) hw
  have he : fourier t = endpointSum u := by
    funext A
    unfold t v
    rw [mixture_fourier]
    simp only [endpoint_transform, endpointSum]
  rw [scaled_star w hw]
  change InStar n (endpointSum u) ↔ _
  have hs : (∑ S, u S) = 1 := by
    unfold u
    rw [← Finset.sum_div, div_self hw.ne']
  have hnt : normalized (fourier t) := by rw [he]; exact endpoint_sum_normalized u hs
  rw [← he, ← closed_iff_star, hdesc _ ht hnt]
  have eq (j : T) : b j ≤ pair (c j) t ↔ 0 ≤ pair (fun S => pair (c j) (v S) - b j) w :=
    scaled_test (c j) (b j) v w hw
  constructor
  · intro h j
    exact (eq j).mp (h j)
  intro h j
  apply (eq j).mpr
  by_cases hj : j ∈ tightTests c b
  · have hb : ∀ S, pair (c j) (v S) = b j := (Finset.mem_filter.mp hj).2
    rw [show (fun S => pair (c j) (v S) - b j) = (0 : Profile n) by
      funext S; simp [hb]]
    simp [pair]
  exact h ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩

/-- `lem:expose` On strictly positive site laws each facet through the uniform endpoint requires a distinct test. -/
theorem through_origin_count {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T := by
  have hsub : (fullRows n).filter (fun p => p ∅ = 0) ⊆ positiveRows n := by
    intro p hp
    obtain ⟨hr,h0⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hr, fun _ => ⟨∅, h0, false, by simp⟩⟩
  have hh := positive_site_count hn c b (fun t ht h => hdesc t ht (by
    simpa [fourier,character] using h.1))
  exact ((Finset.card_le_card hsub).trans hh).trans
    (Finset.card_le_univ _)

/-- `lem:expose` Every affine description on normalized Fourier profiles uses at least one test per facet. -/
theorem full_profile_count {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    (fullRows n).card ≤ Fintype.card T := by
  refine homogeneous_rows hn _ (Finset.Subset.refl _) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun j S => pair (c j) (endpointProfile S) - b j) ?_
  intro w hw _
  have hs : (∑ S, w S / (∑ A, w A)) = 1 := by
    rw [← Finset.sum_div, div_self hw.ne']
  rw [scaled_star w hw, hdesc _ (endpoint_sum_normalized _ hs)]
  exact forall_congr' fun j => scaled_test (c j) (b j) endpointProfile w hw

/-- `lem:expose` The facets through the uniform endpoint give the same lower bound for normalized profiles. -/
theorem through_profile_count {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T :=
  (Finset.card_filter_le _ _).trans (full_profile_count hn c b hdesc)

end StarMoments
