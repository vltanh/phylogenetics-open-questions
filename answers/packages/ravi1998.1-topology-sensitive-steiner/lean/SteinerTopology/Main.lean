import SteinerTopology.Support

namespace SteinerTopology

universe u v

/-- Exact finite averaging identity used at each internal node. -/
theorem mean_const_add (n : ℕ) (K a b : ℝ) (f g : Fin (n + 2) → ℝ) :
    (∑ i, (K + a * f i + b * g i)) / (n + 2) =
      K + a / (n + 2) * (∑ i, f i) + b / (n + 2) * (∑ i, g i) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  <;> ring

/-- The entire local estimate: exact median inequality, two triangle inequalities,
and a uniform representative chosen after the median has been fixed. -/
theorem local_estimate {X : Type v} [PseudoMetricSpace X] (n : ℕ)
    (O m : X) (o y r : Fin (n + 2) → X) (c : Fin (n + 2) → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : (∑ i, dist m (r i)) ≤ ∑ i, dist O (r i)) :
    (∑ j, ((∑ i, (c i + dist m (y i))) +
      a * dist m (r j) + b * dist O (r j))) / (n + 2) ≤
      ∑ i, ((1 + (a + b) / (n + 2)) * dist O (o i) +
        (c i + dist (y i) (r i) +
          (1 + (a + b) / (n + 2)) * dist (o i) (r i))) := by
  have hd : (0 : ℝ) < n + 2 := by positivity
  have hcost : (∑ i, (c i + dist m (y i))) ≤
      (∑ i, c i) + (∑ i, dist m (r i)) + (∑ i, dist (y i) (r i)) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 2))))
      (fun i _ => add_le_add_right
        (show dist m (y i) ≤ dist m (r i) + dist (y i) (r i) by
          simpa only [dist_comm (r i) (y i)] using dist_triangle m (r i) (y i)) (c i))
    simpa only [Finset.sum_add_distrib, add_assoc] using h
  have href : (∑ i, dist O (r i)) ≤
      (∑ i, dist O (o i)) + (∑ i, dist (o i) (r i)) := by
    simpa only [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 2))))
        (fun i _ => dist_triangle O (o i) (r i)))
  have hmed := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 1 + a / (n + 2) by positivity)
  have hq : 0 ≤ 1 + (a + b) / (n + 2) := by positivity
  have href' := mul_le_mul_of_nonneg_left href hq
  rw [mean_const_add]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hcost ⊢
  simp only [add_div] at href' ⊢
  nlinarith

namespace Tree

variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]
variable (ℓ : L → X) (M : Finset L → X)

/-- The representative set is an actual subset of distinct input occurrences;
its median inequality is therefore the oracle's literal fixed-subset guarantee. -/
theorem representative_median (p : ℕ) (hM : MedianSpec p ℓ M)
    {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (hp : n + 2 ≤ p) (z : (i : Fin (n + 2)) → Sample (kids i))
    (hinj : Function.Injective (fun i => (z i).1)) (x : X) :
    (∑ i, dist (M (representativeSet z)) (ℓ (z i).1)) ≤
      ∑ i, dist x (ℓ (z i).1) := by
  have hc : (representativeSet z).card ≤ p := by
    rw [representativeSet_card z hinj]
    exact hp
  have h := hM (representativeSet z) (representativeSet_nonempty z) hc x
  have hs (f : L → ℝ) : (∑ j ∈ representativeSet z, f j) = ∑ i, f (z i).1 := by
    rw [representativeSet, Finset.sum_image]
    intro i _ j _ hij
    exact hinj hij
  simpa only [hs] using h

/-- Main inductive theorem. The proof samples every child experiment and uses
the local estimate; neither an independence law nor a desired cost bound is a premise. -/
theorem sample_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sample ℓ M t).expect (objective ℓ t a b) ≤ bound ℓ t a b := by
  induction t generalizing a b with
  | leaf i => simp [sample, Law.pure, Law.expect, objective, cost, rootLabel, rootReference, bound]
  | node x n kids ih =>
    let q : ℝ := 1 + (a + b) / (n + 2)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    let P := Law.pi (fun i => sample ℓ M (kids i))
    let Q := fun z : (i : Fin (n + 2)) → Sample (kids i) =>
      Law.uniform (fun i => (((z i).1,
        (M (representativeSet z), fun j => (z j).2)) : Sample (.node x n kids)))
    change (P.bind Q).expect (objective ℓ (.node x n kids) a b) ≤
      ∑ i, (q * dist x (rootReference ℓ (kids i)) + bound ℓ (kids i) 1 q)
    refine (Law.expect_bind P Q (objective ℓ (.node x n kids) a b)).le.trans ?_
    calc
      P.expect (fun z => (Q z).expect (objective ℓ (.node x n kids) a b)) ≤
          P.expect (fun z => ∑ i,
            (q * dist x (rootReference ℓ (kids i)) + objective ℓ (kids i) 1 q (z i))) := by
        apply Law.expect_mono_on
        intro z hz
        have hs : ∀ i, Law.Mem (z i) (sample ℓ M (kids i)) := Law.mem_pi _ z hz
        have hm : ∀ i, (z i).1 ∈ leaves (kids i) :=
          fun i => sample_rep_mem ℓ M (kids i) (z i) (hs i)
        have hinj := representative_injective hu.2 z hm
        have hmed := representative_median ℓ M p hM hp.1 z hinj x
        have hlocal := local_estimate n x (M (representativeSet z))
          (fun i => rootReference ℓ (kids i))
          (fun i => rootLabel ℓ (kids i) (z i).2)
          (fun i => ℓ (z i).1) (fun i => cost ℓ (kids i) (z i).2) a b ha hb hmed
        simpa only [Q, Law.uniform, Law.expect, objective, cost, rootLabel,
          rootReference, q, one_mul, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hlocal
      _ = ∑ i, (sample ℓ M (kids i)).expect
          (fun z => q * dist x (rootReference ℓ (kids i)) + objective ℓ (kids i) 1 q z) :=
        Law.expect_pi_sum (fun i => sample ℓ M (kids i))
          (fun i z => q * dist x (rootReference ℓ (kids i)) + objective ℓ (kids i) 1 q z)
      _ ≤ ∑ i, (q * dist x (rootReference ℓ (kids i)) + bound ℓ (kids i) 1 q) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Law.expect_add, Law.expect_const]
        exact add_le_add_right (ih i (hu.1 i) (hp.2 i) 1 q (by norm_num) hq) _

/-- Constructive existence by finite averaging: a legal source-candidate labeling
has cost at most the topology-dependent weighted reference cost. -/
theorem exists_candidate_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    ∃ A : Labeling t, Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧
      cost ℓ t A ≤ bound ℓ t 0 0 := by
  rcases Law.exists_mem_le (sample ℓ M t) (objective ℓ t 0 0) with ⟨z, hz, hcost⟩
  refine ⟨z.2, sample_admissible ℓ M p t hu hp z hz, ?_⟩
  have hbound := sample_bound ℓ M p hM t hu hp 0 0 (by norm_num) (by norm_num)
  simpa [objective] using hcost.trans hbound

/-- The exact S(p) objective obeys the weighted bound for every reference labeling. -/
theorem algorithm_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    algorithmCost p ℓ M t ≤ bound ℓ t 0 0 := by
  rcases exists_candidate_bound ℓ M p hM t hu hp with ⟨A, hA, hbound⟩
  exact (algorithmCost_le ℓ M p t A hA).trans hbound

/-- A scalar coefficient certificate converts the weighted statement to a ratio. -/
theorem bound_le_cap (t : Tree L X) (a b R : ℝ) (hcap : CoefficientCap t a b R) :
    bound ℓ t a b ≤ R * referenceCost ℓ t := by
  induction t generalizing a b with
  | leaf i => simp [bound, referenceCost, cost]
  | node x n kids ih =>
    let q : ℝ := 1 + (a + b) / (n + 2)
    change q ≤ R ∧ ∀ i, CoefficientCap (kids i) 1 q R at hcap
    change (∑ i, (q * dist x (rootReference ℓ (kids i)) + bound ℓ (kids i) 1 q)) ≤ _
    calc
      _ ≤ ∑ i, (R * dist x (rootReference ℓ (kids i)) + R * referenceCost ℓ (kids i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add
          (mul_le_mul_of_nonneg_right hcap.1 dist_nonneg) (ih i 1 q (hcap.2 i))
      _ = R * referenceCost ℓ (.node x n kids) := by
        rw [referenceCost_node, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem algorithm_ratio (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (R : ℝ)
    (hcap : CoefficientCap t 0 0 R) :
    algorithmCost p ℓ M t ≤ R * referenceCost ℓ t :=
  (algorithm_bound ℓ M p hM t hu hp).trans (bound_le_cap ℓ t 0 0 R hcap)

/-- Degree-range invariance, without regularity or equal depths. -/
theorem uniform_cap (d : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hdR : (d : ℝ) + 1 ≤ R * ((d : ℝ) - 1)) (t : Tree L X)
    (hd : MinimumDegree d t) (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ R) :
    CoefficientCap t a b R := by
  induction t generalizing a b with
  | leaf i => trivial
  | node x n kids ih =>
    have hk : (0 : ℝ) < n + 2 := by positivity
    have hdn : (d : ℝ) ≤ n + 2 := by exact_mod_cast hd.1
    have hmul := mul_le_mul_of_nonneg_left hdn (sub_nonneg.mpr hR)
    have hc : a + b ≤ (R - 1) * (n + 2) := by nlinarith
    have hdiv : (a + b) / (n + 2) ≤ R - 1 := (div_le_iff₀ hk).mpr hc
    have hq : 1 + (a + b) / (n + 2) ≤ R := by linarith
    exact ⟨hq, fun i => ih i (hd.2 i) 1 (1 + (a + b) / (n + 2)) le_rfl hq⟩

/-- The artificial binary root need not satisfy the minimum branching bound. -/
theorem root_minimum_cap (d : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hdR : (d : ℝ) + 1 ≤ R * ((d : ℝ) - 1)) (x : X) (n : ℕ)
    (kids : Fin (n + 2) → Tree L X) (hd : ∀ i, MinimumDegree d (kids i)) :
    CoefficientCap (.node x n kids) 0 0 R := by
  change (1 + (0 + 0 : ℝ) / (n + 2) ≤ R) ∧
    ∀ i, CoefficientCap (kids i) 1 (1 + (0 + 0 : ℝ) / (n + 2)) R
  simpa only [zero_add, zero_div, add_zero] using
    (show (1 : ℝ) ≤ R ∧ ∀ i, CoefficientCap (kids i) 1 1 R from
      ⟨hR, fun i => uniform_cap d R hR hdR (kids i) (hd i) 1 1 le_rfl hR⟩)

/-- The original (d+1)/(d-1) factor extends to every degree interval [d,p]. -/
theorem degree_range_ratio (p d : ℕ) (hd : 2 ≤ d) (hM : MedianSpec p ℓ M)
    (t : Tree L X) (hu : Unique t) (hp : DegreeBound p t)
    (hmin : MinimumDegree d t) :
    algorithmCost p ℓ M t ≤ ((d + 1 : ℝ) / (d - 1)) * referenceCost ℓ t := by
  have hdreal : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hden : (0 : ℝ) < d - 1 := by linarith
  have hR : (1 : ℝ) ≤ (d + 1 : ℝ) / (d - 1) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  have heq : (d + 1 : ℝ) ≤ ((d + 1 : ℝ) / (d - 1)) * (d - 1) := by
    simp only [div_mul_cancel₀ _ (ne_of_gt hden), le_refl]
  exact algorithm_ratio ℓ M p hM t hu hp _
    (uniform_cap d _ hR heq t hmin 0 0 (by norm_num) (le_trans (by norm_num) hR))

/-- The paper's full degree-range statement: the root is exempt from the lower
bound, including when it is an artificial binary root. -/
theorem root_degree_range_ratio (p d : ℕ) (hd : 2 ≤ d) (hM : MedianSpec p ℓ M)
    (t : Tree L X) (hu : Unique t) (hp : DegreeBound p t)
    (hmin : RootMinimumDegree d t) :
    algorithmCost p ℓ M t ≤ ((d + 1 : ℝ) / (d - 1)) * referenceCost ℓ t := by
  have hdreal : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hden : (0 : ℝ) < d - 1 := by linarith
  have hR : (1 : ℝ) ≤ (d + 1 : ℝ) / (d - 1) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  have heq : (d + 1 : ℝ) ≤ ((d + 1 : ℝ) / (d - 1)) * (d - 1) := by
    simp only [div_mul_cancel₀ _ (ne_of_gt hden), le_refl]
  apply algorithm_ratio ℓ M p hM t hu hp
  cases t with
  | leaf i => trivial
  | node x n kids => exact root_minimum_cap d _ hR heq x n kids hmin

/-- Subdivision of the chosen rooting edge is removed by this exact triangle
inequality. The added node is absent from the returned labeling of the original tree. -/
theorem collapse_root_edge (left right : Tree L X) (A : Labeling left)
    (B : Labeling right) (m : X) :
    cost ℓ left A + cost ℓ right B +
      dist (rootLabel ℓ left A) (rootLabel ℓ right B) ≤
    cost ℓ left A + dist m (rootLabel ℓ left A) +
      (cost ℓ right B + dist m (rootLabel ℓ right B)) := by
  have h := dist_triangle (rootLabel ℓ left A) m (rootLabel ℓ right B)
  rw [dist_comm (rootLabel ℓ left A) m] at h
  linarith

/-- The reference length of the rooting edge is unchanged by placing its new
reference label at either endpoint. -/
theorem split_reference_edge (x y : X) : dist x x + dist x y = dist x y := by simp

end Tree

/-- Exact finite-depth envelope, and its strict improvement over the infinite-depth
constant, follow from this closed-form recurrence. -/
theorem coefficient_envelope_step (d h : ℕ) (hd : 2 ≤ d) :
    coefficientStep d (((d + 1 : ℝ) - 2 / (d : ℝ) ^ h) / (d - 1)) =
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ (h + 1)) / (d - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  simp only [coefficientStep, pow_succ]
  field_simp
  <;> ring

theorem coefficient_envelope_zero (d : ℕ) (hd : 2 ≤ d) :
    ((d + 1 : ℝ) - 2 / (d : ℝ) ^ 0) / (d - 1) = 1 := by
  have h : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  simp only [pow_zero, div_one]
  have he : (d + 1 : ℝ) - 2 = d - 1 := by ring
  rw [he, div_self h]

theorem pathCoefficient_nonneg (ds : List ℕ) : 0 ≤ pathCoefficient ds := by
  induction ds with
  | nil => norm_num [pathCoefficient]
  | cons d ds ih => unfold pathCoefficient coefficientStep; positivity

/-- Exact equality in the finite-depth envelope for a constant degree path. -/
theorem pathCoefficient_replicate (d h : ℕ) (hd : 2 ≤ d) :
    pathCoefficient (List.replicate h d) =
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ h) / (d - 1) := by
  induction h with
  | zero =>
    rw [List.replicate_zero, pathCoefficient]
    exact (coefficient_envelope_zero d hd).symm
  | succ h ih =>
    rw [List.replicate_succ, pathCoefficient, ih]
    exact coefficient_envelope_step d h hd

/-- Exact finite-depth upper envelope for mixed degrees, not just regular trees. -/
theorem path_coefficient_envelope (d : ℕ) (hd : 2 ≤ d) (ds : List ℕ)
    (hds : ∀ k ∈ ds, d ≤ k) :
    pathCoefficient ds ≤
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ ds.length) / (d - 1) := by
  induction ds with
  | nil => rw [List.length_nil, coefficient_envelope_zero d hd]; exact le_rfl
  | cons k ds ih =>
    have hdk : d ≤ k := hds k (by simp)
    have htail : ∀ j ∈ ds, d ≤ j := fun j hj => hds j (by simp [hj])
    have hi := ih htail
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdkreal : (d : ℝ) ≤ k := by exact_mod_cast hdk
    have hnum : 0 ≤ 1 + pathCoefficient ds := by
      have := pathCoefficient_nonneg ds
      linarith
    calc
      pathCoefficient (k :: ds) = 1 + (1 + pathCoefficient ds) / k := rfl
      _ ≤ 1 + (1 + pathCoefficient ds) / d :=
        add_le_add_right (div_le_div_of_nonneg_left hnum hdpos hdkreal) 1
      _ ≤ coefficientStep d (((d + 1 : ℝ) - 2 / (d : ℝ) ^ ds.length) / (d - 1)) :=
        add_le_add_right (div_le_div_of_nonneg_right (add_le_add_right hi 1) hdpos.le) 1
      _ = ((d + 1 : ℝ) - 2 / (d : ℝ) ^ (k :: ds).length) / (d - 1) := by
        rw [coefficient_envelope_step d ds.length hd]
        rfl

end SteinerTopology
