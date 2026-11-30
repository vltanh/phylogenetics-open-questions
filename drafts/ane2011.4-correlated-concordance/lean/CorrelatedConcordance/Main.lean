import CorrelatedConcordance.Defs

set_option autoImplicit false

namespace CorrelatedConcordance

theorem weight_padd (p q : List ℝ) (f : ℕ → ℝ) :
    weight (padd p q) f = weight p f + weight q f := by
  induction p generalizing q f with
  | nil => simp [padd, weight]
  | cons a p ih =>
      cases q with
      | nil => simp [padd, weight]
      | cons b q => simp only [padd, weight, ih]; ring

theorem weight_scale (a : ℝ) (p : List ℝ) (f : ℕ → ℝ) :
    weight (scale a p) f = a * weight p f := by
  induction p generalizing f with
  | nil => simp [scale, weight]
  | cons b p ih =>
      change (a * b) * f 0 + weight (scale a p) (fun k => f (k + 1)) =
        a * (b * f 0 + weight p (fun k => f (k + 1)))
      rw [ih]
      ring

theorem weight_function_scale (a : ℝ) (p : List ℝ) (f : ℕ → ℝ) :
    weight p (fun k => a * f k) = a * weight p f := by
  induction p generalizing f with
  | nil => simp [weight]
  | cons b p ih => simp only [weight, ih]; ring

theorem weight_pmul (p q : List ℝ) (f : ℕ → ℝ) :
    weight (pmul p q) f = weight p (fun i => weight q (fun j => f (i + j))) := by
  induction p generalizing f with
  | nil => simp [pmul, weight]
  | cons a p ih =>
      simp only [pmul, weight_padd, weight_scale, weight, zero_mul, zero_add, Nat.zero_add, ih]
      congr 1
      apply congrArg (weight p)
      funext i
      apply congrArg (weight q)
      funext j
      congr 1
      omega

theorem weight_tiltAt (p : List ℝ) (t f : ℕ → ℝ) (n : ℕ) :
    weight (tiltAt p t n) f = weight p (fun k => t (n + k) * f k) := by
  induction p generalizing n f with
  | nil => simp [tiltAt, weight]
  | cons a p ih =>
      simp only [tiltAt, weight, ih, Nat.add_zero]
      have h : (fun k => t (n + 1 + k) * f (k + 1)) =
          (fun k => t (n + (k + 1)) * f (k + 1)) := by
        funext k
        congr 2 <;> omega
      rw [h]
      ring

theorem weight_tilt (p : List ℝ) (t f : ℕ → ℝ) :
    weight (tilt p t) f = weight p (fun k => t k * f k) := by
  simpa [tilt] using weight_tiltAt p t f 0

theorem choices_compression (fs : List Factor) (f : ℕ → ℝ) :
    choices fs f = weight (choicePoly fs) f := by
  induction fs generalizing f with
  | nil => simp [choices, choicePoly, weight]
  | cons b fs ih =>
      rcases b with ⟨a, b⟩
      simp only [choices, choicePoly, weight_padd, weight_scale, weight,
        zero_mul, zero_add, ih]

/-- Main finite algebra theorem: a genuinely exponential mask recurrence equals
the dense polynomial convolution algorithm. -/
theorem block_histories_compression (bs : List Block) (f : ℕ → ℝ) :
    blockHistories bs f = weight (compiled bs) f := by
  induction bs generalizing f with
  | nil => simp [blockHistories, compiled, weight]
  | cons b bs ih =>
      simp only [blockHistories, compiled, choices_compression, weight_pmul, weight_tilt]
      congr 1
      funext k
      rw [ih]

theorem evidence_compression (bs : List Block) (A : ℝ) :
    evidence bs A = weight (compiled bs) (fun n => 1 / rising A n) := by
  exact block_histories_compression bs _

theorem joint_compression (cs ds : List Block) (h : ℕ → ℕ → ℝ) :
    jointHistories cs ds h =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b => h a b)) := by
  unfold jointHistories
  rw [block_histories_compression]
  congr 1
  funext a
  exact block_histories_compression ds _

theorem clade_moment_compression (cs ds : List Block) (ac ad : ℝ) (p q : ℕ) :
    cladeMoment cs ds ac ad p q =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b =>
        betaMoment (ac + a) (ad + b) p q / rising (ac + ad) (a + b))) := by
  exact joint_compression cs ds _

theorem rising_add (a : ℝ) (n m : ℕ) :
    rising a (n + m) = rising a n * rising (a + n) m := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
      change rising a (n + m) * (a + ((n + m : ℕ) : ℝ)) =
        rising a n * (rising (a + n) m * (a + n + m))
      rw [ih, Nat.cast_add]
      ring

theorem beta_zero_moment (a b : ℝ) : betaMoment a b 0 0 = 1 := by
  simp [betaMoment, rising]

theorem clade_zero_moment (cs ds : List Block) (ac ad : ℝ) :
    cladeMoment cs ds ac ad 0 0 =
      jointHistories cs ds (fun a b => 1 / rising (ac + ad) (a + b)) := by
  simp only [cladeMoment, beta_zero_moment]

theorem normalized_clade_weights (cs ds : List Block) (A : ℝ)
    (hZ : jointHistories cs ds (fun a b => 1 / rising A (a + b)) ≠ 0) :
    weight (compiled cs) (fun a => weight (compiled ds)
        (fun b => 1 / rising A (a + b))) /
      jointHistories cs ds (fun a b => 1 / rising A (a + b)) = 1 := by
  rw [← joint_compression]
  exact div_self hZ

theorem inc_comm {ι : Type*} [DecidableEq ι] (c : ι → ℕ) (i j : ι) :
    inc (inc c i) j = inc (inc c j) i := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp_all [inc, Function.update_apply]

theorem history_step_comm {ι : Type*} [DecidableEq ι]
    (f g : TaggedFactor ι) (h : (ι → ℕ) → ℝ) :
    historyStep f (historyStep g h) = historyStep g (historyStep f h) := by
  funext c
  simp only [historyStep]
  rw [inc_comm c f.tag g.tag]
  ring

/-- Reordering factors into per-tree groups preserves every chronological
refresh-history sum, for every terminal function of the count vector. -/
theorem histories_permutation {ι : Type*} [DecidableEq ι]
    {fs gs : List (TaggedFactor ι)} (hp : fs.Perm gs) (h : (ι → ℕ) → ℝ) :
    histories fs h = histories gs h := by
  letI : LeftCommutative (historyStep (ι := ι)) := ⟨history_step_comm⟩
  exact hp.foldr_eq h

theorem forced_choices (n : ℕ) (f : ℕ → ℝ) :
    choices (List.replicate n (0, 1)) f = f n := by
  induction n generalizing f with
  | zero => simp [choices]
  | succ n ih => simp [List.replicate_succ, choices, ih]

theorem independent_histories (ns : List (ℝ × ℕ)) (f : ℕ → ℝ) :
    blockHistories (ns.map (fun b => forcedBlock b.1 b.2)) f =
      (ns.map (fun b => rising b.1 b.2)).prod * f ((ns.map Prod.snd).sum) := by
  induction ns generalizing f with
  | nil => simp [blockHistories]
  | cons b ns ih =>
      rcases b with ⟨a, n⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons, blockHistories,
        forcedBlock, forced_choices]
      change rising a n * blockHistories (ns.map (fun b => forcedBlock b.1 b.2))
        (fun j => f (n + j)) = _
      rw [ih]
      ring

/-- The zero-persistence limit is the original Dirichlet-multinomial BCA prior. -/
theorem independent_evidence (ns : List (ℝ × ℕ)) (A : ℝ) :
    evidence (ns.map (fun b => forcedBlock b.1 b.2)) A =
      (ns.map (fun b => rising b.1 b.2)).prod /
        rising A ((ns.map Prod.snd).sum) := by
  unfold evidence
  rw [independent_histories]
  ring

theorem average_refresh {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r : ℝ) (f : ι → ℝ) :
    average π (refreshAction π r f) = average π f := by
  unfold average refreshAction
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have h₁ : (∑ i, π i * (r * f i)) = r * ∑ i, π i * f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have h₂ : (∑ i, π i * ((1 - r) * ∑ j, π j * f j)) =
      (∑ i, π i) * ((1 - r) * ∑ j, π j * f j) := by
    rw [Finset.sum_mul]
  simp only [average]
  rw [h₁, h₂, hπ]
  ring

theorem refresh_semigroup {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r s : ℝ) (f : ι → ℝ) :
    refreshAction π r (refreshAction π s f) = refreshAction π (r * s) f := by
  funext i
  change r * (s * f i + (1 - s) * average π f) +
      (1 - r) * average π (refreshAction π s f) =
      (r * s) * f i + (1 - r * s) * average π f
  rw [average_refresh π hπ s f]
  ring

/-- Conditional covariance of a clade indicator after persistence r. -/
theorem refresh_clade_covariance (q r : ℝ) :
    q * (r + (1 - r) * q) - q ^ 2 = r * q * (1 - q) := by
  ring

/-- Integrating the conditional joint probability with the classical Dirichlet
first and second moments gives the spatial covariance and its BCA baseline. -/
theorem integrated_clade_covariance (q A r : ℝ) (hA : A + 1 ≠ 0) :
    r * q + (1 - r) * (q ^ 2 + q * (1 - q) / (A + 1)) - q ^ 2 =
      q * (1 - q) * (1 + A * r) / (A + 1) := by
  field_simp [hA]
  <;> ring

theorem budget_bound (ds : List ℕ) : budget ds ≤ ((ds.map (· + 1)).sum)^2 := by
  induction ds with
  | nil => simp [budget]
  | cons d ds ih =>
      simp only [budget, List.map_cons, List.sum_cons]
      nlinarith [Nat.zero_le ((d + 1) * (ds.map (· + 1)).sum)]

theorem occupied_count_bound (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d) :
    ds.length ≤ ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
      have hd : 1 ≤ d := h d (by simp)
      have ht : ∀ e ∈ ds, 1 ≤ e := by
        intro e he
        exact h e (by simp [he])
      have hi := ih ht
      simp only [List.length_cons, List.sum_cons]
      omega

theorem size_identity (ds : List ℕ) :
    (ds.map (· + 1)).sum = ds.sum + ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]; omega

/-- Every occupied group has degree at least one. Total degree is the number
of loci, so the explicit dense arithmetic budget is quadratic in that number. -/
theorem quadratic_budget (ds : List ℕ) (h : ∀ d ∈ ds, 1 ≤ d) :
    budget ds ≤ 4 * ds.sum^2 := by
  have hb := budget_bound ds
  have hc := occupied_count_bound ds h
  rw [size_identity] at hb
  nlinarith

end CorrelatedConcordance
