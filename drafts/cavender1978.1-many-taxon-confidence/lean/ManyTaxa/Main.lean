module
public import ManyTaxa.Defs
public noncomputable section
namespace ManyTaxa
open scoped BigOperators

theorem smallest_collection (n : ℕ) (hn : 4≤n) (t : Tree) (ht : good n t) :
    (∃ Q : Finset Quartet, defines n t Q ∧ Q.card=n-3 ∧ ∀ q∈Q, q.d=0) ∧
    ∀ Q : Finset Quartet, defines n t Q → n-3≤Q.card := by
  -- Delete a cherry away from the anchor and record its immediate sibling side.
  -- Reattaching the deleted leaf anywhere but its sister's pendant edge fails
  -- the anchored witness. Each original internal edge needs a four-subtree
  -- nearest-neighbor-interchange witness and each quartet can distinguish at most one.
  sorry

theorem false_witness (n : ℕ) (t u : Tree) (Q : Finset Quartet) (hq : defines n t Q)
    (hu : good n u) (ne : clades u≠clades t) : ∃ q∈Q, ¬displays u q := by
  by_contra! all
  exact ne (hq.2 u hu all)

theorem certification {Ω : Type*} [DecidableEq Ω] (n : ℕ) (t u : Tree)
    (Q : Finset Quartet) (hq : defines n t Q) (hu : good n u) (ne : clades u≠clades t)
    (w : Ω → ℝ) (hw : ∀ z,0≤w z) (accept : Finset Ω) (pass : Quartet → Finset Ω)
    (gate : ∀ q∈Q, accept⊆pass q) (α : ℝ)
    (local : ∀ q∈Q, ¬displays u q → weight w (pass q)≤α) :
    weight w accept≤α := by
  obtain ⟨q,hq',wrong⟩ := false_witness n t u Q hq hu ne
  exact (Finset.sum_le_sum_of_subset_of_nonneg (gate q hq') (fun x _ _ => hw x)).trans
    (local q hq' wrong)

theorem integrate_training {S : Type*} [Fintype S] (w fail : S → ℝ) (α : ℝ)
    (hw : ∀ s,0≤w s) (sum1 : ∑ s,w s=1) (cond : ∀ s,fail s≤α) :
    ∑ s,w s*fail s≤α := by
  calc
    _ ≤ ∑ s,w s*α := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (cond s) (hw s))
    _ = α := by rw [←Finset.sum_mul,sum1,one_mul]

theorem discordant_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1) :
    (1-x)/2*((1-y)/2)≤1/4 := by
  calc
    _ ≤ (1/2:ℝ)*(1/2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    _ = _ := by norm_num

theorem exact_binomial_cut (n : ℕ) (p p₀ α : ℝ) (hp : 0≤p) (hle : p≤p₀)
    (hp1 : p₀≤1) (ha : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => tail n k p₀≤α),successes n k p)≤α := by
  -- The rejection set is an upper interval. Couple the n Bernoulli trials
  -- through independent uniforms at parameters p and p₀.
  sorry

theorem sign_bias (plus minus : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) :
    plus/(plus+minus)≤1/2 := by
  apply (div_le_iff₀ nz).mpr
  linarith

theorem true_gap (a b c d s : ℝ) :
    (a*b)*(c*d)-(a*c*s)*(b*d*s)=productDelta (a*b*c*d) s ∧
    (a*b)*(c*d)-(a*d*s)*(b*c*s)=productDelta (a*b*c*d) s := by
  unfold productDelta; constructor <;> ring

theorem positive_gap (H s : ℝ) (hH : 0<H) (hs : 0≤s) (hs1 : s<1) :
    0<productDelta H s := by
  unfold productDelta
  nlinarith [mul_pos hH (mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith))]

theorem local_sign_calibration (m : ℕ) (plus minus α : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) (hα : 0≤α) :
    (∑ u∈(Finset.range (m+1)).filter (fun u => signProb u m≤α),
        successes m u (plus/(plus+minus)))≤α := by
  exact exact_binomial_cut m _ (1/2) α (div_nonneg hp nz.le)
    (sign_bias plus minus hp hn nonpos nz) (by norm_num) hα

theorem margin_calibration (n : ℕ) (p α : ℝ) (hp : 0≤p) (hcap : p≤1/4) (hα : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => passMargin n k α),successes n k p)≤α := by
  exact exact_binomial_cut n p (1/4) α hp hcap (by norm_num) hα

theorem positive_sign_power (m : ℕ) (hm : 0<m) (plus minus α : ℝ) (hp : 0≤plus)
    (hn : 0≤minus) (total : plus+minus≤1) (ha : 0<α) (ha1 : α<1)
    (signal : Real.sqrt (8*Real.log (1/α)/m)<2*(plus-minus)) :
    signFail m plus minus α ≤
      Real.exp (-(m:ℝ)*(2*(plus-minus)-Real.sqrt (8*Real.log (1/α)/m))^2/8) := by
  -- Hoeffding conditional on activity bounds the reported binomial tail.
  -- On failure the mean of m independent variables in [-2,2] is below h_m;
  -- a second Hoeffding application gives this distributional bound.
  sorry

theorem aggregate_power (n m : ℕ) (α Δ : ℝ) (risk : Fin (2*(n-3)) → ℝ)
    (each : ∀ i, risk i≤Real.exp (-(m:ℝ)*(Δ-Real.sqrt (8*Real.log (1/α)/m))^2/8)) :
    ∑ i,risk i ≤ evidencePower n m α Δ := by
  refine (Finset.sum_le_sum (fun i _ => each i)).trans_eq ?_
  simp [evidencePower]

theorem path_band_equivalence {E : Type*} [Fintype E] (q : E → ℝ) (h : ∀ e,0<q e)
    (L U : ℝ) (hL : 0<L) (hU : 0<U) :
    (L≤∏ e,q e ∧ (∏ e,q e)≤U) ↔
    (-Real.log U≤∑ e,-Real.log (q e) ∧ (∑ e,-Real.log (q e))≤-Real.log L) := by
  have hp : 0<∏ e,q e := Finset.prod_pos fun e _ => h e
  have logprod : Real.log (∏ e,q e)=∑ e,Real.log (q e) :=
    Real.log_prod (fun e _ => (h e).ne')
  rw [Finset.sum_neg_distrib,←logprod]
  simp [Real.log_le_log_iff hL hp,Real.log_le_log_iff hp hU,and_comm]

theorem weighted_obstruction {E K : ℕ} (A : Fin K → Fin E → ℝ)
    (x : Fin E → ℝ) (b y : Fin K → ℝ) (hy : ∀ i,0≤y i)
    (ann : ∀ e,∑ i,y i*A i e=0) (ok : ∀ i,(∑ e,A i e*x e)≤b i) :
    0≤∑ i,y i*b i := by
  calc
    0 = ∑ e,(∑ i,y i*A i e)*x e := by simp [ann]
    _ = ∑ i,y i*(∑ e,A i e*x e) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ok i) (hy i))

theorem rational_certificates {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ)
    (hw : ∀ i,0<w i) : ¬feasible A w ↔
    ∃ y : Fin K → ℕ, certificate A w y ∧ (Finset.univ.filter (fun i => y i≠0)).card≤E+1 := by
  -- Farkas duality after normalizing sum y=1 gives a negative-cost
  -- vertex. Its support has at most E+1 rows; the kernel and normalization
  -- have rational coefficients. Clear denominators and exponentiate.
  sorry

theorem coverage_from_bands {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) (hw : ∀ z,0≤w z)
    (band misses : Finset Ω) (subset : misses⊆band) (α : ℝ) (level : weight w band≤α) :
    weight w misses≤α := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg subset (fun x _ _ => hw x)).trans level
end ManyTaxa
