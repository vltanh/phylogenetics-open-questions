module
public import BipartitionCover.Analytic
@[expose] public section
namespace BipartitionCover

/-- The wrong first merger inside a protected triple excludes the target cherry
split whenever at least one taxon lies outside the triple. -/
theorem crossing_cherry_pairs {α : Type*} [DecidableEq α]
    (U : Finset α) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hd : d ∈ U) :
    ¬CompatibleSplitSides U {a,b} {a,c} := by
  intro hc
  rcases hc with dis|sub|sub|un
  · exact Finset.disjoint_left.mp dis (by simp : a ∈ ({a,b}:Finset α)) (by simp)
  · have hb := sub (by simp : b ∈ ({a,b}:Finset α))
    simpa [Ne.symm hab,hbc] using hb
  · have hc' := sub (by simp : c ∈ ({a,c}:Finset α))
    simpa [Ne.symm hac,Ne.symm hbc] using hc'
  · have hu : d ∈ ({a,b}:Finset α) ∪ {a,c} := by rw [un]; exact hd
    simpa [hda,hdb,hdc] using hu

lemma coin_run_const (q c : ℝ) (k : ℕ) : coinRun q k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [coinRun, ih]
    ring

/-- A row survives exactly when at least one locus avoids its bad event. -/
theorem coin_row_survival (q c : ℝ) (k : ℕ) :
    coinRun q k (fun xs => if false ∈ xs then c else 0) = (1-q^k)*c := by
  induction k with
  | zero => simp [coinRun]
  | succ k ih =>
    simp [coinRun, ih, coin_run_const, pow_succ] <;> ring

/-- Exact independent-block obstruction, derived from the finite bit experiment. -/
theorem independent_blocker_failure (q : ℝ) (k M : ℕ) :
    1-blockerSurvival q k M = 1-(1-q^k)^M := by
  have hs : blockerSurvival q k M = (1-q^k)^M := by
    induction M with
    | zero => simp [blockerSurvival]
    | succ M ih =>
      rw [blockerSurvival, coin_row_survival, ih, pow_succ]
      ring
  rw [hs]

/-- A product cover upper bound implies an exact logarithmic sample obstruction. -/
theorem blocker_logarithmic_obstruction (k M : ℕ) {q δ : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(-Real.log q) := by
  have hp0 : 0 ≤ q^k := le_of_lt (pow_pos hq0 k)
  have hp1 : q^k ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
  have hbase : 0 ≤ 1-q^k := by linarith
  have he : 1-q^k ≤ Real.exp (-q^k) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q^k)
  have hp := pow_le_pow_left₀ hbase he M
  rw [← Real.exp_natCast_mul] at hp
  have hδpos : 0 < 1-δ := by linarith
  have hexp : 1-δ ≤ Real.exp ((M:ℝ)*(-q^k)) := le_trans (by linarith) hp
  have hlog := Real.log_le_log hδpos hexp
  rw [Real.log_exp] at hlog
  have hc : 0 < -Real.log (1-δ) := neg_pos.mpr (Real.log_neg hδpos (by linarith))
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hbound : (M:ℝ)*q^k ≤ -Real.log (1-δ) := by nlinarith
  have hlogs := Real.log_le_log (mul_pos hMr (pow_pos hq0 k)) hbound
  rw [Real.log_mul (ne_of_gt hMr) (pow_ne_zero _ (ne_of_gt hq0)), Real.log_pow] at hlogs
  rw [Real.log_div (ne_of_gt hMr) (ne_of_gt hc)]
  nlinarith

/-- The same obstruction for any bad-event probability bounded below by `exp(-d)`. -/
theorem blocker_exponential_scale (k M : ℕ) {q δ d : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfloor : Real.exp (-d) ≤ q)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*d := by
  have hb := blocker_logarithmic_obstruction k M hM hq0 hq1 hδ0 hδ1 hfailure
  have hl := Real.log_le_log (Real.exp_pos (-d)) hfloor
  rw [Real.log_exp] at hl
  have hk : (0:ℝ) ≤ k := by positivity
  have hm := mul_le_mul_of_nonneg_left (show -Real.log q ≤ d by linarith) hk
  exact hb.trans hm

/-- Protected segments with `3*h ≥ log 2` give a concrete finite-tree bound. -/
theorem triple_blocker_bounds {f h : ℝ} (hf : 0 < f)
    (hh : Real.log 2 ≤ 3*h) :
    Real.exp (-(f+Real.log 3)) ≤ tripleBlocker f h ∧
      0 < tripleBlocker f h ∧ tripleBlocker f h < 1 := by
  have hhalf : Real.exp (-3*h) ≤ (1/2:ℝ) := by
    have he := Real.exp_le_exp.mpr (show -3*h ≤ -Real.log 2 by linarith)
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] using he
  have he0 := Real.exp_pos (-f)
  have he1 : Real.exp (-f) < 1 := by
    simpa using (Real.exp_lt_exp.mpr (show -f < 0 by linarith))
  have hstem0 := Real.exp_pos (-3*h)
  have hstemgap : 0 < 1-Real.exp (-3*h) := by linarith
  have hq0 : 0 < tripleBlocker f h := by
    unfold tripleBlocker
    positivity
  have hfloor : Real.exp (-(f+Real.log 3)) = (1/3:ℝ)*Real.exp (-f) := by
    have hthree : Real.exp (-Real.log 3) = (1/3:ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3)]
      norm_num
    rw [neg_add, Real.exp_add, hthree]
    ring
  have hproduct := mul_le_mul_of_nonneg_left hhalf (le_of_lt he0)
  rw [hfloor]
  unfold tripleBlocker at *
  constructor
  · nlinarith
  constructor
  · exact hq0
  · nlinarith [mul_pos he0 hstem0]

/-- Explicit necessary sample bound realized by finite positive-length trees. -/
theorem finite_triple_obstruction (k M : ℕ) {f h δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hh : Real.log 2 ≤ 3*h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-(tripleBlocker f h)^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(f+Real.log 3) := by
  obtain ⟨hfloor,hq0,hq1⟩ := triple_blocker_bounds hf hh
  exact blocker_exponential_scale k M hM hq0 hq1 hδ0 hδ1 hfloor hfailure

/-- The existing near-star coupling also yields a lower obstruction at a
prescribed, rather than sample-dependent, positive minimum branch length. -/
theorem fixed_length_transfer (k : ℕ) {H f F₀ Ff : ℝ}
    (hstar : 2/3 ≤ F₀) (hgap : |Ff-F₀| ≤ (k:ℝ)*H*f)
    (hsmall : (k:ℝ)*H*f ≤ 1/6) : 1/2 ≤ Ff := by
  have hg := (abs_le.mp hgap).1
  linarith

/-- A perturbed rare split retains a quantitative confidence obstruction. -/
theorem perturbed_confidence_obstruction (k : ℕ) {p q β δ : ℝ}
    (hp0 : 0 ≤ p) (hperturb : p ≤ q+β) (hsmall : q+β ≤ 1/2)
    (hδ : 0 < δ) (hprob : (1-p)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*(2*q+2*β) := by
  exact confidence_obstruction k hp0 (hperturb.trans hsmall)
    (by linarith) hδ hprob

end BipartitionCover
