module

public import ContinuousLikelihood.Grid
public import ContinuousLikelihood.Splits
public import ContinuousLikelihood.Quartet
public import ContinuousLikelihood.Likelihood

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

/-- A competing topology missing one of the specified splits is separated in total variation.  Paper `prop:tail`. -/
theorem split_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ) (A : Side n)
    (T : Sides n) (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hi : internal A) (hw : shortPairs p s u A)
    (hT : compatible T) (hQ : quartetLaw T q) (hmiss : A ∉ T) : gap s u ≤ tv p q := by
  obtain ⟨E, F, hE, hF, h⟩ := hw
  by_contra! hlt
  apply hmiss
  refine linked_split T A E F hT hi hE hF ?_
  intro a ha b hb c hc d hd hab hcd e f
  have different {x y} (hx : x ∈ A) (hy : y ∈ Aᶜ) : x ≠ y := fun eq => hy (eq ▸ hx)
  by_contra hbad
  have qf := hQ a b c d hab hcd (different ha hc) (different ha hd)
    (different hb hc) (different hb hd) hbad
  exact hlt.not_ge (quartet_separation p q s u hp hq hs hu hu1 a b c d
    (h a ha b hb c hc d hd hab hcd e f) qf)

private theorem nnL {Ω : Type} [Fintype Ω] {k : ℕ} {p : Law Ω} (h : ProbabilityLaw p)
    (x : Fin k → Ω) : 0 ≤ likelihood p x :=
  prod_nonneg fun _ _ => h.1 _

private theorem totalL {Ω : Type} [Fintype Ω] {k : ℕ} {p : Law Ω} (h : ProbabilityLaw p) :
    ∑ x : Fin k → Ω, likelihood p x = 1 := by
  classical
  unfold likelihood
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Ω) => p i)]
  simp [h.2]

private theorem boundedL {Ω : Type} [Fintype Ω] {k : ℕ} (M : Set (Law Ω))
    (h : ∀ q ∈ M, ProbabilityLaw q) (x : Fin k → Ω) :
    BddAbove (Set.range fun q : M => likelihood q.1 x) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (single_le_sum (f := likelihood q.1) (fun y _ => nnL (h _ q.2) y)
    (mem_univ x)).trans_eq (totalL (h _ q.2))

private theorem memberL {Ω : Type} [Fintype Ω] {k : ℕ} {M : Set (Law Ω)}
    (h : ∀ q ∈ M, ProbabilityLaw q) (x : Fin k → Ω) {p : Law Ω} (hp : p ∈ M) :
    likelihood p x ≤ score M x :=
  le_csSup (boundedL M h x) ⟨⟨p, hp⟩, rfl⟩

private theorem enlarge {Ω : Type} [Fintype Ω] {k : ℕ} {M N : Set (Law Ω)}
    (h : ∀ q ∈ N, ProbabilityLaw q) (x : Fin k → Ω) (hm : M.Nonempty) (hs : M ⊆ N) :
    score M x ≤ score N x := by
  let : Nonempty M := hm.to_subtype
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨q, rfl⟩
  exact memberL h x (hs q.2)

/-- A union bound over the rounded laws controls the probability of excessive likelihood.  Paper `prop:over`. -/
theorem upper_tail {Ω : Type} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (M : Set (Law Ω)) (G : Finset (Law Ω)) (c W : ℝ)
    (hm : ∀ q ∈ M, ProbabilityLaw q)
    (hg : ∀ q ∈ G, ProbabilityLaw q) (hc : Envelope c M G) :
    independentMass (k := k) p {x | Real.exp W * likelihood p x < score M x} ≤
      (G.card : ℝ) * Real.exp (k * c - W) := by
  classical
  let B (x : Fin k → Ω) := ∑ q ∈ G, likelihood q x
  have bn (x : Fin k → Ω) : 0 ≤ B x := sum_nonneg fun q hq => nnL (hg q hq) x
  have bd (x : Fin k → Ω) : score M x ≤ Real.exp (k * c) * B x := by
    by_cases hM : M.Nonempty
    · let : Nonempty M := hM.to_subtype
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨q, rfl⟩
      obtain ⟨z, hz, dom⟩ := hc _ q.2
      have power : (∏ _ : Fin k, Real.exp c) = Real.exp ((k : ℝ) * c) := by
        rw [Real.exp_natCast_mul]
        simp
      calc
        _ ≤ Real.exp ((k : ℝ) * c) * likelihood z x := by
          unfold likelihood
          rw [← power, ← prod_mul_distrib]
          exact prod_le_prod₀ (fun _ _ => (hm _ q.2).1 _) (fun _ _ => dom _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (single_le_sum (fun v hv => nnL (hg v hv) x) hz) (Real.exp_pos _).le
    · have hem : Set.range (fun q : M => likelihood q.1 x) = ∅ := by
        ext y
        exact ⟨fun ⟨q,_⟩ => (hM ⟨q.1,q.2⟩).elim, fun he => he.elim⟩
      rw [score, hem, Real.sSup_empty]
      exact mul_nonneg (Real.exp_pos _).le (bn x)
  have bt : ∑ x, B x = (G.card : ℝ) := by
    unfold B
    rw [sum_comm]
    calc
      _ = ∑ _q ∈ G, (1 : ℝ) := sum_congr rfl fun q hq => totalL (hg _ hq)
      _ = _ := by simp
  unfold independentMass
  rw [sum_filter]
  calc
    _ ≤ ∑ x : Fin k → Ω, Real.exp ((k : ℝ) * c - W) * B x := by
      apply sum_le_sum
      intro x _
      split_ifs with e
      · change Real.exp W * likelihood p x < score M x at e
        apply le_of_mul_le_mul_left _ (Real.exp_pos W)
        rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
        exact e.le.trans (bd x)
      · exact mul_nonneg (Real.exp_pos _).le (bn x)
    _ = _ := by rw [← mul_sum, bt, mul_comm]

private theorem normalized {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {r j : ℕ}
    (d : ι → Draws j r → Ω) (bad : ι → Prop) :
    ∀ q ∈ family d bad, ProbabilityLaw q := by
  rintro _ ⟨t, _, u, hu, rfl⟩
  exact output_probability _ _ hu

/-- Finite sample error for a continuous supremum missing a protected split.  Paper `prop:tail`. -/
theorem continuous_recovery {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (R : Sides n) (s u b : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hm : 0 < m) (hb : b + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p (family d (fun t => ¬ R ⊆ T t)) b) ≤
      (budget (Fintype.card ι) j r m : ℝ) * Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) := by
  let bad := fun t => ¬ R ⊆ T t
  obtain ⟨G, hG, hn, hc⟩ := grid_envelope d bad m hm
  have gd : 0 ≤ gap s u := div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1.le))
    (by norm_num)
  have sep : ∀ q ∈ G, ProbabilityLaw q ∧ gap s u ≤ tv p q := by
    intro q hg
    have hq := normalized d bad q (hG q hg)
    refine ⟨hq, ?_⟩
    obtain ⟨t, he, v, hv, eq⟩ := hG q hg
    obtain ⟨A, hA, miss⟩ := Set.not_subset.mp he
    subst q
    exact split_separation p _ s u A _ hp hq hs hu hu1
      (hR A hA).1 (hR A hA).2 (hT t) (hQ t v hv) miss
  apply (continuous_likelihood_supremum_union_bound p _ G (gap s u) b _ hp gd
    (normalized d bad) sep hc hb).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.exp_pos _).le

private theorem either_mass {Ω : Type} [Fintype Ω] {k : ℕ} (p : Law Ω)
    (hp : ProbabilityLaw p) (E F G : Set (Fin k → Ω)) (he : E ⊆ F ∪ G) :
    independentMass p E ≤ independentMass p F + independentMass p G := by
  classical
  unfold independentMass
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h := nnL hp x
  have hfg : x ∈ E → x ∈ F ∨ x ∈ G := fun hx => he hx
  split_ifs <;> first | linarith | tauto

/-- The near-optimal consensus contains all protected splits and admits the truth into its set.  Paper `prop:consensus`. -/
theorem reliable_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u W : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hm : 0 < m) (hk : 0 < k)
    (hW : W / k + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass p (failure L T t₀ R W k) ≤
      (budget (Fintype.card ι) j r m : ℝ) *
        (Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) + Real.exp (k * scale j r m - W)) := by
  let bad := fun t => ¬ R ⊆ T t
  let E := CompetitiveSup (k := k) p (family d bad) (W / k)
  let F : Set (Fin k → Pattern n r) :=
    {x | Real.exp W * likelihood p x < score (family d (fun _ => True)) x}
  have pL : p ∈ pool L := ⟨t₀, htrue⟩
  have pA : pool L ⊆ family d (fun _ => True) := by
    rintro q ⟨t, h⟩
    exact ⟨t, trivial, hfit t q h⟩
  have lh (t : ι) (q) (hq : q ∈ L t) : ProbabilityLaw q :=
    normalized d _ q (pA ⟨t, hq⟩)
  have sub : failure L T t₀ R W k ⊆ E ∪ F := by
    intro x e
    have kpos : (0 : ℝ) < k := by exact_mod_cast hk
    have acc : Real.exp W * likelihood p x ≥ score (family d (fun _ => True)) x →
        near L W x t₀ := by
      intro h
      constructor
      · exact ⟨p,htrue⟩
      · calc
          _ ≤ Real.exp (-W) * (Real.exp W * likelihood p x) :=
            mul_le_mul_of_nonneg_left
              ((enlarge (normalized d _) x ⟨p, pL⟩ pA).trans h) (Real.exp_pos _).le
          _ = likelihood p x := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, one_mul]
          _ ≤ _ := memberL (lh _) x htrue
    rcases e with h | h
    · exact Or.inr (lt_of_not_ge (fun v => h (acc v)))
    left
    obtain ⟨A,hAR, hn⟩ := Set.not_subset.mp h
    change ¬ ∀ t, near L W x t → A ∈ T t at hn
    push Not at hn
    obtain ⟨t, hnear, hmiss⟩ := hn
    have he : L t ⊆ family d bad :=
      fun q hq => ⟨t, fun hh => hmiss (hh hAR), hfit t q hq⟩
    refine ⟨hnear.1.mono he, ?_⟩
    rw [neg_mul, mul_div_cancel₀ _ kpos.ne']
    have poolnorm : ∀ q ∈ pool L, ProbabilityLaw q := fun q hq =>
      normalized d _ q (pA hq)
    exact (mul_le_mul_of_nonneg_left (memberL poolnorm x pL)
      (Real.exp_pos (-W)).le).trans (hnear.2.trans (enlarge (normalized d _) x hnear.1 he))
  obtain ⟨G, hG, hn, hc⟩ := grid_envelope d (fun _ => True) m hm
  rw [mul_add]
  apply (either_mass p hp _ E F sub).trans
  apply add_le_add (continuous_recovery p d T R s u (W / k) m hp hs hu hu1 hR hT hQ hm hW)
  apply (upper_tail p _ G (scale j r m) W (normalized d _)
    (fun q hq => normalized d _ _ (hG q hq)) hc).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.exp_pos _).le

end ContinuousLikelihood
