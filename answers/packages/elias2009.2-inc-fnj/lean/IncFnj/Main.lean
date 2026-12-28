import IncFnj.Defs

namespace IncFnj

open Finset

theorem clique_fits {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q f : ℝ} {a : Clade n}
    (hgood : Good trueD obs q f) (hclique : Clique obs q a) :
    Fits trueD obs f a := by
  intro x hx y hy hxy
  exact hgood x y hxy (Or.inr (hclique x hx y hy hxy))

theorem clique_square_bound {n : ℕ} (groups : Finset (Clade n))
    (hpartition : IsPartition groups) :
    (∑ a ∈ groups, a.card ^ 2) ≤ n ^ 2 := by
  have total : ∑ a ∈ groups, a.card = n := by
    rw [← card_biUnion hpartition.2]
    change (groups.biUnion id).card = n
    rw [hpartition.1, card_univ, Fintype.card_fin]
  calc
    (∑ a ∈ groups, a.card ^ 2) ≤ ∑ a ∈ groups, n * a.card := by
      apply sum_le_sum
      intro a _
      have size : a.card ≤ n := by simpa using card_le_univ a
      simpa only [pow_two] using Nat.mul_le_mul_right a.card size
    _ = n ^ 2 := by rw [← mul_sum, total, pow_two]

theorem unrestricted_clique_recovery {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (obs : Observed n) (q0 f : ℝ)
    (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD obs q0 f)
    (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0)
    (hgood : Good trueD obs (8 * q0) f)
    (hcliques : ∀ a ∈ groups, Clique obs (8 * q0) a) :
    assemble solver obs q0 groups = target := by
  apply hsolver.incRecovery groups _ hpartition hthreshold hgood
  intro a ha
  exact hsolver.fnjRadius a (clique_fits hgood (hcliques a ha))

theorem smaller_threshold {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q r f : ℝ} (hqr : q ≤ r) (hgood : Good trueD obs r f) :
    Good trueD obs q f := by
  intro a b hab short
  apply hgood a b hab
  rcases short with d | ⟨z, hz, short⟩
  · exact Or.inl (d.trans hqr)
  · exact Or.inr ⟨z, hz, short.trans hqr⟩

/-- Projecting a connected low-length graph to nearby labelled leaves preserves threshold connectivity. -/
theorem projected_threshold_connected {V : Type} {n : ℕ} (dist : V → V → ℝ)
    (adj : V → V → Prop) (leaf : Fin n → V) (project : V → Fin n) (radius g : ℝ)
    (connected : ∀ u v, Relation.ReflTransGen adj u v)
    (projectsLeaf : ∀ x, project (leaf x) = x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (close : ∀ v, dist (leaf (project v)) v ≤ radius ∧ dist v (leaf (project v)) ≤ radius)
    (edgeLen : ∀ u v, adj u v → dist u v ≤ g) :
    ∀ a b, Relation.ReflTransGen (fun i j => dist (leaf i) (leaf j) ≤ 2 * radius + g) a b := by
  let near := fun i j => dist (leaf i) (leaf j) ≤ 2 * radius + g
  have mapped {u v : V} (path : Relation.ReflTransGen adj u v) :
      Relation.ReflTransGen near (project u) (project v) := by
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | @tail e v _ uv ih =>
      apply ih.tail
      have step := triangle (leaf (project e)) e (leaf (project v))
      have second := triangle e v (leaf (project v))
      unfold near
      linarith [(close e).1, (close v).2, edgeLen e v uv]
  intro a b
  simpa only [projectsLeaf] using mapped (connected (leaf a) (leaf b))

/-- The good-distance event transfers true short paths to the estimated threshold graph. -/
theorem estimated_threshold_connected {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {w r f : ℝ} (wr : w ≤ r) (good : Good trueD obs r f)
    (connected : ∀ a b, Relation.ReflTransGen (fun x y => trueD x y ≤ w) a b) :
    ∀ a b, Relation.ReflTransGen (Short obs (w + f / 2)) a b := by
  have transfer {x y : Fin n} (path : Relation.ReflTransGen (fun x y => trueD x y ≤ w) x y) :
      Relation.ReflTransGen (Short obs (w + f / 2)) x y := by
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases eq : u = v
      · exact eq ▸ ih
      · obtain ⟨z, hz, err⟩ := good u v eq (Or.inl (huv.trans wr))
        exact ih.tail ⟨z, hz, by linarith [(abs_lt.mp err).1]⟩
  exact fun a b => transfer (connected a b)

theorem jc_pair_error (D s r f : ℝ) (hf : 0 < f)
    (hcorrelation : |JCDecay D - s| < JCMargin r f)
    (hshort : D ≤ r ∨ ∃ z : ℝ, JCDistance s = some z ∧ z ≤ r) :
    ∃ z : ℝ, JCDistance s = some z ∧ |D - z| < f / 2 := by
  let u := JCDecay D
  let v := JCDecay r
  let k := Real.exp (-2 * f / 3)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have hk : 0 < k := Real.exp_pos _
  have hk1 : k < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have high : v ≤ max u s := by
    rcases hshort with hD | ⟨z, hz, hzr⟩
    · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_max_left u s)
    · have hs : 0 < s := by
        by_contra h
        simp [JCDistance, h] at hz
      have eq : z = -(3 : ℝ) / 4 * Real.log s := by simpa [JCDistance, hs] using hz.symm
      have logs : -4 * r / 3 ≤ Real.log s := by linarith
      exact (Real.exp_le_exp.mpr logs).trans_eq (Real.exp_log hs) |>.trans (le_max_right u s)
  have gap : max u s - min u s = |u - s| := by
    rcases le_total u s with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  have margin := mul_le_mul_of_nonneg_right high (sub_nonneg.mpr hk1.le)
  have mre : |u - s| < v * (1-k) := hcorrelation
  have cmp : k * max u s < min u s := by nlinarith
  have highPos : 0 < max u s := hu.trans_le (le_max_left _ _)
  have lowPos : 0 < min u s := (mul_pos hk highPos).trans cmp
  have hs : 0 < s := lowPos.trans_le (min_le_right _ _)
  have logs := Real.log_lt_log (mul_pos hk highPos) cmp
  rw [Real.log_mul hk.ne' highPos.ne'] at logs
  have hkLog : Real.log k = -2 * f / 3 := Real.log_exp _
  have huLog : Real.log u = -4 * D / 3 := Real.log_exp _
  refine ⟨-(3 : ℝ) / 4 * Real.log s, by simp [JCDistance, hs], abs_lt.mpr ⟨?_, ?_⟩⟩
  · rcases le_total u s with h | h
    · have le := Real.log_le_log hu h
      linarith
    · rw [max_eq_left h, min_eq_right h, hkLog, huLog] at logs
      linarith
  · rcases le_total u s with h | h
    · rw [max_eq_right h, min_eq_left h, hkLog, huLog] at logs
      linarith
    · have le := Real.log_le_log hs h
      linarith

theorem jc_budget_tail (n m : ℕ) (r f delta : ℝ) (hn : 3 ≤ n)
    (hf : 0 < f) (hd0 : 0 < delta) (_hd1 : delta < 1)
    (hsample : JCBudget n r f delta ≤ (m : ℝ)) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8) ≤ delta := by
  let N := (n : ℝ) * ((n - 1 : ℕ) : ℝ)
  let b := 1 - Real.exp (-2 * f / 3)
  let c := 9 * JCMargin r f ^ 2 / 8
  have hb : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have eta : 0 < JCMargin r f := mul_pos (Real.exp_pos _) hb
  have hc : 0 < c := by dsimp [c]; positivity
  have hN : 0 < N := by
    dsimp [N]
    exact mul_pos (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show 0 < n - 1 by omega))
  have cancels : Real.exp (8 * r / 3) * Real.exp (-4 * r / 3) ^ 2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    have zero : 8 * r / 3 + (-4 * r / 3 + -4 * r / 3) = 0 := by ring
    rw [zero, Real.exp_zero]
  have coeff : (8 * Real.exp (8 * r / 3) / (9 * b ^ 2)) * c = 1 := by
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb.ne'
    change (8 * Real.exp (8 * r / 3) / (9 * b ^ 2)) *
      (9 * (Real.exp (-4 * r / 3) * b) ^ 2 / 8) = 1
    rw [mul_pow]
    calc
      _ = (Real.exp (8 * r / 3) * Real.exp (-4 * r / 3) ^ 2) * (b ^ 2 / b ^ 2) := by
        field_simp
      _ = 1 := by rw [cancels, div_self hb2, mul_one]
  have budget : JCBudget n r f delta * c = Real.log (N / delta) := by
    change (8 * Real.exp (8 * r / 3) / (9 * b ^ 2) * Real.log (N / delta)) * c = _
    rw [mul_right_comm, coeff, one_mul]
  have compare := mul_le_mul_of_nonneg_right hsample hc.le
  rw [budget] at compare
  have neg : -((m : ℝ) * c) ≤ -Real.log (N / delta) := by linarith
  have bound := Real.exp_le_exp.mpr neg
  rw [Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos hN hd0)] at bound
  change N * Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8) ≤ delta
  have exponents : -(9 : ℝ) * m * JCMargin r f ^ 2 / 8 = -((m : ℝ) * c) := by dsimp [c]; ring
  rw [exponents, Real.exp_neg]
  calc
    _ ≤ N * (N / delta)⁻¹ := mul_le_mul_of_nonneg_left bound hN.le
    _ = delta := by field_simp

theorem recovery_on_jc_correlation_event {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (corr : Metric n)
    (q0 r f : ℝ) (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD
      (fun a b => JCDistance (corr a b)) q0 f)
    (hf : 0 < f) (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0) (hr : 8 * q0 ≤ r)
    (hcliques : ∀ a ∈ groups, Clique (fun x y => JCDistance (corr x y)) (8 * q0) a)
    (hcorrelation : ∀ a b : Fin n, a ≠ b → |JCDecay (trueD a b) - corr a b| < JCMargin r f) :
    assemble solver (fun a b => JCDistance (corr a b)) q0 groups = target := by
  apply unrestricted_clique_recovery solver target trueD _ q0 f groups hsolver hpartition hthreshold _ hcliques
  apply smaller_threshold hr
  intro a b hab short
  exact jc_pair_error (trueD a b) (corr a b) r f hf (hcorrelation a b hab) short

end IncFnj
