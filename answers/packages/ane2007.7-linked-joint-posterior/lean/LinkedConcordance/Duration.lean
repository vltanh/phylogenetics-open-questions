module

public import LinkedConcordance.Resolvent
public import LinkedConcordance.Uniformization

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
  {p : Matrix V V ℝ}

lemma weight_mass (d : Duration) : (∀ a, 0 ≤ d.weight a) ∧ HasSum d.weight 1 := by
  cases d with
  | fixed x hx =>
    exact ⟨fun a => by unfold Duration.weight poissonTerm; positivity, poisson_mass x⟩
  | geometric q hq hlt =>
    have h := (hasSum_geometric_of_lt_one hq hlt).mul_left (1 - q)
    rw [mul_inv_cancel₀ (sub_pos.mpr hlt).ne'] at h
    exact ⟨fun a => mul_nonneg (sub_nonneg.mpr hlt.le) (pow_nonneg hq a), h⟩

lemma scale_transient (hp : substochastic p) (q : ℝ) (hq : 0 ≤ q) (hlt : q < 1) :
    substochastic (q • p) ∧ Transient (q • p) := by
  have row (i : V) : ∑ j, (q • p) i j ≤ q := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_of_le_one_right hq (hp.2 i)
  exact ⟨⟨fun i j => mul_nonneg hq (hp.1 i j), fun i => (row i).trans hlt.le⟩,
    ⟨1, q, hlt, by rw [pow_one]; exact row⟩⟩

/-- `thm:duration` A fixed or geometric duration acts by its mixture of step powers. -/
theorem duration_action (d : Duration) (hp : substochastic p) (g : V → ℝ) (i : V) :
    HasSum (fun a : ℕ => d.weight a * (p ^ a).mulVec g i) (d.action p g i) := by
  cases d with
  | fixed x hx =>
    have h (u v : V) :
        HasSum (fun a : ℕ => poissonTerm x a * (p ^ a) u v) (epochEntry (p - 1) x u v) := by
      have he := uniformization (p - 1) x 1 zero_lt_one u v
      rw [one_mul, inv_one, one_smul, add_comm 1, sub_add_cancel] at he
      exact he
    exact mixed_apply (b := Matrix.of (epochEntry (p - 1) x)) h g i
  | geometric q hq hlt =>
    let w := (Duration.geometric q hq hlt).weight
    let f (u : V) (a : ℕ) := w a * (p ^ a).mulVec g u
    let z (u : V) := ∑' a, f u a
    have hs (u : V) : HasSum (f u) (z u) := by
      obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ
        (fun v => |g v|) ⟨u, Finset.mem_univ _⟩
      have hw := weight_mass (.geometric q hq hlt)
      refine Summable.hasSum (Summable.of_norm_bounded (hw.2.mul_right |g v|).summable ?_)
      intro a
      rw [Real.norm_eq_abs, show f u a = _ from rfl, abs_mul, abs_of_nonneg (hw.1 a)]
      exact mul_le_mul_of_nonneg_left (substochastic_vec (substochastic_pow hp a) _
        (fun j => hv j (Finset.mem_univ _)) u) (hw.1 a)
    have ht := scale_transient hp q hq hlt
    have sol : solve (q • p) (fun u => (1 - q) * g u) = z := by
      refine solve_eq ht.1 ht.2 _ _ (fun u => ?_)
      have tail : HasSum (fun a => f u (a + 1)) (∑ j, (q • p) u j * z j) := by
        refine (hasSum_sum (s := Finset.univ)
          (f := fun j a => (q • p) u j * f j a)
          (fun j _ => (hs j).mul_left ((q • p) u j))).congr_fun (fun a => ?_)
        dsimp [f, w, Duration.weight]
        rw [pow_succ' p, ← Matrix.mulVec_mulVec, pow_succ q]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring_nf
      have e := ((hasSum_nat_add_iff' 1).mpr (hs u)).unique tail
      simpa [f, w, Duration.weight, add_comm] using sub_eq_iff_eq_add.mp e
    rw [Duration.action, sol]
    exact hs i

lemma action_nonneg (d : Duration) (hp : substochastic p)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) (i : V) : 0 ≤ d.action p g i := by
  exact HasSum.nonneg (fun a => mul_nonneg ((weight_mass d).1 a)
    (Finset.sum_nonneg fun j _ => mul_nonneg ((substochastic_pow hp a).1 i j) (hg j)))
    (duration_action d hp g i)

lemma action_zero (d : Duration) (hp : substochastic p) : d.action p 0 = 0 := by
  funext i
  have hs := duration_action d hp 0 i
  simpa using hs.tsum_eq.symm

lemma mask_power (c : Chain V n k) (a : Mask n k) (g : Distribution V n k) (j : ℕ) :
    transform ((c.full ^ j).mulVec g) a = (c.spectral a ^ j).mulVec (transform g a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ' (c.spectral a), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      transform_step, ih]

/-- `prop:epochs` The marginal transform commutes with the epoch calculation. -/
theorem epoch_transform (e : Epoch V n k) (f : Distribution V n k) (a : Mask n k) :
    transform (e.run f) a = e.runMask a (transform f a) := by
  funext u
  let g : Distribution V n k := fun z => f (e.relabel z.1, z.2)
  have h := hasSum_sum (s := Finset.univ)
    (f := fun y j => e.duration.weight j * (e.chain.full ^ j).mulVec g (u, y) * character a y)
    fun y _ => (duration_action e.duration e.chain.full_sub g (u, y)).mul_right (character a y)
  apply h.unique
  refine (duration_action e.duration (e.chain.spectral_sub a) (transform g a) u).congr_fun ?_
  intro j
  rw [← mask_power]
  simp only [transform, Finset.mul_sum, mul_assoc]

/-- `prop:epochs` Deterministic relabelling and a random event count preserve unit mass. -/
theorem epoch_mass {H : Type*} [Fintype H] (e : Epoch V n k)
    (f : H → Distribution V n k) (h : ∀ u, ∑ l, ∑ y, f l (u, y) = 1) (i : V) :
    ∑ l, ∑ y, e.run (f l) (i, y) = 1 := by
  let a : Mask n k := fun _ => ∅
  let p := e.chain.spectral a
  let g (l : H) (u : V) := transform (f l) a (e.relabel u)
  have he (l : H) : ∑ y, e.run (f l) (i, y) = e.duration.action p (g l) i := by
    simpa [g, p, Epoch.runMask, a, transform, character] using congrFun (epoch_transform e (f l) a) i
  have hm (j : ℕ) (u : V) : ∑ l, (p ^ j).mulVec (g l) u = 1 := by
    induction j generalizing u with
    | zero =>
      rw [pow_zero]
      simpa [g, a, transform, character] using h (e.relabel u)
    | succ j ih =>
      rw [pow_succ']
      simp only [← Matrix.mulVec_mulVec]
      change ∑ l, ∑ v, p u v * (p ^ j).mulVec (g l) v = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ih, mul_one, p, a, transform_zero]
      exact e.mass u
  simp only [he]
  apply (hasSum_sum (s := Finset.univ)
    (f := fun l j => e.duration.weight j * (p ^ j).mulVec (g l) i) fun l _ =>
      duration_action e.duration (e.chain.spectral_sub a) (g l) i).unique
  exact (weight_mass _).2.congr_fun (fun j => by rw [← Finset.mul_sum, hm, mul_one])

end LinkedConcordance
