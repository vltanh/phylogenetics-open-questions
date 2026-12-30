module

public import ConfidenceNetworks.Order
public import ConfidenceNetworks.Coin

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω}

/-- A finite sample with independent identically distributed rows. -/
structure Sample (μ : Measure Ω) (X : Ω → Fin n → A) : Prop where
  meas : Measurable X
  indep : iIndepFun (fun b ω => X ω b) μ
  same : ∀ b d, (μ.map fun ω => X ω b) = (μ.map fun ω => X ω d)

theorem Sample.row {X : Ω → Fin n → A} (h : Sample μ X) (b : Fin n) :
    Measurable (fun ω => X ω b) := measurable_pi_iff.mp h.meas b

theorem Sample.apply {X : Ω → Fin n → A} (h : Sample μ X) {g : A → B} (mg : Measurable g) :
    Sample μ (fun ω b => g (X ω b)) where
  meas := measurable_pi_iff.mpr fun b => mg.comp (h.row b)
  indep := h.indep.comp (fun _ => g) fun _ => mg
  same b d := by
    simpa only [Measure.map_map mg (h.row b), Measure.map_map mg (h.row d),
      Function.comp_def] using congrArg (Measure.map g) (h.same b d)

variable [IsProbabilityMeasure μ]

theorem Sample.relabel {X : Ω → Fin n → A} (h : Sample μ X) (e : Equiv.Perm (Fin n)) :
    μ.map (fun ω => X ω ∘ e) = μ.map X := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (h.row i).aemeasurable).mp h.indep
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (h.row (e i)).aemeasurable).mp
    (h.indep.precomp e.injective)
  exact h2.trans ((congrArg Measure.pi (funext fun i => h.same (e i) i)).trans h1.symm)

theorem Sample.away {x : Ω → Fin n → ℝ} (h : Sample μ x)
    (ha : ∀ i t, μ {ω | x ω i = t} = 0) : ∀ᵐ ω ∂μ, Function.Injective (x ω) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ i d, i ≠ d → x ω i ≠ x ω d := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun d => ?_
    by_cases hid : i = d
    · simp [hid]
    let E := {t : ℝ × ℝ | t.1 = t.2}
    have mE : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
    have hm : Measurable (fun ω => (x ω i, x ω d)) := (h.row i).prodMk (h.row d)
    have hm' (t : ℝ) : (μ.map fun ω => x ω d) (Prod.mk t ⁻¹' E) = 0 := by
      rw [Measure.map_apply (h.row d) (measurable_prodMk_left mE)]
      simpa only [E, Set.preimage, Set.mem_ofPred_eq, eq_comm] using ha d t
    rw [ae_iff]
    refine measure_mono_null (t := (fun ω => (x ω i, x ω d)) ⁻¹' E)
      (fun ω hω => by_contra fun hne => hω (fun _ => hne)) ?_
    rw [← Measure.map_apply hm mE, (h.indep.indepFun hid).map_prod_eq_prod_map_map
      (h.row i).aemeasurable (h.row d).aemeasurable, Measure.prod_apply mE]
    simp [hm']
  filter_upwards [h1] with ω he i d hi
  exact by_contra fun hne => he i d hne hi

theorem measurable_rank (b : Fin n) (k : ℕ) :
    MeasurableSet {x : Fin n → ℝ | rank x b < k} :=
  measurableSet_lt (measurable_count univ measurable_id (measurable_pi_apply b)) measurable_const

theorem Sample.rank_prob {x : Ω → Fin n → ℝ} (h : Sample μ x) (inj : ∀ᵐ ω ∂μ, Function.Injective (x ω))
    (b : Fin n) {k : ℕ} (hk : k ≤ n) :
    μ.real {ω | rank (x ω) b < k} = (k : ℝ) / n := by
  let E := fun d : Fin n => {ω | rank (x ω) d < k}
  have m (d) : MeasurableSet (E d) := h.meas (measurable_rank d k)
  have he (d) : μ.real (E d) = μ.real (E b) := by
    let e : Equiv.Perm (Fin n) := Equiv.swap b d
    have hm : Measurable (fun ω => x ω ∘ e) := measurable_pi_iff.mpr fun i => h.row (e i)
    have he := congrArg (fun m : Measure (Fin n → ℝ) => m {u | rank u b < k}) (h.relabel e)
    rw [Measure.map_apply hm (measurable_rank b k), Measure.map_apply h.meas (measurable_rank b k)] at he
    simpa only [E, measureReal_def, Set.preimage, Set.mem_ofPred_eq, rank_perm,
      show e b = d from Equiv.swap_apply_left _ _] using congrArg ENNReal.toReal he
  have sumE : ∑ d, μ.real (E d) = k := by
    calc
      _ = ∑ d, ∫ ω, (E d).indicator (1 : Ω → ℝ) ω ∂μ :=
          sum_congr rfl fun d _ => (integral_indicator_one (m d)).symm
      _ = ∫ _, (k : ℝ) ∂μ := by
        rw [← integral_finsetSum (f := fun d => (E d).indicator (1 : Ω → ℝ)) _ (fun d _ => (integrable_const (1 : ℝ)).indicator (m d))]
        refine integral_congr_ae ?_
        filter_upwards [inj] with ω hω
        have H := congrArg (Nat.cast : ℕ → ℝ) (rank_card (x ω) hω hk)
        simpa only [card_filter, E, Set.indicator, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Pi.one_apply, Set.mem_ofPred_eq] using H
      _ = _ := by simp
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt b.isLt)
  rw [eq_div_iff hn.ne', mul_comm]
  simpa only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using sumE

def accepts (x : Fin n → ℝ) (y : ℝ) (k : Fin (n+1)) : Prop :=
  n ≤ k.val ∨ y ≤ cut x k.val

theorem Sample.coverage {x : Ω → Fin n → ℝ} (h : Sample μ x) (hn : 0 < n)
    (ha : ∀ i t, μ {ω | x ω i = t} = 0) (hx : ∀ ω b, 0 ≤ x ω b)
    {α : ℝ} (level : 0 < α ∧ α < 1) :
    probability μ α n (fun ω k => accepts (x ω) (x ω (base hn)) k) = 1 - α := by
  apply mix_uniform hn level
  intro k
  rw [← h.rank_prob (h.away ha) (base hn) (Nat.le_of_lt_succ k.isLt)]
  apply measureReal_congr
  have hp : ∀ᵐ ω ∂μ, 0 < x ω (base hn) := by
    rw [ae_iff]
    exact measure_mono_null (fun ω hω => le_antisymm (le_of_not_gt hω) (hx ω _)) (ha _ _)
  filter_upwards [hp] with ω hw
  rcases lt_or_ge k.val n with hl | hl
  · simp only [accepts, hl.not_ge, false_or, cut_rank (x ω) hn hw hl]
  · exact iff_of_true (Or.inl hl) ((rank_lt _ _).trans_le hl)

theorem uniform_rank (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → Fin n → ℝ)
    (m : Measurable x) (ind : iIndepFun (fun i ω => x ω i) P)
    (same : ∀ i d, (P.map fun ω => x ω i) = (P.map fun ω => x ω d))
    (positive : 0 < n) (ha : ∀ i t, P {ω | x ω i = t} = 0)
    (nonneg : ∀ ω i, 0 ≤ x ω i) (α : ℝ) (level : 0 < α ∧ α < 1) :
    probability P α n (fun ω k => n ≤ k.val ∨ x ω (base positive) ≤ cut (x ω) k.val) = 1 - α := by
  exact (show Sample P x from ⟨m, ind, same⟩).coverage positive ha nonneg level

end ConfidenceNetworks
