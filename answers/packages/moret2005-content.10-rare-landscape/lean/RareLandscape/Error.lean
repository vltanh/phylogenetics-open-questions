module

public import RareLandscape.Series
public import RareLandscape.Power

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S I : Type*} [Fintype S] [DecidableEq S] {l : Filter I}
variable {ε f g a b : I → ℝ} {m n : ℕ}

lemma transition_remainder (Q : Matrix S S ℝ) (g h : S) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      |Transition Q t g h - ∑ i ∈ range n, t ^ i * ((Q ^ i) g h / i.factorial)| ≤
        C * |t| ^ n := by
  let c (k : ℕ) := (Q ^ k) g h / k.factorial
  have hc : Summable c := by simpa [c] using (transition_sum Q g h 1).summable
  refine ⟨∑' i, |c (i+n)|, fun t ht => ?_⟩
  have hh := transition_sum Q g h t
  rw [← hh.tsum_eq, ← hh.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hh' := (summable_nat_add_iff n).mpr hh.summable
  have hc' := ((summable_nat_add_iff n).mpr hc).abs
  rw [← Real.norm_eq_abs, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hh'.norm).trans
    (hh'.norm.tsum_le_tsum ?_ (hc'.mul_right _))
  intro i
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) ht (by omega))
    (abs_nonneg _)

abbrev Err (l : Filter I) (ε : I → ℝ) (n : ℕ) (f : I → ℝ) :=
  f =O[l] fun i => ε i ^ n
abbrev Bnd (l : Filter I) (f : I → ℝ) := f =O[l] fun _ => (1:ℝ)

lemma bnd_const (l : Filter I) (r : ℝ) : Bnd l (fun _ => r) :=
  isBigO_const_const r one_ne_zero l

lemma bnd_mul (hf : Bnd l f) (hg : Bnd l g) : Bnd l (fun i => f i * g i) := by
  simpa using hf.mul hg

lemma err_mul (hf : Err l ε m f) (hg : Err l ε n g) :
    Err l ε (m+n) (fun i => f i * g i) := by
  simpa only [Err, pow_add] using hf.mul hg

lemma err_bnd_mul (hf : Err l ε m f) (hg : Bnd l g) :
    Err l ε m (fun i => f i * g i) := by
  simpa using hf.mul hg

lemma bnd_err_mul (hf : Bnd l f) (hg : Err l ε m g) :
    Err l ε m (fun i => f i * g i) := by
  simpa using hf.mul hg

lemma err_mono (he : Tendsto ε l (𝓝 0)) (hm : m ≤ n) (hf : Err l ε n f) :
    Err l ε m f := by
  apply hf.trans
  refine IsBigO.of_bound 1 ?_
  filter_upwards [he.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))] with i hi
  simp only [norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) hi.le hm

lemma err_sum {α : Type*} (s : Finset α) (r : α → I → ℝ)
    (hr : ∀ j ∈ s, Err l ε n (r j)) :
    Err l ε n (fun i => ∑ j ∈ s, r j i) := by
  exact (IsBigO.sum (A := r) hr).congr_left fun i => Finset.sum_apply _ _ _

lemma transition_err (Q : Matrix S S ℝ) (g h : S) (n : ℕ)
    (he : Tendsto ε l (𝓝 0)) (hb : Bnd l b) :
    Err l ε n (fun i => Transition Q (ε i * b i) g h -
      ∑ k ∈ range n, (ε i * b i)^k * ((Q ^ k) g h / k.factorial)) := by
  obtain ⟨C,hC⟩ := transition_remainder Q g h n
  have hb' : (fun i => ε i * b i) =O[l] ε := by simpa using (isBigO_refl ε l).mul hb
  refine IsBigO.trans (IsBigO.of_bound C ?_) (hb'.pow n)
  filter_upwards [(hb'.trans_tendsto he).norm.eventually (gt_mem_nhds
    (by simp : ‖(0:ℝ)‖ < 1))] with i hi
  simpa [Real.norm_eq_abs] using hC (ε i * b i) hi.le

structure Lead (l : Filter I) (ε : I → ℝ) (m : ℕ) (f a : I → ℝ) : Prop where
  bounded : Bnd l a
  rem : Err l ε (m+1) (fun i => f i - ε i ^ m * a i)

lemma Lead.bound (hf : Lead l ε m f a) (he : Tendsto ε l (𝓝 0)) : Err l ε m f := by
  have h₀ : Err l ε m (fun i => ε i ^ m * a i) :=
    err_bnd_mul (isBigO_refl _ _) hf.bounded
  exact ((err_mono he m.le_succ hf.rem).add h₀).congr_left fun i => by ring

lemma Lead.mul (hf : Lead l ε m f a) (hg : Lead l ε n g b)
    (he : Tendsto ε l (𝓝 0)) : Lead l ε (m+n) (fun i => f i * g i) (fun i => a i * b i) := by
  refine ⟨bnd_mul hf.bounded hg.bounded, ?_⟩
  have h₀ : Err l ε m (fun i => ε i ^ m * a i) :=
    err_bnd_mul (isBigO_refl _ _) hf.bounded
  have h₁ := err_mul hf.rem (hg.bound he)
  rw [show m+1+n = m+n+1 by omega] at h₁
  have h₂ := err_mul h₀ hg.rem
  rw [← Nat.add_assoc] at h₂
  exact (h₁.add h₂).congr_left fun i => by rw [pow_add]; ring

lemma lead_const (l : Filter I) (ε : I → ℝ) (c : ℝ) :
    Lead l ε 0 (fun _ => c) (fun _ => c) :=
  ⟨bnd_const l c, (isBigO_zero _ _).congr_left fun i => by simp⟩

lemma lead_prod {α : Type*} (s : Finset α) (f a : α → I → ℝ) (m : α → ℕ)
    (he : Tendsto ε l (𝓝 0)) (hr : ∀ j ∈ s, Lead l ε (m j) (f j) (a j)) :
    Lead l ε (∑ j ∈ s, m j) (fun i => ∏ j ∈ s, f j i) (fun i => ∏ j ∈ s, a j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lead_const l ε 1
  | @insert j s hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact (hr j (mem_insert_self ..)).mul (ih fun k hk => hr k (mem_insert_of_mem hk)) he

lemma transition_lead {X V : Type*} [DecidableEq V] (P : Truth S X V) (F : Fit S P.pi)
    (g h : S) (he : Tendsto ε l (𝓝 0)) (hb : Bnd l b) :
    Lead l ε (JumpDistance F.Q g h)
      (fun i => Transition F.Q (ε i * b i) g h)
      (fun i => JumpCoefficient F.Q g h * (b i ^ JumpDistance F.Q g h)) := by
  refine ⟨?_, (transition_err F.Q g h (JumpDistance F.Q g h+1) he hb).congr_left ?_⟩
  · simpa using (hb.pow (JumpDistance F.Q g h)).const_mul_left (JumpCoefficient F.Q g h)
  · intro i
    rw [sum_range_succ]
    have hz : (∑ k ∈ range (JumpDistance F.Q g h), (ε i*b i)^k *
        ((F.Q^k) g h / k.factorial)) = 0 := sum_eq_zero fun k hk => by
      rw [power_below P F g h k (mem_range.mp hk), zero_div, mul_zero]
    rw [hz, zero_add, mul_pow]
    simp only [JumpCoefficient]
    ring

end RareLandscapeProof
