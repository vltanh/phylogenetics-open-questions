module

public import RareLandscape.Maximum

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {I : Type*} {l : Filter I} {ε β f q a b : I → ℝ} {x y t : ℝ}
open Real

structure Ray (l : Filter I) (ε : I → ℝ) : Prop where
  lim : Tendsto ε l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < ε i

lemma rightRay : Ray RightZero id := ⟨right_tends,right_pos⟩

lemma mul_log_tendsto (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => ε i * log (ε i)) l (𝓝 0) := by
  simpa [Function.comp_def] using (continuous_mul_log.tendsto 0).comp he

lemma Lin.tends (h : Lin l ε f x a) (he : Ray l ε) : Tendsto f l (𝓝 x) := by
  have h₁ := (h.shift he.lim).trans_tendsto (by simpa using he.lim)
  simpa using h₁.add (tendsto_const_nhds (x := x))

lemma leading_limit {m : ℕ} (h : Lead l ε m f a) (he : Ray l ε)
    (ha : Tendsto a l (𝓝 y)) : Tendsto (fun i => f i / ε i ^ m) l (𝓝 y) := by
  obtain ⟨C,_,hC⟩ := err_bound he.pos h.rem
  have hu : (fun i => f i / ε i ^ m - a i) =O[l] ε := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hC,he.pos] with i hi hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
      div_sub' (pow_ne_zero _ hp.ne'),abs_div,abs_of_pos (pow_pos hp _),
      div_le_iff₀ (pow_pos hp _)]
    rw [pow_succ] at hi
    linarith
  simpa using (hu.trans_tendsto he.lim).add ha

lemma lin_slope (h : Lin l ε f x a) (he : Ray l ε) (ha : Tendsto a l (𝓝 y)) :
    Tendsto (fun i => (f i-x) / ε i) l (𝓝 y) := by
  have hL : Lead l ε 1 (fun i => f i - x) a := ⟨h.bounded,by simpa using h.rem⟩
  simpa using leading_limit hL he ha

lemma log_slope (h : Lin l ε f x a) (he : Ray l ε) (ha : Tendsto a l (𝓝 y))
    (hx : 0 < x) :
    Tendsto (fun i => (log (f i) - log x) / ε i) l (𝓝 (y * x⁻¹)) := by
  have h₁ : (fun i => f i - x) =O[l] ε := by simpa [Err] using h.shift he.lim
  have h₂ := (hasDerivAt_log hx.ne').isLittleO.comp_tendsto (h.tends he)
  have h₃ := (h₂.trans_isBigO h₁).tendsto_div_nhds_zero
  convert h₃.add ((lin_slope h he ha).mul_const x⁻¹) using 2
  · simp only [Function.comp_def,smul_eq_mul]; ring
  · rw [zero_add]

lemma constant_term (h : Lin l ε f x a) (g : Lin l β q x b)
    (he : Ray l ε) (hb : Ray l β)
    (ha : Tendsto a l (𝓝 y)) (hg : Tendsto b l (𝓝 t)) (hx : 0 < x)
    {r : ℝ} (hr : Tendsto (fun i => ε i / β i) l (𝓝 r)) :
    Tendsto (fun i => (f i * log (q i) - x * log x) / β i) l
      (𝓝 (r * (y * log x) + t)) := by
  have hh := (((hr.mul (lin_slope h he ha)).mul_const (log x))).add
    ((h.tends he).mul (log_slope g hb hg hx))
  rw [show r * y * log x + x * (t*x⁻¹) = r * (y*log x) + t by field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [he.pos,hb.pos] with i hi hi'
  field_simp
  ring

lemma rare_term {w r u : ℝ} (k : ℕ) (h : Lin l ε f 0 (fun _ => w))
    (he : Ray l ε) (hb : Ray l β)
    (hr : Tendsto (fun i => ε i / β i) l (𝓝 r)) (hr' : r * log r = 0)
    (hq : Tendsto q l (𝓝 u)) (hu : 0 < u) :
    Tendsto (fun i => (f i * log (β i ^ k * q i) - ε i * (w*k) * log (ε i)) / β i)
      l (𝓝 (r * (w * log u))) := by
  have hf : Tendsto (fun i => f i / ε i) l (𝓝 w) := by
    simpa using lin_slope h he tendsto_const_nhds
  have h₀ : Bnd l (fun i => (f i - ε i*w) / (ε i)^2) := by
    obtain ⟨C,_,hC⟩ := err_bound he.pos h.rem
    refine IsBigO.of_bound C ?_
    filter_upwards [hC,he.pos] with i hi hp
    rw [norm_one,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _),
      div_le_iff₀ (pow_pos hp _)]
    simpa using hi
  have h₁ : Tendsto (fun i => ((f i - ε i*w) / (ε i)^2) * (ε i*log (ε i))) l (𝓝 0) :=
    (bnd_err_mul (m := 1) (ε := fun i => ε i*log (ε i)) h₀ (by
      simpa [Err] using isBigO_refl (fun i => ε i*log (ε i)) l)).trans_tendsto
        (by simpa using mul_log_tendsto he.lim)
  have h₂ : Tendsto (fun i => (ε i / β i) * log (ε i / β i)) l (𝓝 0) := by
    simpa [Function.comp_def,hr'] using (continuous_mul_log.tendsto r).comp hr
  have hh := ((h₁.mul hr).mul_const (k:ℝ)).add
    (hf.mul ((hr.mul (hq.log hu.ne')).sub (h₂.mul_const (k:ℝ))))
  rw [show 0*r*k + w*(r*log u - 0*k) = r * (w * log u) by ring] at hh
  refine hh.congr' ?_
  filter_upwards [he.pos,hb.pos,hq.eventually (lt_mem_nhds hu)] with i hi hi' hi''
  rw [log_div hi.ne' hi'.ne', log_mul (pow_ne_zero k hi'.ne') hi''.ne', log_pow]
  field_simp
  ring

end RareLandscapeProof
