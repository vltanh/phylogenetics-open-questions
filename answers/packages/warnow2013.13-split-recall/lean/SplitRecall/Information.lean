module

public import SplitRecall.Divergence

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}

variable {T U : A → B → ℝ} {eta : ℝ}


noncomputable def info (pi : A → ℝ) (T : A → B → ℝ) :=
  avg pi (fun x => relEntropy (T x) (mix pi T))

noncomputable def posterior (pi : A → ℝ) (T : A → B → ℝ) (z : B) (x : A) :=
  pi x * T x z / mix pi T z

noncomputable def step (P : A → A → ℝ) (T : A → B → ℝ) (x : A) := mix (P x) T

theorem step_valid (hP : stationary pi P) (h : ∀ x, validLaw (T x)) :
    ∀ x, validLaw (step P T x) := fun x => mix_valid (hP.1 x) h

omit [Fintype B] in
theorem mix_stationary (hP : stationary pi P) (T : A → B → ℝ) :
    mix pi (step P T) = mix pi T := by
  ext z
  simp only [mix,step,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,hP.2.2.2]

theorem info_le (hP : stationary pi P) (h : ∀ x, validLaw (T x))
    {Q : B → ℝ} (hq : validLaw Q) (s : ∀ x, supportedBy (T x) Q) :
    info pi T ≤ avg pi (fun x => relEntropy (T x) Q) := by
  have hp := hP.2.1
  have hs := support_stationary hP h
  have z : supportedBy (mix pi T) Q := by
    have k : mix pi (fun _ => Q) = Q := by
      ext b; exact avg_const hp (Q b)
    have u := support_mix (K := T) (L := fun _ => Q) hp h (fun _ => hq) s
    rwa [k] at u
  let f (y : B) := log (mix pi T y / Q y)
  have e (x : A) :
      relEntropy (T x) Q = relEntropy (T x) (mix pi T) + avg (T x) f := by
    rw [relEntropy,relEntropy,avg,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro y _
    rcases ((h x).1 y).eq_or_lt with k|p
    · simp [← k]
    have a := s x y p
    have b := hs x y p
    unfold f
    rw [log_div p.ne' a.ne',log_div p.ne' b.ne',log_div b.ne' a.ne']
    ring
  simp_rw [e]
  rw [avg_add,← avg_mix]
  exact le_add_of_nonneg_right (kl_nonneg (mix_valid hp h) hq z)

theorem posterior_valid (hp : validLaw pi) (h : ∀ x, validLaw (T x))
    {z : B} (hz : 0 < mix pi T z) : validLaw (posterior pi T z) := by
  refine ⟨fun x => div_nonneg (mul_nonneg (hp.1 x) ((h x).1 z)) hz.le,?_⟩
  unfold posterior
  rw [← sum_div]
  exact div_self hz.ne'

theorem info_reverse (hP : stationary pi P) (h : ∀ x, validLaw (T x)) :
    info pi T = avg (mix pi T) (fun z => relEntropy (posterior pi T z) pi) := by
  simp only [info,avg,relEntropy,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  have a := hP.2.2.1 x
  rcases ((h x).1 z).eq_or_lt with e|b
  · simp [posterior,← e]
  have m := support_stationary hP h x z b
  unfold posterior
  have eq : pi x * T x z / mix pi T z / pi x = T x z / mix pi T z := by
    field_simp
  rw [eq,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ m.ne']

omit [Fintype B] in
theorem posterior_step (hP : stationary pi P) (T : A → B → ℝ) (z : B) : posterior pi (step P T) z =
      fun y => ∑ x, posterior pi T z x * reversal pi P x y := by
    ext y
    rw [posterior,mix_stationary hP,step,mix,mul_sum,sum_div]
    refine sum_congr rfl ?_
    intro x _
    have a := hP.2.2.1 x
    unfold posterior reversal
    rw [div_mul_div_comm]
    field_simp

theorem step_info (hP : stationary pi P) (h : ∀ x, validLaw (T x))
    (contract : contractsEntropy pi P eta) :
    info pi (step P T) ≤ eta * info pi T := by
  rw [info_reverse hP (step_valid hP h),info_reverse hP h,mix_stationary hP,← avg_mul]
  refine sum_le_sum ?_
  intro z _
  rcases ((mix_valid hP.2.1 h).1 z).eq_or_lt with e|a
  · rw [← e,zero_mul,zero_mul]
  dsimp only
  rw [posterior_step hP]
  exact mul_le_mul_of_nonneg_left (contract _ (posterior_valid hP.2.1 h a)) a.le

theorem info_step_le (hP : stationary pi P) (h : ∀ x, validLaw (T x)) :
    info pi (step P T) ≤ info pi T := by
  unfold info
  rw [mix_stationary hP]
  let f (i : A) := relEntropy (T i) (mix pi T)
  have k : avg pi (fun x => avg (P x) f) = avg pi f := by
    simp only [avg,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,hP.2.2.2]
  refine le_trans ?_ k.le
  apply avg_le hP.2.1
  intro x
  have c : mix (P x) (fun _ => mix pi T) = mix pi T := by
    ext z; exact avg_const (hP.1 x) _
  have s := kl_mix (K := T) (L := fun _ => mix pi T) (hP.1 x) h
    (fun _ => mix_valid hP.2.1 h) (support_stationary hP h)
  rwa [c] at s

end SplitRecall
