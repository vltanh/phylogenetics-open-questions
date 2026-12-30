module

public import MixedTopology.Pulse
public import MixedTopology.Sampling

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem ratio (d q : ℝ) :
    amplitude d q 2 = amplitude d q 1 * (1+q) := by
  unfold amplitude
  ring

theorem parameters (d e q r : ℝ) (hd : d ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (a : amplitude d q 1 = amplitude e r 1)
    (b : amplitude d q 2 = amplitude e r 2) : q = r ∧ d = e := by
  have hp := amplitude_positive d q 1 hd hq hq' (by decide)
  rw [ratio,ratio,← a] at b
  have c := add_left_cancel (mul_left_cancel₀ hp.ne' b)
  subst r
  simp only [amplitude, pow_one] at a
  have h := mul_right_cancel₀ (by linarith : (1:ℝ)-q ≠ 0) a
  exact ⟨rfl,by linarith⟩

theorem recover_topology {I : Type*} {d e q r : ℝ} {T U : I → Bool} {m l : I → ℕ}
    (hd : d ≤ 1) (he : e ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (a : profile d q T m = profile e r U l) : T = U := by
  funext i
  have e₁ : 0 < profile d q T m i ↔ T i = true :=
    orientation d q _ _ hd hq hq' (hm i)
  have e₂ : 0 < profile e r U l i ↔ U i = true :=
    orientation e r _ _ he hr hr' (hl i)
  rw [a] at e₁
  exact Bool.eq_iff_iff.mpr (e₁.symm.trans e₂)

theorem profile_ne {I : Type*} [Nonempty I] {d q : ℝ} (T : I → Bool) (m : I → ℕ)
    (hd : d ≤ 1) (hq : 0 ≤ q) (hq' : q < 1) (hm : ∀ i, 0 < m i) :
    profile d q T m ≠ 0 := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have p := amplitude_positive d q _ hd hq hq' (hm i)
  have e := congrFun h i
  simp only [profile,signal,Pi.zero_apply] at e
  split at e <;> linarith

theorem mixed_inference {I : Type*} [Fintype I] [Nonempty I]
    (n : ℕ) (M : I → I → ℝ) (hn : 3 ≤ n) (hM : Rows n M) (t : ℕ)
    {d e q r h g : ℝ} {T U : I → Bool} {m l : I → ℕ}
    (hd : d ≤ 1) (he : e ≤ 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (ha : 0 ≤ h) (hb : h < 1)
    (a : panel n M h (profile d q T m) t = panel n M g (profile e r U l) t)
    (b : panel n M h (profile d q T m) (t+1) = panel n M g (profile e r U l) (t+1)) :
    h = g ∧ T = U ∧
      (m = l → (∃ i j, m i = 1 ∧ m j = 2) → q = r ∧ d = e) := by
  have hp := profile_ne T m hd hq hq' hm
  obtain ⟨h₁,h₂⟩ := consecutive n M hn hM ha hb _ _ hp t a b
  have h₃ := recover_topology hd he hq hq' hr hr' hm hl h₂
  subst U
  refine ⟨h₁,rfl,?_⟩
  rintro rfl ⟨i,j,hi,hj⟩
  have f (x : I) : amplitude d q (m x) = amplitude e r (m x) := by
    have e₁ := congrFun h₂ x
    simp only [profile, signal] at e₁
    split at e₁ <;> linarith
  apply parameters d e q r hd hq hq'
  · simpa only [hi] using f i
  · simpa only [hj] using f j

end MixedTopology.Proof
