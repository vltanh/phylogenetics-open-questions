module

public import RateThreshold.ForkDefs
public import RateThreshold.High
public import RateThreshold.Residual
public import RateThreshold.Reset

@[expose] public section
namespace RateThreshold

theorem leaf_pos (t : Fork) : 1 ≤ leaves t := by
  induction t <;> simp only [leaves] <;> omega

theorem large_split (n : ℕ) (t : Fork) (hn : 7 ≤ n) (h : 3 ≤ leaves t) :
    hasLarge n t := by
  induction t with
  | leaf => simp [leaves] at h
  | node a b ia ib =>
    rw [leaves] at h
    rw [hasLarge]
    by_cases x : 3 ≤ leaves a
    · exact .inr (.inl (ia x))
    by_cases y : 3 ≤ leaves b
    · exact .inr (.inr (ib y))
    exact .inl ⟨h,by omega⟩

theorem high_failure {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop)
    (i j : ι) (a : active i) (p : ¬ truth i) (q : truth j)
    (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t)
    (hw : Near ((3/64)/2) (5*(6*Real.exp (-(ρ*t))^2)/2) (W i))
    (hj : Near 0 (5*(6*Real.exp (-(ρ*t))^2)) (W j)) :
    ¬ passes W D c active truth := by
  exact separation_fails W D c active truth i j p a q _ _ (cutoff ρ t h) hw hj

theorem ten_percent (n K D W : ℝ) (hn : 5 ≤ n) (hk : 0 < K)
    (hd : Near (saturatedMean n K) (K/8) D) (hw : Near (K/2) (K/8) W) :
    D / 10 < W := by
  unfold saturatedMean at hd
  nlinarith [abs_le.mp hd,abs_le.mp hw]

end RateThreshold
