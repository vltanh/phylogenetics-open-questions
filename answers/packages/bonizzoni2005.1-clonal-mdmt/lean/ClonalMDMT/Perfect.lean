import ClonalMDMT.Construction

namespace ClonalMDMT

def allSplits : (T : Shape) → Plan T
  | .leaf => .leaf
  | .fork _ L R => .split (allSplits L) (allSplits R)

theorem allSplits_height (T : Shape) : (allSplits T).height = T.height := by
  induction T <;> simp_all [allSplits, Plan.height, Shape.height]

theorem allSplits_cost (T : Shape) : (allSplits T).cost = 0 := by
  induction T <;> simp_all [allSplits, Plan.cost]

theorem plan_height_cost {T : Shape} (hp : T.positive) (P : Plan T) :
    T.height ≤ P.height + P.cost := by
  revert hp
  induction P with
  | leaf => intro hp; simp [Shape.height, Plan.height, Plan.cost]
  | @dup w L R pl pr ihL ihR =>
      intro hp
      have hl := ihL hp.2.1
      have hr := ihR hp.2.2
      have hw := hp.1
      simp only [Shape.height, Plan.height, Plan.cost]
      omega
  | @split w L R pl pr ihL ihR =>
      intro hp
      have hl := ihL hp.2.1
      have hr := ihR hp.2.2
      simp only [Shape.height, Plan.height, Plan.cost]
      omega

theorem dp_at_height (T : Shape) : dp T T.height = 0 := by
  have h := dp_lower (allSplits T) (le_of_eq (allSplits_height T))
  rw [allSplits_cost] at h
  omega

/-- Enough singleton species reduce the entire positive-weight class to height. -/
theorem optimum_at_height (T : Shape) (hp : T.positive) {p : ℕ}
    (hh : T.height ≤ p) : optimum T p = T.height := by
  have hu := optimum_le T hh
  rw [dp_at_height] at hu
  obtain ⟨k, _, he⟩ := optimum_attained T p
  obtain ⟨P, hP, hc⟩ := dp_attained T k
  have hl := plan_height_cost hp P
  omega

theorem height_saturation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) (hp : T.positive) (hh : T.height ≤ bs.length) :
    IsLeast (Achievable a bs T) T.height := by
  simpa [optimum_at_height T hp hh] using mdmt_exact hn T

theorem two_power_positive (h : ℕ) : 1 ≤ 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ]; omega

theorem two_power_linear (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ]; omega

/-- Closed form for every height and every available depth, including k≥h. -/
theorem dp_perfect (h k : ℕ) : dp (perfect h) k = 2 ^ (h - k) - 1 := by
  induction h generalizing k with
  | zero => simp [perfect, dp]
  | succ h ih =>
      cases k with
      | zero =>
          have hp := two_power_positive h
          simp only [perfect, dp, ih, Nat.sub_zero, pow_succ]
          omega
      | succ k =>
          simp only [perfect, dp, ih, Nat.succ_sub_succ_eq_sub]
          by_cases hk : h ≤ k
          · have hks : h ≤ k + 1 := by omega
            simp [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le hks]
          · have he : h - k = (h - (k + 1)) + 1 := by omega
            have hpow : 2 ^ (h - k) = 2 ^ (h - (k + 1)) * 2 := by
              rw [he, pow_succ]
            have hp := two_power_positive (h - (k + 1))
            have hm : 1 + (2 ^ (h - (k + 1)) - 1) + (2 ^ (h - (k + 1)) - 1) ≤
                (2 ^ (h - k) - 1) + (2 ^ (h - k) - 1) := by omega
            rw [min_eq_left hm]
            omega

/-- For perfect clonal trees, the complete two-parameter MDMT formula. -/
theorem optimum_perfect (h p : ℕ) :
    optimum (perfect h) p = min p h + (2 ^ (h - p) - 1) := by
  induction p with
  | zero => simp [optimum, dp_perfect]
  | succ p ih =>
      rw [optimum, ih, dp_perfect]
      by_cases hp : h ≤ p
      · have hp' : h ≤ p + 1 := by omega
        simp [min_eq_right hp, min_eq_right hp', min_eq_left hp', Nat.sub_eq_zero_of_le hp,
          Nat.sub_eq_zero_of_le hp']
      · have hph : p ≤ h := by omega
        have hps : p + 1 ≤ h := by omega
        have he : h - p = (h - (p + 1)) + 1 := by omega
        have hpow : 2 ^ (h - p) = 2 ^ (h - (p + 1)) * 2 := by rw [he, pow_succ]
        have hz := two_power_positive (h - (p + 1))
        rw [min_eq_left hph, min_eq_left hps]
        apply min_eq_right
        omega

theorem perfect_mdmt {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (h : ℕ) :
    IsLeast (Achievable a bs (perfect h))
      (min bs.length h + (2 ^ (h - bs.length) - 1)) := by
  simpa [optimum_perfect] using mdmt_exact hn (perfect h)

end ClonalMDMT
