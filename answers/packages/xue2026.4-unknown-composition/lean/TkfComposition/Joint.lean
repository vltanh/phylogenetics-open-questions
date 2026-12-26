import TkfComposition.Length

open scoped BigOperators

namespace TkfComposition

theorem joint_root_mean {α : Type*} [DecidableEq α]
    (root : List α) (β c : ℝ) (p : α → ℝ) (d : ℝ) :
    (jointRootObservable root β c p d).1.1 = meanLength root.length β := by
  exact (root_length_jet_moments root.length β c).1

/-- Joint all-parameter fibres for arbitrary nonempty ancestral words. The two
root lengths and both indel parameters are unknown and may initially differ. -/
theorem joint_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  constructor
  · intro ho
    have hl := congrArg Prod.fst ho
    change lengthJetObservable root.length β c = lengthJetObservable root'.length γ k at hl
    rw [length_jet_observable, length_jet_observable] at hl
    obtain ⟨hM, hbg, hck⟩ := (length_fibres (by exact_mod_cast hroot)
      (by exact_mod_cast hroot') hβ hγ).mp hl
    have hlen : root.length = root'.length := by exact_mod_cast hM
    have hcounts : ∀ i, rootObservable i β c (p i) d root =
        rootObservable i β c (q i) e root' := by
      intro i
      have hh := congrArg (fun v : (ℝ × ℝ × ℝ) × (α → ℝ × ℝ × ℝ) => v.2 i) ho
      change rootObservable i β c (p i) d root = rootObservable i γ k (q i) e root' at hh
      simpa only [← hbg, ← hck] using hh
    exact ⟨hlen, hbg, hck,
      (root_fibres root root' hlen hroot hβ hc hd he hp hq hsum).mp hcounts⟩
  · rintro ⟨hlen, hbg, hck, hpq, hm, hde⟩
    apply Prod.ext
    · change lengthJetObservable root.length β c = lengthJetObservable root'.length γ k
      rw [← hbg, ← hck, hlen]
    · change (fun i => rootObservable i β c (p i) d root) =
        (fun i => rootObservable i γ k (q i) e root')
      rw [← hbg, ← hck]
      funext i
      exact (root_fibres root root' hlen hroot hβ hc hd he hp hq hsum).mpr ⟨hpq, hm, hde⟩ i

/-- The empty ancestral word is a full fibre for every parameter. Outside it,
the preceding joint theorem is the complete classification. -/
theorem all_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      (root = [] ∧ root' = []) ∨
      (0 < root.length ∧ root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
        (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
        (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ)))) := by
  constructor
  · intro ho
    have hm := congrArg (fun v : (ℝ × ℝ × ℝ) × (α → ℝ × ℝ × ℝ) => v.1.1) ho
    rw [joint_root_mean, joint_root_mean] at hm
    change (root.length : ℝ) * β = (root'.length : ℝ) * γ at hm
    by_cases hz : root = []
    · have hzprod : (root'.length : ℝ) * γ = 0 := by simpa [hz] using hm.symm
      have hzreal : (root'.length : ℝ) = 0 :=
        (mul_eq_zero.mp hzprod).resolve_right (ne_of_gt hγ)
      have hzlen : root'.length = 0 := by exact_mod_cast hzreal
      exact Or.inl ⟨hz, List.length_eq_zero_iff.mp hzlen⟩
    · have hr : 0 < root.length := by
        have hh : root.length ≠ 0 := fun hh => hz (List.length_eq_zero_iff.mp hh)
        omega
      have hr' : 0 < root'.length := by
        by_contra hn
        have hzlen : root'.length = 0 := by omega
        have hzmean : (root.length : ℝ) * β = 0 := by simpa [hzlen] using hm
        have hpos : 0 < (root.length : ℝ) * β := mul_pos (by exact_mod_cast hr) hβ
        linarith
      exact Or.inr ⟨hr, (joint_root_fibres root root' hr hr' hβ hγ hc hk hd he hp hq hsum).mp ho⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hr, hlen, hbg, hck, hpq, hm, hde⟩)
    · simp [jointRootObservable, lengthJetObservable, rootLengthJet, LengthJet.unit,
        LengthJet.second, LengthJet.third, rootObservable, rootJet, Jet.unit, Jet.knx, Jet.kxx]
    · have hr' : 0 < root'.length := by rw [← hlen]; exact hr
      exact (joint_root_fibres root root' hr hr' hβ hγ hc hk hd he hp hq hsum).mpr
        ⟨hlen, hbg, hck, hpq, hm, hde⟩

/-- Scaled insertion, deletion and substitution rates are recovered jointly.
Absolute time and absolute rates are not separately identified. -/
theorem joint_scaled_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) (birth death substitution birth' death' substitution' : ℝ)
    (p q : α → ℝ) (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hb : 0 < birth) (hb' : 0 < birth')
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root (indelBeta birth death) (indelC birth death) p
        (Real.exp (-(death + substitution))) =
      jointRootObservable root' (indelBeta birth' death') (indelC birth' death') q
        (Real.exp (-(death' + substitution'))) ↔
      root.length = root'.length ∧ birth = birth' ∧ death = death' ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (substitution = substitution' ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  have hf := joint_root_fibres root root' hroot hroot'
    (show 0 < indelBeta birth death from Real.exp_pos _)
    (show 0 < indelBeta birth' death' from Real.exp_pos _)
    (indel_c_pos (death := death) hb) (indel_c_pos (death := death') hb')
    (Real.exp_pos (-(death + substitution))) (Real.exp_pos (-(death' + substitution'))) hp hq hsum
  constructor
  · intro ho
    obtain ⟨hlen, hβ, hc, hpq, hm, hd⟩ := hf.mp ho
    have hbirth : birth = birth' := by
      calc
        birth = recoverBirth (indelBeta birth death) (indelC birth death) :=
          (scaled_indel_inverse birth death).1.symm
        _ = recoverBirth (indelBeta birth' death') (indelC birth' death') := by rw [hβ, hc]
        _ = birth' := (scaled_indel_inverse birth' death').1
    have hdeath : death = death' := by
      calc
        death = recoverDeath (indelBeta birth death) (indelC birth death) :=
          (scaled_indel_inverse birth death).2.symm
        _ = recoverDeath (indelBeta birth' death') (indelC birth' death') := by rw [hβ, hc]
        _ = death' := (scaled_indel_inverse birth' death').2
    refine ⟨hlen, hbirth, hdeath, hpq, hm, ?_⟩
    rcases hd with hd | hs
    · have hh := congrArg Real.log hd
      rw [Real.log_exp, Real.log_exp] at hh
      exact Or.inl (by linarith)
    · exact Or.inr hs
  · rintro ⟨hlen, rfl, rfl, hpq, hm, hsub⟩
    apply hf.mpr
    refine ⟨hlen, rfl, rfl, hpq, hm, ?_⟩
    rcases hsub with hsub | hs
    · exact Or.inl (by rw [hsub])
    · exact Or.inr hs

end TkfComposition
