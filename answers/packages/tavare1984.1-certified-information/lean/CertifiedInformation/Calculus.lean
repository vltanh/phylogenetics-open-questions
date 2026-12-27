import CertifiedInformation.Recurrence

noncomputable section
namespace CertifiedInformation

def IsJet (x : ℝ → Jet) (θ : ℝ) : Prop := HasDerivAt (fun t => (x t).1) (x θ).2 θ

theorem isJet_zero (θ : ℝ) : IsJet (fun _ => jzero) θ := by
  exact hasDerivAt_const θ 0

theorem isJet_one (θ : ℝ) : IsJet (fun _ => jone) θ := by
  exact hasDerivAt_const θ 1

theorem isJet_add {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jadd (x t) (y t)) θ := hx.add hy

theorem isJet_scale {x : ℝ → Jet} {θ : ℝ} (a : ℝ) (hx : IsJet x θ) :
    IsJet (fun t => jscale a (x t)) θ := hx.const_mul a

theorem isJet_mul {x y : ℝ → Jet} {θ : ℝ} (hx : IsJet x θ) (hy : IsJet y θ) :
    IsJet (fun t => jmul (x t) (y t)) θ := by
  simpa only [IsJet, jmul] using! hx.mul hy

theorem isJet_mix {x y : ℝ → Jet} {θ : ℝ} (a : ℝ)
    (hx : IsJet x θ) (hy : IsJet y θ) : IsJet (fun t => jmix a (x t) (y t)) θ :=
  isJet_add (isJet_scale a hx) (isJet_scale (1-a) hy)

theorem isJet_mutation {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => mutation t j) θ := by
  have hn : θ+(j : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have ht := (hasDerivAt_id θ).div ((hasDerivAt_id θ).add_const (j : ℝ)) hn
  unfold IsJet mutation
  convert ht using 1 <;> first | rfl | (simp only [id_eq]; ring)

theorem isJet_coalescence {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    IsJet (fun t => coalescence t j) θ := by
  have hn : θ+(j : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have ht := (hasDerivAt_const θ (j : ℝ)).div ((hasDerivAt_id θ).add_const (j : ℝ)) hn
  unfold IsJet coalescence
  convert ht using 1 <;> first | rfl | (simp only [id_eq]; ring)

theorem jointF_isJet {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    IsJet (fun t => jointF t f d r s k) θ := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          by_cases h : r ≤ 1 ∧ s = 0 ∧ k = r
          · simpa only [jointF, if_pos h] using isJet_one θ
          · simpa only [jointF, if_neg h] using isJet_zero θ
      | succ d => exact isJet_zero θ
  | succ f ih =>
      cases d with
      | zero =>
          by_cases h : r ≤ 1 ∧ s = 0 ∧ k = r
          · simpa only [jointF, if_pos h] using isJet_one θ
          · simpa only [jointF, if_neg h] using isJet_zero θ
      | succ d =>
          by_cases h : r ≤ d+2 ∧ k ≤ r
          · have hc := isJet_mul (isJet_coalescence hθ (d+1))
                (isJet_mix (both d r) (ih d (r-1) s k) (ih d r s k))
            cases s with
            | zero => simpa only [jointF, if_pos h] using isJet_add hc (isJet_zero θ)
            | succ s =>
                cases k with
                | zero =>
                    have hm := isJet_mul (isJet_mutation hθ (d+1))
                      (isJet_mix (active d r) (isJet_zero θ) (ih (d+1) r s 0))
                    simpa only [jointF, if_pos h] using isJet_add hc hm
                | succ k =>
                    have hm := isJet_mul (isJet_mutation hθ (d+1))
                      (isJet_mix (active d r) (ih (d+1) (r-1) s k) (ih (d+1) r s (k+1)))
                    simpa only [jointF, if_pos h] using isJet_add hc hm
          · simpa only [jointF, if_neg h] using isJet_zero θ

theorem joint_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    HasDerivAt (fun t => (joint t d s k).1) (joint θ d s k).2 θ :=
  jointF_isJet hθ _ _ _ _ _

theorem sites_hasDerivAt {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    HasDerivAt (fun t => (sites t d s).1) (sites θ d s).2 θ := by
  have he : (fun t => sites t d s) = fun t => jointF t (d+s) d 0 s 0 := by
    funext t
    symm
    simpa only [jetSum, Nat.zero_add, Finset.sum_range_one, Prod.eta] using!
      jointF_marginal t (d+s) d 0 s (by omega)
  change IsJet (fun t => sites t d s) θ
  rw [he]
  exact jointF_isJet hθ _ _ _ _ _

end CertifiedInformation
