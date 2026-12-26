import CertifiedInformation.Algebra

noncomputable section
namespace CertifiedInformation
open Finset

def jetSum (N : ℕ) (x : ℕ → Jet) : Jet :=
  (∑ k ∈ range N, (x k).1, ∑ k ∈ range N, (x k).2)
def shift (x : ℕ → Jet) : ℕ → Jet
  | 0 => jzero
  | k+1 => x k

theorem jetSum_add (N : ℕ) (x y : ℕ → Jet) :
    jetSum N (fun k => jadd (x k) (y k)) = jadd (jetSum N x) (jetSum N y) := by
  ext <;> simp [jetSum, jadd, sum_add_distrib]

theorem jetSum_scale (N : ℕ) (a : ℝ) (x : ℕ → Jet) :
    jetSum N (fun k => jscale a (x k)) = jscale a (jetSum N x) := by
  ext <;> simp [jetSum, jscale, mul_sum]

theorem jetSum_mul (N : ℕ) (a : Jet) (x : ℕ → Jet) :
    jetSum N (fun k => jmul a (x k)) = jmul a (jetSum N x) := by
  ext <;> simp [jetSum, jmul, mul_sum, sum_add_distrib]

theorem jetSum_mix (N : ℕ) (a : ℝ) (x y : ℕ → Jet) :
    jetSum N (fun k => jmix a (x k) (y k)) = jmix a (jetSum N x) (jetSum N y) := by
  simp only [jmix, jetSum_add, jetSum_scale]

theorem jetSum_shift (N : ℕ) (x : ℕ → Jet) : jetSum (N+1) (shift x) = jetSum N x := by
  ext <;> simp [jetSum, sum_range_succ', shift, jzero]

theorem jetSum_zero (N : ℕ) : jetSum N (fun _ => jzero) = jzero := by
  ext <;> simp [jetSum, jzero]

theorem jmix_self (a : ℝ) (x : Jet) : jmix a x x = x := by
  ext <;> simp [jmix, jadd, jscale] <;> ring

theorem jmix_zero (x y : Jet) : jmix 0 x y = y := by
  ext <;> simp [jmix, jadd, jscale]

theorem jmix_one (x y : Jet) : jmix 1 x y = x := by
  ext <;> simp [jmix, jadd, jscale]

theorem jointF_support (θ : ℝ) (f d r s k : ℕ) (hk : r < k) :
    jointF θ f d r s k = jzero := by
  cases d with
  | zero =>
      have h : ¬ (r ≤ 1 ∧ s = 0 ∧ k = r) := by omega
      simp only [jointF, if_neg h]
  | succ d =>
      cases f with
      | zero => rfl
      | succ f =>
          have h : ¬ (r ≤ d+2 ∧ k ≤ r) := by omega
          simp only [jointF, if_neg h]

theorem jointF_invalid (θ : ℝ) (f d r s k : ℕ) (hr : d+1 < r) :
    jointF θ f d r s k = jzero := by
  cases d with
  | zero =>
      have h : ¬ (r ≤ 1 ∧ s = 0 ∧ k = r) := by omega
      simp only [jointF, if_neg h]
  | succ d =>
      cases f with
      | zero => rfl
      | succ f =>
          have h : ¬ (r ≤ d+2 ∧ k ≤ r) := by omega
          simp only [jointF, if_neg h]

theorem jetSum_extend (x : ℕ → Jet) (r R : ℕ) (hr : r ≤ R)
    (hx : ∀ k, r < k → x k = jzero) : jetSum (R+1) x = jetSum (r+1) x := by
  have hsub : range (r+1) ⊆ range (R+1) := range_mono (by omega)
  apply Prod.ext
  all_goals
    dsimp [jetSum]
    symm
    apply sum_subset hsub
    intro k hk hkr
    have hlt : r < k := by simp only [mem_range] at hk hkr; omega
    simp [hx k hlt, jzero]

theorem both_full (d : ℕ) : both d (d+2) = 1 := by
  have hne : ((((d+2)*(d+1) : ℕ) : ℝ)) ≠ 0 := by positivity
  have hs : d+2-1 = d+1 := by omega
  unfold both
  rw [hs, div_self hne]

/-- Summing all allele counts removes the subsample state exactly. -/
theorem jointF_marginal (θ : ℝ) (f d r s : ℕ) (hr : r ≤ d+1) :
    jetSum (r+1) (jointF θ f d r s) = siteF θ f d s := by
  induction f generalizing d r s with
  | zero =>
      cases d with
      | zero =>
          by_cases hs : s = 0
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
      | succ d => simp [jetSum, jointF, siteF, jzero]
  | succ f ih =>
      cases d with
      | zero =>
          by_cases hs : s = 0
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
          · simp [jetSum, jointF, siteF, hr, hs, jone, jzero, apply_ite Prod.fst, apply_ite Prod.snd]
      | succ d =>
          have hfirst : jetSum (r+1) (jointF θ f d (r-1) s) = siteF θ f d s := by
            rw [jetSum_extend _ (r-1) r (by omega)
              (fun k hk => jointF_support _ _ _ _ _ _ hk)]
            exact ih d (r-1) s (by omega)
          have hcoal :
              jetSum (r+1) (fun k => jmix (both d r)
                (jointF θ f d (r-1) s k) (jointF θ f d r s k)) = siteF θ f d s := by
            rw [jetSum_mix, hfirst]
            by_cases hvalid : r ≤ d+1
            · rw [ih d r s hvalid, jmix_self]
            · have heq : r = d+2 := by omega
              subst r
              rw [both_full, jmix_one]
          have hsum : jetSum (r+1) (jointF θ (f+1) (d+1) r s) =
              jadd (jmul (coalescence θ (d+1)) (siteF θ f d s))
                (match s with
                | 0 => jzero
                | s+1 => jmul (mutation θ (d+1))
                    (jetSum (r+1) (fun k => jmix (active d r)
                      (shift (jointF θ f (d+1) (r-1) s) k)
                      (jointF θ f (d+1) r s k)))) := by
            let A : ℕ → Jet := fun k => jmul (coalescence θ (d+1))
              (jmix (both d r) (jointF θ f d (r-1) s k) (jointF θ f d r s k))
            let B : ℕ → Jet := fun k => match s with
              | 0 => jzero
              | s+1 => jmul (mutation θ (d+1))
                  (jmix (active d r) (shift (jointF θ f (d+1) (r-1) s) k)
                    (jointF θ f (d+1) r s k))
            have hpoint : ∀ k ∈ range (r+1),
                jointF θ (f+1) (d+1) r s k = jadd (A k) (B k) := by
              intro k hk
              have hkr : k ≤ r := by simp only [mem_range] at hk; omega
              have hv : r ≤ d+2 ∧ k ≤ r := ⟨hr, hkr⟩
              cases s <;> cases k <;> simp only [jointF, if_pos hv, A, B, shift]
            have he : jetSum (r+1) (jointF θ (f+1) (d+1) r s) =
                jetSum (r+1) (fun k => jadd (A k) (B k)) := by
              apply Prod.ext <;> dsimp only [jetSum] <;> apply sum_congr rfl <;> intro k hk
              · exact congrArg Prod.fst (hpoint k hk)
              · exact congrArg Prod.snd (hpoint k hk)
            rw [he, jetSum_add]
            change jadd (jetSum (r+1) (fun k => jmul (coalescence θ (d+1))
              (jmix (both d r) (jointF θ f d (r-1) s k) (jointF θ f d r s k))))
              (jetSum (r+1) B) = _
            rw [jetSum_mul, hcoal]
            cases s with
            | zero => simp only [B, jetSum_zero]
            | succ s => simp only [B, jetSum_mul]
          rw [hsum]
          cases s with
          | zero => rfl
          | succ s =>
              dsimp only
              rw [jetSum_mix, ih (d+1) r s hr]
              by_cases hr0 : r = 0
              · subst r
                simp [active, jmix_zero, siteF]
              · rw [jetSum_shift]
                have hs : r-1+1 = r := by omega
                have hshift : jetSum r (jointF θ f (d+1) (r-1) s) = siteF θ f (d+1) s := by
                  simpa only [hs] using ih (d+1) (r-1) s (by omega)
                rw [hshift, jmix_self]
                rfl

theorem jointF_bracket {θ : ℝ} (hθ : 0 < θ) (f d r s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (jointF θ f d r s k) := by
  induction f generalizing d r s k with
  | zero =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs with h
          · rcases h with ⟨_, rfl, _⟩; simp [Bracket, jone, C]
          · exact bracket_zero _ _
      | succ d => exact bracket_zero _ _
  | succ f ih =>
      cases d with
      | zero =>
          simp only [jointF]
          split_ifs with h
          · rcases h with ⟨_, rfl, _⟩; simp [Bracket, jone, C]
          · exact bracket_zero _ _
      | succ d =>
          by_cases hvalid : r ≤ d+2 ∧ k ≤ r
          · have hc := bracket_mix (both_bounds hvalid.1).1 (both_bounds hvalid.1).2
                (ih d (r-1) s k) (ih d r s k)
            have hden : 0 < θ+(d+1) := by positivity
            have hcoal : Bracket (C θ (d+1)) ((s : ℝ)/θ)
                (jmul (coalescence θ (d+1))
                  (jmix (both d r) (jointF θ f d (r-1) s k)
                    (jointF θ f d r s k))) := by
              rw [C_succ]
              have hb : coalescence θ (d+1) =
                  (((d+1 : ℕ) : ℝ)/(θ+(d+1)),
                    -(1/(θ+(d+1))) * (((d+1 : ℕ) : ℝ)/(θ+(d+1)))) := by
                ext <;> dsimp [coalescence] <;> push_cast <;> field_simp <;> ring
              rw [hb]
              exact bracket_coalescence (by positivity) (by positivity) hc
            cases s with
            | zero =>
                simpa only [jointF, if_pos hvalid] using
                  bracket_add hcoal (bracket_zero (C θ (d+1)) (0/θ))
            | succ s =>
                have hleft : Bracket (C θ (d+1)) ((s : ℝ)/θ)
                    (match k with | 0 => jzero | k+1 => jointF θ f (d+1) (r-1) s k) := by
                  cases k
                  · exact bracket_zero _ _
                  · exact ih _ _ _ _
                have hm := bracket_mix (active_bounds hvalid.1).1 (active_bounds hvalid.1).2
                  hleft (ih (d+1) r s k)
                have hb : ((d+1 : ℕ) : ℝ)/(θ+(d+1))^2 ≤
                    (((s+1 : ℕ) : ℝ)/θ - (s : ℝ)/θ) * (θ/(θ+(d+1))) := by
                  have he : (((s+1 : ℕ) : ℝ)/θ - (s : ℝ)/θ) *
                      (θ/(θ+(d+1))) = 1/(θ+(d+1)) := by
                    push_cast
                    field_simp [ne_of_gt hθ, ne_of_gt hden]
                    ring
                  rw [he]
                  apply (div_le_div_iff₀ (sq_pos_of_pos hden) hden).2
                  push_cast
                  nlinarith [mul_pos hθ hden]
                have hm' := bracket_mutation (by positivity : 0 ≤ θ/(θ+(d+1)))
                  (by positivity : 0 ≤ ((d+1 : ℕ) : ℝ)/(θ+(d+1))^2) hb hm
                have hh := bracket_add hcoal hm'
                cases k <;> simpa only [jointF, if_pos hvalid, mutation, Nat.cast_add, Nat.cast_one] using! hh
          · simp only [jointF, if_neg hvalid]
            exact bracket_zero _ _

theorem siteF_bracket {θ : ℝ} (hθ : 0 < θ) (f d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (siteF θ f d s) := by
  have hs := bracket_sum (range (0+1))
    (fun k hk => jointF_bracket hθ f d 0 s k)
  simpa only [← jointF_marginal θ f d 0 s (by omega), jetSum] using hs

theorem jointF_stable (θ : ℝ) (f g d r s k : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) :
    jointF θ f d r s k = jointF θ g d r s k := by
  induction f generalizing g d r s k with
  | zero =>
      have hd : d = 0 := by omega
      subst d
      simp only [jointF]
  | succ f ih =>
      cases d with
      | zero => simp only [jointF]
      | succ d =>
          cases g with
          | zero => omega
          | succ g =>
              by_cases hv : r ≤ d+2 ∧ k ≤ r
              · cases s with
                | zero =>
                    simp only [jointF, if_pos hv]
                    rw [ih g d (r-1) 0 k (by omega) (by omega),
                      ih g d r 0 k (by omega) (by omega)]
                | succ s =>
                    simp only [jointF, if_pos hv]
                    rw [ih g d (r-1) (s+1) k (by omega) (by omega),
                      ih g d r (s+1) k (by omega) (by omega),
                      ih g (d+1) r s k (by omega) (by omega)]
                    cases k
                    · rfl
                    · dsimp only
                      rw [ih g (d+1) (r-1) s _ (by omega) (by omega)]
              · simp only [jointF, if_neg hv]

theorem siteF_stable (θ : ℝ) (f g d s : ℕ)
    (hf : d+s ≤ f) (hg : d+s ≤ g) : siteF θ f d s = siteF θ g d s := by
  rw [← jointF_marginal θ f d 0 s (by omega),
    ← jointF_marginal θ g d 0 s (by omega)]
  apply Prod.ext <;> dsimp only [jetSum] <;> apply sum_congr rfl <;> intro k hk
  · exact congrArg Prod.fst (jointF_stable θ f g d 0 s k hf hg)
  · exact congrArg Prod.snd (jointF_stable θ f g d 0 s k hf hg)

theorem joint_marginal (θ : ℝ) (d s : ℕ) :
    jetSum (d+2) (joint θ d s) = sites θ d s := by
  exact jointF_marginal θ (d+s) d (d+1) s (by omega)

theorem joint_bracket {θ : ℝ} (hθ : 0 < θ) (d s k : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (joint θ d s k) :=
  jointF_bracket hθ _ _ _ _ _

theorem sites_bracket {θ : ℝ} (hθ : 0 < θ) (d s : ℕ) :
    Bracket (C θ d) ((s : ℝ)/θ) (sites θ d s) :=
  siteF_bracket hθ _ _ _

end CertifiedInformation
