module

public import BandGibbs.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BandGibbsChallenge

open Classical

theorem original_factorization {A : Type} [Fintype A] {m n : ℕ}
    (F : LeafFactors A m) (x : Fin n → A) (p : Path (Cell n) m) :
    originalPathWeight F x p = frozenFactor F * acceptedWeight (inducedGraph F x) p := by
  by_cases accepted : Accepted (inducedGraph F x) p
  · simp only [originalPathWeight, acceptedWeight, if_pos accepted, frozenFactor, productWeight,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    let u := p i.castSucc
    let v := p i.succ
    change (if v.1.val = u.1.val + emits v.2 then
      F.transitionTree i u.2 (some v.2) * F.transitionTree i (!u.2) none *
        if v.2 then (if h : u.1.val < n then F.emissionTree i (some (x ⟨u.1.val, h⟩)) else 0)
        else F.emissionTree i none else 0) =
      _ * (inducedGraph F x).edge i u v
    simp only [inducedGraph]
    have hfalse := (F.trans_positive i false).ne'
    have htrue := (F.trans_positive i true).ne'
    have he := (F.emit_positive i).ne'
    cases hu : u.2 <;> cases hv : v.2 <;> simp only [hu, hv, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, transProfile, emitProfile]
    all_goals split_ifs
    all_goals (try simp)
    all_goals field_simp [hfalse, htrue, he] <;> ring
  · simp [originalPathWeight, acceptedWeight, accepted]

private theorem transition_nonneg {A : Type} [Fintype A] {m : ℕ}
    (F : LeafFactors A m) (i : Fin m) (a b : Bool) : 0 ≤ transProfile F i a b :=
  div_nonneg (F.trans_nonneg i a (some b)) (F.trans_positive i a).le

private theorem emission_nonneg {A : Type} [Fintype A] {m : ℕ}
    (F : LeafFactors A m) (i : Fin m) (x : A) : 0 ≤ emitProfile F i x :=
  div_nonneg (F.emit_nonneg i (some x)) (F.emit_positive i).le

private theorem emission_le_one {A : Type} [Fintype A] {m : ℕ}
    (F : LeafFactors A m) (i : Fin m) (x : A) : emitProfile F i x ≤ 1 := by
  apply (div_le_iff₀ (F.emit_positive i)).mpr
  rw [one_mul, ← F.emit_sum]
  exact Finset.single_le_sum (f := fun a => F.emissionTree i (some a))
    (fun a _ => F.emit_nonneg i (some a)) (Finset.mem_univ x)

theorem profile_rows_bounded {A : Type} [Fintype A] {m n : ℕ}
    (F : LeafFactors A m) (x : Fin n → A) :
    BoundedRows (inducedGraph F x) := by
  constructor
  · intro i u v
    simp only [inducedGraph]
    split_ifs <;> first
    | exact mul_nonneg (transition_nonneg F ..) (emission_nonneg F ..)
    | simp [transition_nonneg]
  · intro i u
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow (b : Bool) :
        ∑ j : Fin (n + 1), (inducedGraph F x).edge i u (j,b) ≤ transProfile F i u.2 b := by
      change ∑ j : Fin (n + 1), (if j.val = u.1.val + emits b then _ else _) ≤ _
      let factor : ℝ := if b then
        if h : u.1.val < n then emitProfile F i (x ⟨u.1.val,h⟩) else 0 else 1
      change (∑ j : Fin (n + 1), if j.val = u.1.val + emits b then
        transProfile F i u.2 b * factor else 0) ≤ _
      have hfactor : factor ≤ 1 := by
        dsimp [factor]
        split_ifs <;> first | linarith | apply emission_le_one
      by_cases h : u.1.val + emits b < n + 1
      · let j : Fin (n + 1) := ⟨u.1.val + emits b, h⟩
        have heq (k : Fin (n + 1)) : k.val = u.1.val + emits b ↔ k = j := by
          change k.val = j.val ↔ k = j
          exact Fin.val_inj
        simp only [heq]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        exact mul_le_of_le_one_right (transition_nonneg F ..) hfactor
      · have hne (j : Fin (n + 1)) : j.val ≠ u.1.val + emits b :=
          fun he => h (he ▸ j.isLt)
        simp [hne, transition_nonneg]
    calc
      _ ≤ ∑ b : Bool, transProfile F i u.2 b := Finset.sum_le_sum (fun b _ => hrow b)
      _ = 1 := by rw [transProfile_sum]
where
  transProfile_sum (i : Fin m) (a : Bool) :
      ∑ b : Bool, transProfile F i a b = 1 := by
    simp only [transProfile, ← Finset.sum_div, F.trans_sum, div_self (F.trans_positive i a).ne']

theorem expected_cost_linear (m : ℕ) (hm : 0 < m)
    (a cb cf A B : ℝ) (hcf : 0 ≤ cf) (h1 : 0 ≤ 1 - a)
    (h2 : 1 - a ≤ 1 / (6 * (m : ℝ))) (hb : cb ≤ A * (m : ℝ))
    (hf : cf ≤ B * (m : ℝ)^2) :
    expectedCost a cb cf ≤ (A + B / 6) * (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold expectedCost
  calc
    _ ≤ A * (m : ℝ) + (1 / (6 * (m : ℝ))) * (B * (m : ℝ)^2) := by
      have h := (mul_le_mul_of_nonneg_right h2 hcf).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))
      linarith
    _ = _ := by field_simp

theorem sister_refresh_kernel {A : Type} [Fintype A] (station : A → ℝ)
    (hstation : ∑ x, station x = 1) (retain : ℝ) (a b : A) :
    (∑ x, station x * refreshKernel station retain x a * refreshKernel station retain x b) =
      station a * refreshKernel station (retain^2) a b := by
  classical
  have term (x : A) :
      station x * refreshKernel station retain x a * refreshKernel station retain x b =
        (if x = a then if a = b then station a * retain^2 else 0 else 0) +
        (if x = a then station a * retain * (1 - retain) * station b else 0) +
        (if x = b then station b * retain * (1 - retain) * station a else 0) +
        (1 - retain)^2 * station a * station b * station x := by
    by_cases ha : x = a <;> by_cases hb : x = b <;> subst_vars <;>
      simp_all [refreshKernel] <;> ring
  simp_rw [term]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hstation, mul_one, refreshKernel]
  by_cases h : a = b <;> simp [h] <;> ring

end BandGibbsChallenge
