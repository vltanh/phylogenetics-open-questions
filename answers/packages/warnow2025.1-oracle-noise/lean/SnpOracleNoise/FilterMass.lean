module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory

private lemma single_gap {Ω : Type*} [Fintype Ω] (p Z : Ω → ℝ) (d ε : ℝ)
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (hb : ∀ i, Z i ∈ Set.Icc (-1:ℝ) 1)
    (hε : 0 ≤ ε) (hm : (∑ i, p i * Z i) + ε ≤ d) :
    ∑ i, p i * Real.exp (ε * (Z i - d)) ≤ Real.exp (-(ε^2)/2) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])
  have law (X : Ω → ℝ) : ∫ i, X i ∂P.toMeasure = ∑ i, p i * X i := by
    rw [P.integral_eq_sum]
    exact sum_congr rfl fun i _ => by
      simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 i), smul_eq_mul]
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure)
    (measurable_of_finite Z).aemeasurable (Eventually.of_forall hb)).mgf_le ε
  rw [mgf, law, law] at bound
  norm_num at bound
  let m := ∑ i, p i * Z i
  calc
    _ = Real.exp (ε*(m-d)) * ∑ i, p i * Real.exp (ε*(Z i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ (p i), ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (ε*(m-d)) * Real.exp (ε^2/2) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold m
      linarith only [mul_le_mul_of_nonneg_left hm hε]

private lemma iid_gap {Ω : Type} [Fintype Ω] (k : ℕ) (p Z : Ω → ℝ) (d ε : ℝ)
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (hb : ∀ i, Z i ∈ Set.Icc (-1:ℝ) 1)
    (hε : 0 ≤ ε) (hm : (∑ i, p i * Z i) + ε ≤ d) :
    ∑ x : Fin k → Ω, iidMass p x * Real.exp (ε * ((∑ i, Z (x i)) - k * d)) ≤
      Real.exp (-((k : ℝ)*ε^2)/2) := by
  let w := fun i => p i * Real.exp (ε * (Z i - d))
  have hw : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (Real.exp_pos _).le
  calc
    _ = ∑ x : Fin k → Ω, ∏ i, w (x i) := by
      apply sum_congr rfl
      intro x _
      unfold iidMass w
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i, w i)^k := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin k => Ω) (fun _ => w)]
      simp
    _ ≤ Real.exp (-(ε^2)/2)^k := pow_le_pow_left₀ hw (single_gap p Z d ε hp hb hε hm) _
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

private lemma union_bound {Ω I : Type} [Fintype Ω] (T : Finset I)
    (loss : Ω → ℝ) (W : I → Ω → ℝ) (B : ℝ)
    (hn : ∀ i x, 0 ≤ W i x)
    (hu : ∀ x, 0 < loss x → ∃ i ∈ T, loss x ≤ W i x)
    (hb : ∀ i ∈ T, ∑ x, W i x ≤ B) :
    ∑ x, loss x ≤ T.card * B := by
  calc
    _ ≤ ∑ x, ∑ i ∈ T, W i x := by
      apply sum_le_sum
      intro x _
      rcases le_or_gt (loss x) 0 with h | h
      · exact h.trans (sum_nonneg fun i _ => hn i x)
      obtain ⟨i, hi, hix⟩ := hu x h
      exact hix.trans (single_le_sum (f := fun i => W i x) (fun j _ => hn j x) hi)
    _ ≤ ∑ _ ∈ T, B := by rw [sum_comm]; exact sum_le_sum hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem recover_filter {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) (hk : 0 < k)
    (law : SplitOutcome U → ℝ) (S : Finset U) (a b : ℝ) (hgap : b < a)
    (hnonnegative : ∀ x, 0 ≤ law x) (hnorm : ∑ x, law x = 1)
    (htrue : ∀ s ∈ S, a ≤ law (some (true, s)))
    (hout : ∀ s ∉ S, law (some (true, s)) = 0)
    (hfalse : allFalseMass law ≤ b) :
    failureMass k law S ((a+b)/2) ≤ (S.card+1 : ℝ) *
      Real.exp (-((k : ℝ)*(a-b)^2)/2) := by
  let t := (a+b)/2
  let T := insert (none : Option U) (S.image some)
  let Y (z : SplitOutcome U) : ℝ :=
    if ∃ s, acceptedSplit z = some s ∧ s ∉ S then 1 else 0
  let A (s : U) (z : SplitOutcome U) : ℝ :=
    if acceptedSplit z = some s then 1 else 0
  let Z : Option U → SplitOutcome U → ℝ
    | none => fun z => 2 * Y z - 1
    | some s => fun z => 1 - 2 * A s z
  let d : Option U → ℝ
    | none => 2 * t - 1
    | some _ => 1 - 2 * t
  let W := fun (j : Option U) (x : Fin k → SplitOutcome U) =>
    iidMass law x * Real.exp ((a-b) * ((∑ i, Z j (x i)) - k * d j))
  have hY : (∑ z, law z * Y z) ≤ b := by
    apply le_trans _ hfalse
    rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
    have zero : (∑ s, law (some (true,s)) * Y (some (true,s))) = 0 := by
      apply sum_eq_zero
      intro s _
      by_cases hs : s ∈ S
      · simp [Y,acceptedSplit,hs]
      · rw [hout s hs,zero_mul]
    rw [zero,zero_add]
    have e : Y none = 0 := by simp [Y,acceptedSplit]
    rw [e,mul_zero,zero_add]
    refine sum_le_sum fun s _ => ?_
    apply mul_le_of_le_one_right (hnonnegative _)
    unfold Y
    split <;> norm_num
  have mass (x : Fin k → SplitOutcome U) : 0 ≤ iidMass law x :=
    prod_nonneg fun i _ => hnonnegative _
  have big (j : Option U) (x : Fin k → SplitOutcome U)
      (h : k * d j ≤ ∑ i, Z j (x i)) : iidMass law x ≤ W j x :=
    le_mul_of_one_le_right (mass x) (Real.one_le_exp_iff.mpr
      (mul_nonneg (sub_nonneg.mpr hgap.le) (sub_nonneg.mpr h)))
  have sz : (T.card : ℝ) = S.card + (1 : ℝ) := by
    unfold T
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective U)]
    push_cast
    rfl
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← sz]
  unfold failureMass
  refine union_bound T _ W _ (fun j x => mul_nonneg (mass x) (Real.exp_pos _).le) ?_ ?_
  · intro x h
    split at h
    · exact (lt_irrefl _ h).elim
    rename_i ne
    rw [ite_eq_right ne]
    by_cases sub : chosenSplits x t ⊆ S
    · obtain ⟨s,hs,hx⟩ := Finset.not_subset.mp (show ¬ S ⊆ chosenSplits x t from
        fun rev => ne (Subset.antisymm sub rev))
      refine ⟨some s,mem_insert_of_mem (mem_image_of_mem some hs),big (some s) x ?_⟩
      have low : splitFrequency x s < t :=
        lt_of_not_ge fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
      unfold splitFrequency at low
      have small := (div_lt_iff₀ hk').mp low
      simp only [d, Z, A, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, sum_boole]
      linarith only [small]
    · obtain ⟨s,hx,hs⟩ := Finset.not_subset.mp sub
      refine ⟨none,mem_insert_self _ _,big none x ?_⟩
      have high : t ≤ splitFrequency x s := (mem_filter.mp hx).2
      unfold splitFrequency at high
      have bound : (∑ i, A s (x i)) ≤ ∑ i, Y (x i) := by
        refine sum_le_sum fun i _ => ?_
        unfold A Y
        split
        · rename_i eq
          rw [ite_eq_left (show ∃ r, acceptedSplit (x i) = some r ∧ r ∉ S from ⟨s,eq,hs⟩)]
        · split <;> norm_num
      simp only [A, sum_boole] at bound
      simp only [d, Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      linarith only [bound, (le_div_iff₀ hk').mp high]
  · intro j hj
    refine iid_gap k law (Z j) (d j) (a-b) ⟨hnonnegative,hnorm⟩ ?_ (sub_nonneg.mpr hgap.le) ?_
    · intro z
      cases j <;> simp only [Z,A,Y] <;> split <;> norm_num
    cases j with
    | none =>
      simp only [Z,d,mul_sub,mul_one,sum_sub_distrib,hnorm]
      simp_rw [mul_left_comm (law _) 2,← mul_sum]
      unfold t
      linarith only [hY]
    | some s =>
      have hs : s ∈ S := by simpa [T] using hj
      have mean : a ≤ ∑ z, law z * A s z := by
        refine (htrue s hs).trans ?_
        have h := single_le_sum (f := fun z => law z * A s z)
          (fun z _ => mul_nonneg (hnonnegative z) (by unfold A; split <;> norm_num))
          (mem_univ (some (true,s)))
        simpa [A,acceptedSplit] using h
      simp only [Z,d,mul_sub,mul_one,sum_sub_distrib,hnorm]
      simp_rw [mul_left_comm (law _) 2,← mul_sum]
      unfold t
      linarith only [mean]

theorem two_change_bound {D : ℕ} (mu : ℝ) (w : (Fin D → Bool) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hpair : ∀ i j : Fin D, i < j →
      (∑ x : Fin D → Bool, if x i = true ∧ x j = true then w x else 0) ≤ mu^2) :
    (∑ x : Fin D → Bool,
      if 2 ≤ (Finset.univ.filter (fun i => x i = true)).card then w x else 0) ≤
      (Nat.choose D 2 : ℝ) * mu^2 := by
  let T := (univ : Finset (Fin D)).powersetCard 2
  let W := fun (p : Finset (Fin D)) (x : Fin D → Bool) =>
    if ∀ i ∈ p, x i = true then w x else 0
  have size : T.card = Nat.choose D 2 := by simp [T]
  rw [← size]
  refine union_bound T _ W _ ?_ ?_ ?_
  · intro p x
    unfold W
    split
    · exact hw x
    · exact le_rfl
  · intro x h
    split at h
    · rename_i two
      obtain ⟨p,hp,hc⟩ := exists_subset_card_eq two
      refine ⟨p,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
      have yes : ∀ i ∈ p, x i = true := fun i hi => (mem_filter.mp (hp hi)).2
      unfold W
      rw [ite_eq_left two,ite_eq_left yes]
    · exact (lt_irrefl _ h).elim
  · intro p hp
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [W] using hpair i j h
    · simpa [W,and_comm] using hpair j i h

theorem frequency_control {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (k : ℕ) (hk : 0 < k) (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ε : ℝ) (he : 0 < ε) (bad : (Fin k → Ω) → Prop) [DecidablePred bad]
    (ok : ∀ x, (∀ i, |((∑ j, if x j = i then (1:ℝ) else 0) / k) - p i| ≤ ε) → ¬bad x) :
    (∑ x : Fin k → Ω, if bad x then iidMass p x else 0) ≤
      2 * (Fintype.card Ω : ℝ) * Real.exp (-2 * (k:ℝ) * ε^2) := by
  let Z (j : Ω × Bool) (i : Ω) : ℝ :=
    if j.2 then 2 * (if i = j.1 then 1 else 0) - 1
    else 1 - 2 * (if i = j.1 then 1 else 0)
  let d (j : Ω × Bool) : ℝ :=
    (if j.2 then 2*p j.1 - 1 else 1 - 2*p j.1) + 2*ε
  let W (j : Ω × Bool) (x : Fin k → Ω) :=
    iidMass p x * Real.exp (2*ε * ((∑ i, Z j (x i)) - k * d j))
  have mass (x : Fin k → Ω) : 0 ≤ iidMass p x := prod_nonneg fun i _ => hp _
  have big (j : Ω × Bool) (x : Fin k → Ω)
      (h : k * d j ≤ ∑ i, Z j (x i)) : iidMass p x ≤ W j x :=
    le_mul_of_one_le_right (mass x) (Real.one_le_exp_iff.mpr
      (mul_nonneg (by positivity) (sub_nonneg.mpr h)))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have sz : ((univ : Finset (Ω × Bool)).card : ℝ) = 2 * (Fintype.card Ω : ℝ) := by
    simp [mul_comm]
  rw [← sz, show -2 * (k : ℝ) * ε^2 = -((k : ℝ) * (2*ε)^2)/2 by ring]
  refine union_bound univ _ W _ (fun j x => mul_nonneg (mass x) (Real.exp_pos _).le) ?_ ?_
  · intro x hx
    by_cases h : bad x
    · rw [ite_eq_left h]
      obtain ⟨i,hi⟩ := not_forall.mp (mt (ok x) (not_not.mpr h))
      rw [not_le,lt_abs] at hi
      rcases hi with hi | hi
      · refine ⟨(i,true),mem_univ _,big (i,true) x ?_⟩
        have hi' : p i + ε < (∑ j, if x j = i then (1:ℝ) else 0) / k := by linarith
        simp only [Z,d,ite_true,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,← mul_sum]
        linarith only [(lt_div_iff₀ hk').mp hi']
      · refine ⟨(i,false),mem_univ _,big (i,false) x ?_⟩
        have hi' : (∑ j, if x j = i then (1:ℝ) else 0) / k < p i - ε := by linarith
        simp only [Z,d,Bool.false_eq_true,ite_false,sum_sub_distrib,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,← mul_sum]
        linarith only [(div_lt_iff₀ hk').mp hi']
    · simp [h] at hx
  · rintro ⟨i,b⟩ _
    refine iid_gap k p (Z (i,b)) (d (i,b)) (2*ε) ⟨hp,hs⟩ ?_ (by positivity) ?_
    · intro j
      cases b <;> by_cases h : j = i <;> norm_num [Z,h]
    · cases b <;> simp [Z,d,mul_sub,sum_sub_distrib,mul_ite,hs] <;> linarith

end SnpOracleNoise
