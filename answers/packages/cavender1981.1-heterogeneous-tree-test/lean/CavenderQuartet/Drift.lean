module
public import CavenderQuartet.Laws
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


open Filter Topology

lemma driftTotal (z : Pattern) (d : ℝ) : ∑ x, drift z d x = 1 := by
  unfold drift redraw
  rw [total (b := fun (u : Bool × Bool) i =>
    d * sign (if side .split12 i then u.1 else u.2) + (1-d)*((1-d)*sign (z i)))]
  norm_num [Fintype.sum_prod_type,kernel,sign]

lemma driftCont (z x : Pattern) : Continuous (fun d => drift z d x) := by
  unfold drift redraw
  fun_prop

lemma driftZero (z x : Pattern) : drift z 0 x = if z = x then 1 else 0 := by
  have point (u v w : Bool) : redraw ((1-0)*sign u) 0 v w =
      if u = w then 1 else 0 := by
    cases u <;> cases w <;> norm_num [redraw,sign]
  unfold drift
  simp_rw [point]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, mem_univ,
    forall_const, ← funext_iff]
  split <;> norm_num [Fintype.sum_prod_type,kernel,sign]

theorem drift_law (z : Pattern) (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    isLaw (drift z d) ∧ ∀ x, 0 < drift z d x := by
  have hp (x : Pattern) : 0 < drift z d x := by
    have pos (u v w : Bool) : 0 < redraw ((1-d)*sign u) d v w := by
      cases u <;> cases v <;> cases w <;> norm_num [redraw,sign] <;>
        nlinarith [hd.1,hd.2,mul_pos hd.1 (sub_pos.mpr hd.2)]
    apply sum_pos _ univ_nonempty
    intro u _
    apply mul_pos _ (prod_pos (fun i _ => pos _ _ _))
    rcases u with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [kernel,sign]
  exact ⟨⟨fun x => (hp x).le,driftTotal z d⟩,hp⟩

lemma displacedTotal (z : Pattern) (d : ℝ) : ∑ x, displaced z d x = 1 := by
  unfold displaced redraw
  rw [total (b := fun (u : Bool × Bool) i =>
    (if z i then 1-d else d) * sign (if side .split12 i then u.1 else u.2) +
    (1-(if z i then 1-d else d))*(d-1))]
  norm_num [Fintype.sum_prod_type,sign]
  ring

lemma displacedZero (z x : Pattern) : displaced z 0 x = if z = x then 1 else 0 := by
  have point (u w : Bool) : redraw (0-1) (if u then 1-0 else 0) true w =
      if u = w then 1 else 0 := by
    cases u <;> cases w <;> norm_num [redraw,sign]
  have he : displaced z 0 x =
      ∏ i, redraw (0-1) (if z i then 1-0 else 0) true (x i) := by
    unfold displaced
    norm_num [Fintype.sum_prod_type,redraw,sign]
  rw [he]
  simp_rw [point]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, mem_univ,
    forall_const, ← funext_iff]

theorem displaced_law (z : Pattern) (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
    isLaw (displaced z d) ∧ ∀ x, 0 < displaced z d x := by
  have pos (f : ℝ) (hf : f ∈ Set.Ioo (0:ℝ) 1) (v w : Bool) :
      0 < redraw (d-1) f v w := by
    cases v <;> cases w <;> norm_num [redraw,sign] <;>
      nlinarith [hf.1,hf.2,hd.1,hd.2,mul_pos hd.1 (sub_pos.mpr hf.2),
        mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr hf.2)]
  have hc : 1-d ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hd.2,sub_lt_self _ hd.1⟩
  have hp (x : Pattern) : 0 < displaced z d x := by
    apply sum_pos _ univ_nonempty
    intro u _
    apply mul_pos _ (prod_pos (fun i _ => pos _ (by split; exact hc; exact hd) _ _))
    apply mul_pos _ (pos _ hc _ _)
    cases u.1 <;> norm_num [sign] <;> linarith [hd.1,hd.2]
  exact ⟨⟨fun x => (hp x).le,displacedTotal z d⟩,hp⟩

variable (rootOnly : Bool)

lemma familyCont (z x : Pattern) : Continuous (fun d => family rootOnly z d x) := by
  cases rootOnly
  · exact driftCont z x
  · change Continuous (fun d => displaced z d x)
    have aux (i : Fin 4) : Continuous (fun d : ℝ => if z i then 1-d else d) := by
      by_cases h : z i <;> simp [h] <;> fun_prop
    unfold displaced redraw
    fun_prop

lemma familyZero (z x : Pattern) : family rootOnly z 0 x = if z = x then 1 else 0 := by
  cases rootOnly
  · exact driftZero z x
  · exact displacedZero z x

lemma familyTotal (z : Pattern) (d : ℝ) : ∑ x, family rootOnly z d x = 1 := by
  cases rootOnly
  · exact driftTotal z d
  · exact displacedTotal z d

theorem pointwise_limit (rootOnly : Bool) {n : ℕ} (test : (Fin n → Pattern) → ℝ) (a : ℝ)
    (level : ∀ (z : Fin n → Pattern) (d : ℝ), d ∈ Set.Ioo (0:ℝ) 1 →
      randomizedRisk (fun i => family rootOnly (z i) d) test ≤ a) :
    ∀ z, test z ≤ a := by
  intro z
  let f := fun d => randomizedRisk (fun i => family rootOnly (z i) d) test
  have hc : Continuous f := by
    unfold f randomizedRisk
    exact continuous_finsetSum _ (fun x _ =>
      (continuous_finsetProd _ (fun i _ => familyCont rootOnly _ _)).mul continuous_const)
  have hf : f 0 = test z := by
    simp only [f,randomizedRisk,familyZero,Finset.prod_ite_zero,Finset.prod_const_one,
      mem_univ,forall_const,← funext_iff]
    simp [ite_mul]
  rw [← hf]
  apply le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with d hd
  exact level z d hd

end CavenderQuartet
