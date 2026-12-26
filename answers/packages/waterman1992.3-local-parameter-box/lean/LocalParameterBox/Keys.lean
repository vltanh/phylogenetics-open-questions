module
public import LocalParameterBox.Defs
public section
noncomputable section
namespace LocalParameterBox
open Set Filter
open scoped Topology

theorem perturb_value (s : Plane) (m p : V) (t : ℝ) :
    val s (pert m p t) = val s p + t * dot s.slope (m-p) +
      s.slope 0*t^2 + s.slope 1*t^3 + s.slope 2*t^4 := by
  simp [val, pert, dot, Fin.sum_univ_succ, Pi.sub_apply]
  ring

theorem greater_lex (x y : Fin 5 → ℝ) :
    greater x y ↔ toLex y < toLex x := by
  change greater x y ↔ Pi.Lex (· < ·) (· < ·) y x
  simp only [greater, Pi.Lex, eq_comm]

theorem key_injective (m p : V) : Function.Injective (key m p) := by
  intro a b h
  have slopes : a.slope = b.slope := by
    funext i
    fin_cases i
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4
  have h0 : val a p = val b p := congrFun h 0
  have bases : a.base = b.base := by
    unfold val at h0
    rwa [slopes, add_left_inj] at h0
  cases a
  cases b
  congr

theorem wins_optimal {A : Finset Plane} {m p : V} {s : Plane} (h : wins m p A s) :
    optimal A s p := by
  refine ⟨h.1, fun q hq => ?_⟩
  by_contra! he
  apply h.2 q hq
  refine ⟨0, fun j hj => ?_, he⟩
  exact (not_lt_of_ge (Fin.zero_le j) hj).elim

theorem exists_wins (A : Finset Plane) (hA : A.Nonempty) (m p : V) :
    ∃ s, wins m p A s := by
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image A (fun q => toLex (key m p q)) hA
  exact ⟨s,hs,fun q hq => (not_lt_of_ge (hmax q hq)) ∘ (greater_lex _ _).mp⟩

private theorem prior_coefficient_positive (c : Fin 5 → ℝ) (i : Fin 5)
    (h0 : ∀ j < i, c j = 0) (hi : 0 < c i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ j, c j * t^j.val := by
  let Q (t : ℝ) := ∑ j : Fin 5, if j < i then 0 else c j * t^(j.val-i.val)
  have hcont : Continuous Q := by
    unfold Q
    exact continuous_finsetSum _ (fun j _ => by split <;> fun_prop)
  have hval : Q 0 = c i := by
    unfold Q
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      by_cases h : j < i
      · simp [h]
      · have hi' : i.val < j.val := lt_of_le_of_ne (le_of_not_gt h)
          (fun h => hj (Fin.ext h.symm))
        have hp : j.val-i.val ≠ 0 := Nat.sub_ne_zero_of_lt hi'
        simp [h, zero_pow hp]
    · simp
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < Q t := by
    have h : Tendsto Q (𝓝 0) (𝓝 (Q 0)) := hcont.continuousAt
    exact h.eventually (Ioi_mem_nhds (hval.symm ▸ hi))
  have hrep (t : ℝ) : (∑ j : Fin 5, c j*t^j.val) = t^i.val * Q t := by
    unfold Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < i
    · simp [h,h0 j h]
    · have he : j.val = i.val+(j.val-i.val) :=
        (Nat.add_sub_of_le (le_of_not_gt h)).symm
      simp only [h, ite_false]
      nth_rw 1 [he]
      rw [pow_add]
      ring
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,tpos] with t hq ht
  rw [hrep]
  exact mul_pos (pow_pos ht _) hq

private theorem key_expansion (m p : V) (s : Plane) (t : ℝ) :
    val s (pert m p t) = ∑ i : Fin 5, (key m p s i)*t^i.val := by
  rw [perturb_value]
  simp [key, Fin.sum_univ_succ]
  ring

theorem perturb_strict (m p : V) (s q : Plane)
    (h : greater (key m p s) (key m p q)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, val q (pert m p t) < val s (pert m p t) := by
  obtain ⟨i,prior,positive⟩ := h
  let c (j : Fin 5) := key m p s j-key m p q j
  have hsign := prior_coefficient_positive c i (fun j hj => sub_eq_zero.mpr (prior j hj))
    (sub_pos.mpr positive)
  filter_upwards [hsign] with t ht
  rw [key_expansion, key_expansion, ← sub_pos]
  simp only [c, sub_mul, Finset.sum_sub_distrib] at ht
  exact ht

end LocalParameterBox
