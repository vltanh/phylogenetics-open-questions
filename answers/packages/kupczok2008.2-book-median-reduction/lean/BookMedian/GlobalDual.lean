import BookMedian.GlobalMedian

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]

-- BEGIN AXIS DUAL DEFINITIONS
def axisDot (g x : Vec E) : ℝ := ∑ e, g e * x e

def CompatibleAxes (bad : E → E → Prop) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, ¬ bad e f

def AxisDualFeasible (bad : E → E → Prop) (weight : I → ℝ) (g : I → Vec E) : Prop :=
  (∀ e, ∑ i, g i e = 0) ∧
    ∀ i S, CompatibleAxes bad S → ∑ e ∈ S, (g i e) ^ 2 ≤ (weight i) ^ 2

def axisDualValue (data : I → Vec E) (g : I → Vec E) : ℝ :=
  -(∑ i, axisDot (g i) (data i))
-- END AXIS DUAL DEFINITIONS

theorem eNorm_sub_comm (x y : Vec E) : eNorm (x - y) = eNorm (y - x) := by
  unfold eNorm
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.sub_apply]
  ring

theorem axisDot_sub (g x y : Vec E) : axisDot g (x - y) = axisDot g x - axisDot g y := by
  simp [axisDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem segment_axis_bound {bad : E → E → Prop} {x y g : Vec E} {w : ℝ}
    (hw : 0 ≤ w) (hxy : SegmentCompatible bad x y)
    (hg : ∀ S, CompatibleAxes bad S → ∑ e ∈ S, (g e) ^ 2 ≤ w ^ 2) :
    axisDot g (x - y) ≤ w * eNorm (y - x) := by
  classical
  let S : Finset E := Finset.univ.filter fun e => x e ≠ 0 ∨ y e ≠ 0
  let a : Vec E := fun e => if e ∈ S then g e else 0
  have hS : CompatibleAxes bad S := by
    intro e he f hf hef
    have he' : x e ≠ 0 ∨ y e ≠ 0 := (Finset.mem_filter.1 he).2
    have hf' : x f ≠ 0 ∨ y f ≠ 0 := (Finset.mem_filter.1 hf).2
    rcases hxy e f hef with hz | hz
    · exact he'.elim (fun h => h hz.1) (fun h => h hz.2)
    · exact hf'.elim (fun h => h hz.1) (fun h => h hz.2)
  have ha : (∑ e, (a e) ^ 2) ≤ w ^ 2 := by
    have heq : (∑ e, (a e) ^ 2) = ∑ e ∈ S, (g e) ^ 2 := by
      simp only [a, ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [← Finset.sum_filter]
      simp
    rw [heq]
    exact hg S hS
  have heq : (∑ e, a e * (x e - y e)) = axisDot g (x - y) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ S
    · simp [a, he]
    · have hz : x e = 0 ∧ y e = 0 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] using he
      simp [a, he, hz.1, hz.2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun e => x e - y e)
  rw [heq] at hcs
  have hnorm := eNorm_sq (x - y)
  simp only [Pi.sub_apply] at hnorm
  have hb : axisDot g (x - y) ^ 2 ≤ (w * eNorm (x - y)) ^ 2 := by
    calc
      axisDot g (x - y) ^ 2 ≤ (∑ e, (a e) ^ 2) * ∑ e, (x e - y e) ^ 2 := hcs
      _ ≤ w ^ 2 * ∑ e, (x e - y e) ^ 2 :=
        mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (w * eNorm (x - y)) ^ 2 := by rw [mul_pow, hnorm]
  have h := le_of_sq_le_sq hb (mul_nonneg hw (eNorm_nonneg _))
  simpa only [eNorm_sub_comm x y] using h

theorem walk_axis_bound {bad : E → E → Prop} {n : ℕ} (p : Walk bad n)
    (g : Vec E) (w : ℝ) (hw : 0 ≤ w)
    (hg : ∀ S, CompatibleAxes bad S → ∑ e ∈ S, (g e) ^ 2 ≤ w ^ 2) :
    axisDot g p.start - axisDot g p.finish ≤ w * p.length := by
  have ht : (∑ t : Fin n, axisDot g (p.vertex t.castSucc - p.vertex t.succ)) =
      axisDot g p.start - axisDot g p.finish := by
    simp_rw [axisDot_sub]
    rw [Finset.sum_sub_distrib]
    have h0 := Fin.sum_univ_succ (fun t => axisDot g (p.vertex t))
    have h1 := Fin.sum_univ_castSucc (fun t => axisDot g (p.vertex t))
    change _ = axisDot g (p.vertex 0) - axisDot g (p.vertex (Fin.last n))
    linarith
  rw [← ht]
  unfold Walk.length
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => segment_axis_bound hw (p.compatible t) hg

theorem intrinsic_axis_bound {bad : E → E → Prop} {x y g : Vec E} {w : ℝ}
    (hx : Admissible bad x) (hy : Admissible bad y) (hw : 0 ≤ w)
    (hg : ∀ S, CompatibleAxes bad S → ∑ e ∈ S, (g e) ^ 2 ≤ w ^ 2) :
    axisDot g x - axisDot g y ≤ w * intrinsic bad x y := by
  rcases hw.eq_or_lt with hw0 | hwpos
  · have h := walk_axis_bound (coneWalk x y hx hy) g w hw hg
    simpa [hw0.symm, Walk.start, Walk.finish, coneWalk] using h
  · have h : (axisDot g x - axisDot g y) / w ≤ intrinsic bad x y := by
      apply le_csInf (pathLengths_nonempty hx hy)
      rintro r ⟨n, p, hp0, hp1, rfl⟩
      apply (div_le_iff₀ hwpos).2
      have hp := walk_axis_bound p g w hw hg
      rw [hp0, hp1] at hp
      simpa [mul_comm] using hp
    have h' := (div_le_iff₀ hwpos).1 h
    simpa [mul_comm] using h'

/-- A finite exact global lower certificate.  Its support-norm checks may
be exponential; they are separate from constructing the polynomial MISOCP. -/
theorem axis_dual_lower {bad : E → E → Prop} {data : I → Vec E} {weight : I → ℝ}
    {g : I → Vec E} (hw : ∀ i, 0 ≤ weight i)
    (hd : ∀ i, Admissible bad (data i)) (hg : AxisDualFeasible bad weight g)
    (x : Vec E) (hx : Admissible bad x) :
    axisDualValue data g ≤ medianLoss bad data weight x := by
  have hcancel : (∑ i, axisDot (g i) x) = 0 := by
    unfold axisDot
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hg.1]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    intrinsic_axis_bound hx (hd i) (hw i) (hg.2 i)
  rw [Finset.sum_sub_distrib, hcancel, zero_sub] at h
  exact h

theorem axis_dual_optimum [Nonempty I] {bad : E → E → Prop} {data : I → Vec E}
    {weight : I → ℝ} {M : Vec E} {L : ℕ} {z : Masks E I L} {s : State E I L}
    {g : I → Vec E} (hL : 0 < L) (hw : ∀ i, 0 ≤ weight i)
    (hd : ∀ i, Admissible bad (data i)) (hg : AxisDualFeasible bad weight g)
    (hs : Feasible bad data M L z s) (he : objective weight s = axisDualValue data g) :
    IsGlobalMedian bad data weight (center s) ∧
      medianLoss bad data weight (center s) = objective weight s := by
  have hx := feasible_center_admissible hL hs
  have hu := program_sound hw hs
  have hl := axis_dual_lower hw hd hg (center s) hx
  have hvalue : medianLoss bad data weight (center s) = objective weight s := by
    rw [← he] at hl
    exact le_antisymm hu hl
  refine ⟨⟨hx, ?_⟩, hvalue⟩
  intro y hy
  rw [hvalue, he]
  exact axis_dual_lower hw hd hg y hy

end BookMedian.Global
end
