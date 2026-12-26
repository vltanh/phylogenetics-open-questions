module
public import PairBands.Defs
public noncomputable section
namespace PairBands
open scoped BigOperators

theorem weak_duality {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z) :
    (∑ h, x h * gain h) ≤ ∑ e, z e := by
  classical
  calc
    (∑ h, x h * gain h) ≤ ∑ h, x h * (∑ e ∈ block h, z e) :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hz.2 h) (hx.1 h)
    _ = ∑ h, ∑ e, if e ∈ block h then x h * z e else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      simp
    _ = ∑ e, (∑ h, if e ∈ block h then x h else 0) * z e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _
      split <;> simp_all
    _ ≤ ∑ e, z e := Finset.sum_le_sum fun e _ => by
      simpa using mul_le_mul_of_nonneg_right (hx.2 e) (hz.1 e)

theorem scalar_cap {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (e : E) (U : ℝ) (away : ∀ h, e ∉ block h)
    (hx : Packed block x) (hz : Covers block gain (fun f => c f-p f))
    (budget : ∑ f, c f ≤ U) :
    c e ≤ U - (∑ f ∈ Finset.univ.erase e, p f) - ∑ h, x h*gain h := by
  classical
  let z : E → ℝ := fun f => if f=e then 0 else c f-p f
  have cover : Covers block gain z := by
    constructor
    · intro f; by_cases hf : f=e <;> simp [z,hf,hz.1]
    · intro h
      apply le_trans (hz.2 h)
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro f hf
      have hfe : f ≠ e := by
        intro heq
        subst f
        exact away h hf
      simp [z, hfe]
  have bound := weak_duality block gain x z hx cover
  have zz : (∑ f, z f) = ∑ f ∈ Finset.univ.erase e, (c f - p f) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
    simp only [z,if_pos,add_zero]
    apply Finset.sum_congr rfl
    intro f hf; simp [Finset.ne_of_mem_erase hf]
  rw [zz, Finset.sum_sub_distrib] at bound
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)] at budget
  linarith

theorem cell_bound {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e)) :
    (∑ e, p e) + (∑ h, x h*gain h) ≤ ∑ e, c e := by
  have h := weak_duality block gain x (fun e => c e-p e) hx hz
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem exclusion {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (p c : E → ℝ) (U : ℝ)
    (hx : Packed block x) (hz : Covers block gain (fun e => c e-p e))
    (strict : U < (∑ e, p e) + ∑ h, x h*gain h) : U < ∑ e, c e := by
  exact lt_of_lt_of_le strict (cell_bound block gain x p c hx hz)

theorem optimal_certificate {E H : Type*} [Fintype E] [Fintype H] [DecidableEq E]
    (block : H → Finset E) (gain x : H → ℝ) (z : E → ℝ)
    (hx : Packed block x) (hz : Covers block gain z)
    (equal : (∑ h, x h*gain h) = ∑ e, z e) :
    (∀ x' : H → ℝ, Packed block x' → (∑ h, x' h*gain h) ≤ ∑ h, x h*gain h) ∧
    (∀ z' : E → ℝ, Covers block gain z' → (∑ e, z e) ≤ ∑ e, z' e) := by
  constructor
  · intro x' hx'; rw [equal]; exact weak_duality block gain x' z hx' hz
  · intro z' hz'; rw [← equal]; exact weak_duality block gain x z' hx hz'

/-- A minimum-through-a-vertex identity on any path model with independent prefix and suffix minima. -/
theorem prefix_suffix («prefix» suffix : Set ℝ) (a b : ℝ)
    (ha : IsLeast «prefix» a) (hb : IsLeast suffix b) :
    IsLeast {x : ℝ | ∃ u ∈ «prefix», ∃ v ∈ suffix, x=u+v} (a+b) := by
  constructor
  · exact ⟨a,ha.1,b,hb.1,rfl⟩
  · rintro x ⟨u,hu,v,hv,rfl⟩; exact add_le_add (ha.2 hu) (hb.2 hv)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem scalar_instance : optimum [[false],[true],[false,false],[false,true]] = some 8 ∧
    optimum [[false],[true],[false,true]] = some 4 ∧
    optimum [[false],[false,false]] = some 1 := by decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem cell_instance :
    let w := [[false],[true],[false,true],[false,true,false]]
    let triple := [[false],[false,true],[false,true,false]]
    let pair := [[false],[false,true,false]]
    optimum w = some 9 ∧ via w 0 3 0 1 = some 10 ∧ optimum triple = some 4 ∧
      via triple 0 2 0 1 = some 6 ∧ optimum pair = some 2 ∧ via pair 0 1 0 1 = some 2 := by
  decide +kernel

theorem fractional_gap (x y z : ℝ) (hxy : x+y≤1) (hxz : x+z≤1) (hyz : y+z≤1) :
    x+y+z≤3/2 ∧ (1/2:ℝ)+1/2+1/2=3/2 := by constructor <;> linarith
end PairBands
