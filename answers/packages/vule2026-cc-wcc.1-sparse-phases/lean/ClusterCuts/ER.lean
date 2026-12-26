module

public import ClusterCuts.Interior
public import ClusterCuts.Window

@[expose] public noncomputable section

namespace ClusterCuts

open Filter Finset
open scoped Classical Topology

lemma edge_mem {V : Type} [DecidableEq V] [Fintype V] (r : V → V → Prop) (x y : V) :
    (x,y) ∈ edgeUniverse r ↔ r x y :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

def singleModel (a : ℝ) (ha : 0 < a) : Experiment (fun m => Fin m × Fin m) where
  pool := fun m => edgeUniverse (V := Fin m) (· < ·)
  prob := fun m _ => a * Real.log m / m
  valid := (within_valid _ ha.le).mono (fun _ h _ _ => h)

lemma single_region (a : ℝ) (ha : 0 < a) :
    Region (singleModel a ha) a (fun m => (univ : Finset (Fin m))) where
  size := by simp
  orient := by
    intro m x _ y _ ne
    have edge (x y : Fin m) : (x,y) ∈ (singleModel a ha).pool m ↔ x < y :=
      edge_mem _ x y
    rw [edge, edge]
    omega
  constant := fun _ _ _ _ _ => rfl

theorem er_cut_threshold (a c critical C : ℝ) (k : ℕ → ℝ)
    (a_pos : 0 < a) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1)
    (bounded : ∀ᶠ m in atTop, |k m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => erProbability m a (k m)) atTop
      (nhds (if critical ≤ a then 1 else 0)) := by
  have R := single_region a a_pos
  split
  · rename_i large
    exact (R.strong a_pos k c critical c_pos above root large ⟨C,bounded⟩).limit
  · rename_i small
    exact R.weak a_pos k c critical c_pos above root (lt_of_not_ge small) ⟨C,bounded⟩

lemma window_ratio (c beta C : ℝ) (k : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => k m / Real.log (m:ℝ)) atTop (𝓝 c) := by
  have l := bounded_div_zero (fun m => k m - (c * Real.log (m:ℝ) +
    beta * Real.log (Real.log (m:ℝ)))) _ ⟨C,bounded⟩ logNatTop
  have r := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logNatTop
  have lim := (l.add_const c).add (r.const_mul beta)
  rw [zero_add,mul_zero,add_zero] at lim
  apply lim.congr'
  filter_upwards [logNatTop.eventually (eventually_gt_atTop 0)] with m hm
  simp only [Function.comp_apply, id_eq]
  field_simp
  ring

theorem er_log_window (c critical beta C : ℝ) (k : ℕ → ℝ)
    (c_pos : 0 < c) (above : c < critical) (root : degreeRate c critical = 1)
    (away : beta ≠ 1 / (2 * Real.log (critical / c)))
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => erProbability m critical (k m)) atTop
      (nhds (if beta < 1 / (2 * Real.log (critical / c)) then 1 else 0)) := by
  have pos := c_pos.trans above
  have R := single_region critical pos
  split
  · rename_i lo
    exact (R.high pos k c critical c_pos above root le_rfl (window_ratio c beta C k bounded)
      (degree_window_upper _ _ _ _ _ c_pos above root size_m_one ⟨C,bounded⟩ lo)).limit
  · rename_i hi
    exact R.low pos k (degree_window_lower _ _ _ _ _ c_pos above root size_m_one
      ⟨C,bounded⟩ (lt_of_le_of_ne (le_of_not_gt hi) away.symm))

end ClusterCuts
