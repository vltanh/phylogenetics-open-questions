module

public import TriangleRegions.Envelope
public import TriangleRegions.RatioFrontier

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

theorem Ratio.positive_shift {v : Ratio} {m : Mode} (h : v.attainable m) : 0 < v.a ∨ 0 < v.b := by
  obtain ⟨r,s⟩ := (chart _ _).mp h
  have o := s.1.2.1
  have a := s.1.1.A_pos o
  have d := s.1.2.2
  unfold D at d
  by_contra! n
  exact d.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg n.1 o.le) a.le)
    (mul_nonpos_of_nonpos_of_nonneg n.2 (by positivity)))

theorem Ratio.exclusion {m : Mode} :
    ¬ Ratio.attainable (15/289,-9/289,6/289) m := by
  intro h
  obtain ⟨r,s⟩ := (chart _ _).mp h
  have n := Mode.lower_nonneg s.2.2.2.1
  have e := Mode.upper_nonneg s.2.2.1
  simp only [N₂,E₁,D,A,F,a,b,u] at n e
  have o := s.1.2.1
  have r₀ : 15/2 < r := by nlinarith
  have r₂ : 289 ≤ 5*r^2 := by linarith
  linarith [mul_le_mul_of_nonneg_left r₂ o.le]

theorem Values.sign_example (d : Values) (y : d.swapY.ratios = (15/289,-9/289,6/289)) :
    ¬ d.swapY.attainable .allowed := by
  rintro ⟨q,h,t⟩
  exact Ratio.exclusion (m:=.allowed) ⟨q.cycle,h.1,h.ratios.symm.trans
    (congrArg Values.ratios t |>.trans y)⟩

theorem Values.neg_example (d : Values) (n : d.swapZ.ratios.u ≤ 0) :
    ¬ d.swapZ.attainable .allowed := by
  intro z
  obtain ⟨_,s⟩ := (Values.chart _ _).mp z
  exact s.2.1.1.1.1.not_ge n

theorem Values.pos_example (d : Values) (y : d.swapY.ratios = (15/289,-9/289,6/289)) :
    2/3 < 1+d.swapY.ratios.a ∧ 2/3 < 1+d.swapY.ratios.b ∧
    0 < d.swapY.ratios.u ∧ 0 < d.swapY.ratios.a+d.swapY.ratios.b+2*d.swapY.ratios.u := by
  rw [y]
  norm_num [Ratio.a,Ratio.b,Ratio.u]

namespace SignTest

def p : Params := ((1/2,7/10,9/10,1/5),3/5,3/10,3/10)
def d : Values := (51/100,51/200,51/200,171/1250,2547/20000,63/1000)

theorem data : p.observe = d := by
  norm_num [p,d,Params.observe,Params.cycle,Params.x,Params.y,Params.z,
    Cycle.K,Cycle.P,Cycle.Q,Cycle.M,Cycle.N,Cycle.U,Cycle.V,Cycle.mix,
    Cycle.g,Cycle.x,Cycle.h,Cycle.k]

theorem X : d.ratios = (15/289,-6/289,9/289) := by
  norm_num [d,Values.ratios,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz]

theorem Y : d.swapY.ratios = (15/289,-9/289,6/289) := by
  rw [d.swappedY,X]
  norm_num [Ratio.a,Ratio.b,Ratio.u]

theorem Z : d.swapZ.ratios.u ≤ 0 := by
  rw [show d.swapZ.ratios.u = -d.swapY.ratios.a from (neg_sub _ _).symm,Y]
  exact neg_nonpos.mpr (by change (0:ℝ) ≤ 15/289; positivity)

theorem valid : p.valid .allowed := by
  norm_num [p,Params.valid,Params.cycle,Params.stem,Params.x,Params.y,Params.z,Cycle.valid,
    Cycle.proper,Cycle.g,Cycle.x,Cycle.h,Cycle.k,Mode.lower,Mode.upper]

end SignTest

open SignTest in
theorem published_tests :
    ∃ p : Params, p.valid .allowed ∧ identifiable p ∧
      p.observe.ratios = (15/289,-6/289,9/289) ∧
      p.observe.swapY.ratios = (15/289,-9/289,6/289) ∧
      p.observe.swapY.y < 1 ∧ p.observe.swapY.z < 1 ∧
      2/3 < 1+p.observe.swapY.ratios.a ∧ 2/3 < 1+p.observe.swapY.ratios.b ∧
      0 < p.observe.swapY.ratios.u ∧
      0 < p.observe.swapY.ratios.a+p.observe.swapY.ratios.b+2*p.observe.swapY.ratios.u := by
  refine ⟨p,valid,?_⟩
  unfold identifiable
  rw [data]
  refine ⟨⟨d.sign_example Y,d.neg_example Z⟩,X,Y,?_,?_,d.pos_example Y⟩
  · change (51:ℝ)/100 < 1
    norm_num
  change (51:ℝ)/200 < 1
  norm_num

end TriangleRegions
