module

public import TriangleRegions.Envelope
public import TriangleRegions.ImageClosure

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

theorem Values.fold_excluded {d : Values} {r : ℝ} (h : d.feasible r .closed) (e : d.foldX r) :
    (∀ t, d.feasible t .closed ↔ t = r) ∧ ¬d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  have k := (fold_certificate h e).2
  have j : ¬d.attainable .allowed := by
    intro w
    obtain ⟨t,v⟩ := (chart _ _).mp w
    have a : 0 < d.J t := v.2.2.1
    by_cases i : t = r
    · rw [i,e.1] at a
      exact lt_irrefl _ a
    exact (k t i).not_gt a
  refine ⟨fun t => ⟨fun v => ?_,fun u => u.symm ▸ h⟩,j,(frontier_iff h.1).mpr
    (.inr ⟨(chart _ _).mpr ⟨_,h⟩,?_⟩)⟩
  · exact by_contra fun u => (k t u).not_ge v.2.2.1
  intro w
  obtain ⟨t,v⟩ := (chart _ _).mp w
  exact j ((chart _ _).mpr ⟨_,v.allowed⟩)

theorem fold_witness {d : Values} (e : d = (7/8,3/8,3/8,11/32,11/32,1/8)) :
    d.feasible 3 .closed ∧ d.foldX 3 ∧
    (∀ i : Face, d.face i 3 = 0 ↔ i = .stemX) ∧ ¬d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  have v : d.ratios = (1/21,1/21,1/9) := by
    norm_num [e,Values.ratios,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz]
  have w : d.feasible 3 .closed ∧ d.foldX 3 := by
    simp only [Values.feasible,Values.foldX,Values.J,Values.Z,v]
    norm_num [e,Values.Y,Values.pos,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
      Ratio.feasible,Ratio.regular,Ratio.valid,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,
      Ratio.D,Ratio.A,Ratio.F,Ratio.a,Ratio.b,Ratio.u,Mode.lower,Mode.upper]
  refine ⟨w.1,w.2,?_,(Values.fold_excluded w.1 w.2).2⟩
  intro i
  cases i with
  | hybrid j =>
    cases j <;> norm_num [Values.face,v,Ratio.edge,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,
      Ratio.D,Ratio.A,Ratio.F,Ratio.a,Ratio.b,Ratio.u]
  | stemX => exact iff_of_true w.2.1 rfl
  | stemY => norm_num [e,Values.face,Values.Y,Values.y]
  | stemZ =>
    simp only [Values.face,Values.Z,v]
    norm_num [e,Values.z,Ratio.A,Ratio.u]

theorem isolated_witness {d : Values} (e : d = (9/16,27/40,27/40,63/160,63/160,81/200)) :
    (∀ r, d.feasible r .allowed ↔ r = 3) ∧ d.attainable .allowed ∧
    d ∈ frontier {z : Values | z.attainable .allowed} := by
  have v : d.ratios = (1/27,1/27,1/9) := by
    norm_num [e,Values.ratios,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz]
  have h : d.feasible 3 .allowed ∧ d.feasible 3 .closed := by
    simp only [Values.feasible,Values.J,Values.Z,v]
    norm_num [e,Values.Y,Values.pos,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
      Ratio.feasible,Ratio.regular,Ratio.valid,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,
      Ratio.D,Ratio.A,Ratio.F,Ratio.a,Ratio.b,Ratio.u,Mode.lower,Mode.upper]
  have unique (r : ℝ) (a : d.feasible r .allowed) : r = 3 := by
    have y : 0 < d.Y r := a.2.2.2.1
    have z : 0 < d.Z r := a.2.2.2.2
    have i : 0 ≤ d.ratios.E₁ r := a.2.1.2.2.1
    have j : 0 ≤ d.ratios.E₂ r := a.2.1.2.2.2.2
    unfold Values.Y at y
    unfold Values.Z at z
    rw [v] at z i j
    simp only [Ratio.E₁,Ratio.E₂,Ratio.D,Ratio.A,Ratio.a,Ratio.b,Ratio.u] at z i j
    rw [e] at y z
    simp only [Values.y,Values.z] at y z
    rcases lt_trichotomy r 3 with a|a|a
    · linarith [mul_neg_of_neg_of_pos (sub_neg.mpr a) (show 0 < 2*r-3 by linarith)]
    · exact a
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr a) (show r-6 < 0 by linarith)]
  refine ⟨fun r => ⟨unique r,fun k => k.symm ▸ h.1⟩,(Values.chart _ _).mpr ⟨3,h.1⟩,
    (Values.frontier_iff h.1.1).mpr (.inr ⟨(Values.chart _ _).mpr ⟨3,h.2⟩,?_⟩)⟩
  intro a
  obtain ⟨r,s⟩ := (Values.chart _ _).mp a
  have u : 0 < d.ratios.E₁ r := s.2.1.2.2.1
  rw [unique r s.allowed,v] at u
  norm_num [Ratio.E₁,Ratio.D,Ratio.A,Ratio.a,Ratio.b,Ratio.u] at u

theorem sharp_frontier :
    ∃ p : Params, p.valid .strict ∧
      p.observe = (1/2,1/2,1/2,24/91,12/49,22/91) ∧ identifiable p ∧
      boundary (fun q : Params => q.valid .allowed) identifiable p := by
  let d : Values := (1/2,1/2,1/2,24/91,12/49,22/91)
  have x : d.ratios = (5/91,-1/49,3/91) := by
    norm_num [d,Values.ratios,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz]
  have y : d.swapY.ratios = (5/91,-3/91,1/49) := by
    rw [d.swappedY,x]
    norm_num [Ratio.a,Ratio.b,Ratio.u]
  have Y : ¬ d.swapY.attainable .allowed := by
    intro h
    obtain ⟨r,s⟩ := (Values.chart _ _).mp h
    have o := s.2.1.1.2.1
    have i := Mode.upper_nonneg s.2.1.2.2.1
    have n : 0 < d.swapY.ratios.N₂ r := s.2.1.2.2.2.1
    rw [y] at i n
    simp only [Ratio.E₁,Ratio.N₂,Ratio.D,Ratio.F,Ratio.A,Ratio.a,Ratio.b,Ratio.u] at i n
    have j : 0 ≤ r-7 := nonneg_of_mul_nonneg_left
      (show 0 ≤ (r-7)*(5*r+42) by linarith) (by positivity)
    linarith [mul_nonneg j (show 0 ≤ 5*r^2+46*r+329 by positivity)]
  have Z : ¬ d.swapZ.attainable .allowed := by
    intro h
    obtain ⟨_,s⟩ := (Values.chart _ _).mp h
    have n := s.2.1.1.1.1
    rw [show d.swapZ.ratios.u = -d.swapY.ratios.a from (neg_sub _ _).symm,y] at n
    exact n.not_ge (neg_nonpos.mpr (by change (0:ℝ) ≤ 5/91; positivity))
  have closed : d.swapY.feasible 7 .closed := by
    unfold Values.feasible Values.J Values.Y Values.Z
    rw [y]
    rw [show d.swapY = (1/2,1/2,1/2,24/91,22/91,12/49) from rfl]
    norm_num [Values.pos,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,
      Ratio.feasible,Ratio.regular,Ratio.valid,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,
      Ratio.D,Ratio.A,Ratio.F,Ratio.a,Ratio.b,Ratio.u,Mode.lower,Mode.upper]
  have s : d.feasible 5 .strict := by
    norm_num [d,Values.feasible,Values.J,Values.Y,Values.Z,Values.pos,Values.ratios,
      Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,Ratio.feasible,Ratio.regular,
      Ratio.valid,Ratio.N₁,Ratio.N₂,Ratio.E₁,Ratio.E₂,Ratio.D,Ratio.A,Ratio.F,Ratio.a,
      Ratio.b,Ratio.u,Mode.lower,Mode.upper]
  have i : identifiable (d.lift 5) := by
    unfold identifiable
    rw [s.inverse.1]
    exact ⟨Y,Z⟩
  refine ⟨_,s.lift_valid,s.inverse.1,i,(parameter_frontier _).mpr ⟨s.allowed.lift_valid,i,.inl ?_⟩⟩
  rw [s.inverse.1]
  exact (Values.chart _ _).mpr ⟨7,closed⟩

end TriangleRegions
