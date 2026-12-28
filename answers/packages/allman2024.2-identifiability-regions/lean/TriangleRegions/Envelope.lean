module

public import TriangleRegions.Boundary

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

variable {d : Values} {r : ℝ}

theorem Values.envelope (s : d.pos) (h : d ∈ frontier {e : Values | e.attainable .allowed}) :
    d.ratios = (0,0,0) ∨
      ∃ r, d.feasible r .closed ∧ (collision d.face r ∨ d.foldX r) := by
  by_cases nz : d.ratios = (0,0,0)
  · exact .inl nz
  right
  obtain ⟨r,t⟩ := (chart _ _).mp ((limit_iff s nz).mp h.1)
  refine ⟨r,t,?_⟩
  by_contra! sep
  obtain ⟨w,k⟩ := (t.perturb sep.1 sep.2).exists
  apply h.2
  exact mem_interior_iff_mem_nhds.mpr (k.near.mono
    fun e a => (chart e _).mpr ⟨w,a.allowed⟩)

theorem Values.fold_certificate (h : d.feasible r .closed) (e : d.foldX r) :
    (d.ratios.u-d.x*(d.ratios.a+d.ratios.b))^2 =
        4*d.x^2*d.ratios.a*d.ratios.u*d.ratios.b ∧
    ∀ t : ℝ, t ≠ r → d.J t < 0 := by
  obtain ⟨j,b⟩ := e
  have s := h.2.1.1
  have o := s.2.1
  have u := s.1.1
  have x := h.1.1
  have a : 0 < d.ratios.a := by
    have m := s.2.2
    have y := s.1.A_pos o
    unfold Ratio.D at m
    rw [← b] at m
    exact pos_of_mul_pos_left (show 0 < d.ratios.a*
      (r*d.ratios.A r+d.ratios.u*r^2*(1+r)) by linarith) (by positivity)
  unfold J Ratio.D Ratio.A at j
  have l : d.ratios.u-d.x*(d.ratios.a+d.ratios.b) = 2*d.x*d.ratios.a*d.ratios.u*r := by
    apply mul_right_cancel₀ o.ne'
    linear_combination j-d.x*b
  constructor
  · rw [l,←b]
    ring
  intro t ne
  have id : d.J t = -(d.x*d.ratios.a*d.ratios.u)*(t-r)^2 := by
    unfold J Ratio.D Ratio.A
    linear_combination t*l+d.x*b
  rw [id]
  exact mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr ne))

theorem constant_off_boundary {X : Type} [TopologicalSpace X] {s : Set X} {domain test : X → Prop}
    (h : IsPreconnected s) (v : ∀ p ∈ s, domain p)
    (avoid : ∀ p ∈ s, ¬ boundary domain test p) :
    (∀ p ∈ s, test p) ∨ (∀ p ∈ s, ¬ test p) := by
  have cover : s ⊆ closure {p | domain p ∧ test p} ∪ closure {p | domain p ∧ ¬ test p} := by
    intro p a
    by_cases k : test p
    · exact .inl (subset_closure ⟨v p a,k⟩)
    exact .inr (subset_closure ⟨v p a,k⟩)
  have sep : s ∩ (closure {p | domain p ∧ test p} ∩ closure {p | domain p ∧ ¬ test p}) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro p ⟨a,b⟩
    exact avoid p a ⟨v p a,b⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp h _ _ isClosed_closure
      isClosed_closure cover sep with a|b
  · left
    intro p hp
    by_contra n
    exact avoid p hp ⟨v p hp,a hp,subset_closure ⟨v p hp,n⟩⟩
  right
  intro p hp k
  exact avoid p hp ⟨v p hp,subset_closure ⟨v p hp,k⟩,b hp⟩

theorem parameter_components {s : Set Params} (h : IsPreconnected s)
    (v : ∀ p ∈ s, p.valid .allowed)
    (y : ∀ p ∈ s, ∀ r, p.observe.swapY.feasible r .closed → ¬ collision p.observe.swapY.face r)
    (z : ∀ p ∈ s, ∀ r, p.observe.swapZ.feasible r .closed → ¬ collision p.observe.swapZ.face r) :
    (∀ p ∈ s, identifiable p) ∨ (∀ p ∈ s, ¬ identifiable p) := by
  apply constant_off_boundary h v
  intro p hp b
  rcases parameter_collision b with ⟨r,a,c⟩|⟨r,a,c⟩
  · exact y p hp r a c
  exact z p hp r a c

end TriangleRegions
