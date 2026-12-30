module

public import TriangleRegions.ImageInterior
public import TriangleRegions.Closure

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

namespace Params

variable {p : Params} {m : Mode}

theorem valid.mirror (h : p.valid m) : p.mirror.valid m :=
  ⟨Cycle.mirror_valid h.1,h.2.1,h.2.2.2,h.2.2.1⟩

theorem valid.small_odds (h : p.valid m) (j : p.cycle.g ≤ 1-p.cycle.g) :
    p.observe.ratios.u*p.cycle.odds^2 ≤ 1 := by
  rw [h.ratios]
  obtain ⟨i,w,k⟩ := h.1.1.coordinates
  obtain ⟨_,x,y⟩ := Cycle.geometry i w k
  have q := mul_le_mul_of_nonneg_right j
    (h.1.1.ratio.F_pos h.1.1.odds_pos).le
  rw [x,y] at q
  unfold Ratio.A at q
  linarith

theorem zero_bounds (h : p ∈ Icc 0 1) (s : p.observe.pos)
    (e : p.observe.ratios = (0,0,0)) :
    p.observe.x ≤ 1 ∧ p.observe.y ≤ 1 ∧ p.observe.z ≤ 1 := by
  obtain ⟨⟨⟨a,edge,_,_⟩,x,y,z⟩,⟨A,B,C,K⟩,X,Y,Z⟩ := h
  have r : 1-p.observe.yz/(p.observe.y*p.observe.z) = 0 :=
    congrArg Ratio.u e
  have eq := (div_eq_iff (mul_pos s.2.1 s.2.2.1).ne').mp (sub_eq_zero.mp r).symm
  change p.y*p.z*p.cycle.x = 1*(p.y*p.cycle.P*(p.z*p.cycle.Q)) at eq
  have prod : p.cycle.P*p.cycle.Q-p.cycle.x = 0 := by
    have pos := pos_of_mul_pos_left (show 0 < p.y*p.z*p.cycle.x from s.2.2.2.2.2)
      (show 0 ≤ p.cycle.x from edge)
    apply mul_left_cancel₀ pos.ne'
    linear_combination -eq
  rw [Cycle.product_gap] at prod
  have mix : p.cycle.mix*(1-p.cycle.x) = 0 := by
    rw [sq,←mul_assoc] at prod
    exact (mul_eq_zero.mp prod).elim id (fun g => by rw [g,mul_zero])
  have k : p.cycle.K ≤ 1 := by
    have c : 0 ≤ 1-p.cycle.h := sub_nonneg.mpr C
    have j : 0 ≤ 1-p.cycle.k := sub_nonneg.mpr K
    have u := mul_nonneg (sq_nonneg p.cycle.g) c
    have v := mul_nonneg (sq_nonneg (1-p.cycle.g)) j
    unfold Cycle.K Cycle.U Cycle.V Cycle.mix
    unfold Cycle.mix at mix
    linarith
  have l : p.cycle.P ≤ 1 := by
    unfold Cycle.P
    linarith [mul_nonneg (show 0 ≤ 1-p.cycle.g from sub_nonneg.mpr A)
      (show 0 ≤ 1-p.cycle.x from sub_nonneg.mpr B)]
  have w : p.cycle.Q ≤ 1 := by
    unfold Cycle.Q
    linarith [mul_nonneg (show 0 ≤ p.cycle.g from a)
      (show 0 ≤ 1-p.cycle.x from sub_nonneg.mpr B)]
  exact ⟨(mul_le_of_le_one_right x k).trans X,(mul_le_of_le_one_right y l).trans Y,
    (mul_le_of_le_one_right z w).trans Z⟩

end Params

namespace Values

variable {d : Values} {m : Mode}

theorem attainable.mirror (h : d.attainable m) : d.mirror.attainable m := by
  obtain ⟨p,s,rfl⟩ := h
  exact ⟨_,s.mirror,p.mirror_value⟩

theorem mirror_interior (h : d ∈ interior {e : Values | e.attainable .allowed}) :
    d.mirror ∈ interior {e : Values | e.attainable .allowed} := by
  have c : Continuous mirror := by unfold mirror x y z xy xz yz; fun_prop
  have a : ∀ᶠ e in 𝓝 d.mirror, e.mirror.attainable .allowed :=
    (c.continuousAt (x:=d.mirror)).eventually (eventually_mem_set.mpr
      (show {e : Values | e.attainable .allowed} ∈ 𝓝 d.mirror.mirror from
        mem_interior_iff_mem_nhds.mp h))
  exact mem_interior_iff_mem_nhds.mpr (a.mono fun _ s => s.mirror)

theorem interior_iff (d : Values) :
    d ∈ interior {e : Values | e.attainable .allowed} ↔ d.attainable .strict := by
  constructor
  · intro h
    obtain ⟨p,s,rfl⟩ := (show d.attainable .allowed from interior_subset h)
    rcases le_total p.cycle.g (1-p.cycle.g) with i|i
    · exact s.chart.1.upper_strict h (s.small_odds i)
    have b := mirror_interior h
    rw [←p.mirror_value] at b
    have u := s.mirror.chart.1.upper_strict b (s.mirror.small_odds
      (by change 1-p.cycle.g ≤ 1-(1-p.cycle.g); linarith))
    rw [p.mirror_value] at u
    exact u.mirror
  intro h
  obtain ⟨_,s⟩ := (chart _ _).mp h
  exact mem_interior_iff_mem_nhds.mpr (s.near.mono fun e k => (chart _ _).mpr ⟨_,k.allowed⟩)

theorem zero_limit (s : d.pos) (z : d.ratios = (0,0,0)) :
    d ∈ closure {e : Values | e.attainable .allowed} ↔ d.x ≤ 1 ∧ d.y ≤ 1 ∧ d.z ≤ 1 := by
  constructor
  · intro h
    have sub : {q : Params | q.valid .allowed} ⊆ Icc 0 1 := fun _ hq => Params.valid.box hq
    obtain ⟨p,hp,rfl⟩ := closure_minimal (image_mono sub)
      (isCompact_Icc.image Params.observe_continuous).isClosed h
    exact Params.zero_bounds hp s z
  rintro ⟨a,b,c⟩
  let p : Params := ((0,1,1,1),d.x,d.y,d.z)
  have box : p ∈ Icc 0 1 :=
    ⟨⟨⟨le_rfl,zero_le_one,zero_le_one,zero_le_one⟩,s.1.le,s.2.1.le,s.2.2.1.le⟩,
      ⟨⟨zero_le_one,le_rfl,le_rfl,le_rfl⟩,a,b,c⟩⟩
  have eq : p.observe = d := by
    have base : p.observe = (d.x,d.y,d.z,d.x*d.y,d.x*d.z,d.y*d.z) := by
      simp [p,Params.observe,Params.cycle,Params.x,Params.y,Params.z,Cycle.K,Cycle.P,Cycle.Q,
        Cycle.M,Cycle.N,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.x,Cycle.h,Cycle.k]
    rw [base]
    refine determined s rfl rfl rfl ?_
    rw [z]
    change (d.x*d.y/(d.x*d.y)-1,d.x*d.z/(d.x*d.z)-1,1-d.y*d.z/(d.y*d.z)) = _
    simp only [div_self (mul_pos s.1 s.2.1).ne',
      div_self (mul_pos s.1 s.2.2.1).ne',div_self (mul_pos s.2.1 s.2.2.1).ne',sub_self]
  exact eq ▸ mem_closure_image Params.observe_continuous.continuousAt (Params.box_dense box)

theorem frontier_iff (s : d.pos) :
    d ∈ frontier {e : Values | e.attainable .allowed} ↔
      (d.ratios = (0,0,0) ∧ d.x ≤ 1 ∧ d.y ≤ 1 ∧ d.z ≤ 1) ∨
      (d.attainable .closed ∧ ¬d.attainable .strict) := by
  rw [frontier,Set.mem_sdiff,interior_iff]
  by_cases h : d.ratios = (0,0,0)
  · have no (m : Mode) : ¬d.attainable m := by
      intro e
      obtain ⟨_,k⟩ := (chart _ _).mp e
      have p := k.2.1.1.1.1
      rw [h] at p
      exact lt_irrefl 0 p
    simp only [zero_limit s h,h,no,and_true,true_and,not_false_eq_true,or_false]
  simp only [limit_iff s h,h,false_and,false_or]

end Values

end TriangleRegions
