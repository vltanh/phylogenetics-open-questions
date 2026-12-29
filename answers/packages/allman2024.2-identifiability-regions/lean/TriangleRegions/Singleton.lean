module

public import TriangleRegions.Continuity
public import TriangleRegions.SmallDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {z : Point} {p : Input} {ρ A B l : ℝ}

theorem right_choice {a : ℝ} {T : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, T t) :
    ∃ t, a < t ∧ T t := (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t in 𝓝[>] a, t ∈ Ioi a ∧ T t).exists

theorem left_choice {a : ℝ} {T : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, T t) :
    ∃ t, t < a ∧ T t := (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t in 𝓝[<] a, t ∈ Iio a ∧ T t).exists

theorem lt_near {a : ℝ} {f g : ℝ → ℝ}
    (h : f a < g a) (c : ContinuousAt f a) (d : ContinuousAt g a) :
    ∀ᶠ t in 𝓝 a, f t < g t := c.eventually_lt d h

theorem Input.valid.raw (h : p.valid) :
    p.aboveS.m = p.a*p.b*p.c.x ∧ p.aboveA.m = p.a*p.b*p.c.M := by
  have k := h.1.K_pos
  have l := h.1.1.P_pos
  have q := h.1.1.Q_pos
  simp only [Point.m,Point.ρ,Point.A,Point.B,aboveS,aboveA]
  constructor <;> field_simp

theorem Input.valid.S (h : p.valid) : p.aboveS.sTest := by
  obtain ⟨s,a,i,b,j⟩ := h
  have l := s.1.P_pos
  have w := s.1.Q_pos
  have x := s.1.2.2.1
  have v := mul_pos l w
  have xl : p.a*p.c.P < p.c.P := (mul_lt_of_lt_one_left l i)
  have xw : p.b*p.c.Q < p.c.Q := (mul_lt_of_lt_one_left w j)
  have y := (div_lt_one v).mpr s.1.gap
  refine ⟨⟨div_pos x v,mul_pos a l,mul_pos b w⟩,y,xl.trans s.1.P_lt,xw.trans s.1.Q_lt,?_⟩
  unfold F
  have eq : p.aboveS.ρ*p.aboveS.A*p.aboveS.B = p.a*p.b*p.c.x :=
    (Input.valid.raw ⟨s,a,i,b,j⟩).1
  rw [eq]
  change 0 < 1-p.a*p.c.P-p.b*p.c.Q+p.a*p.b*p.c.x
  have cert : 1-p.a*p.c.P-p.b*p.c.Q+p.a*p.b*p.c.x =
      (1-p.a)*(1-p.b)+p.a*(1-p.b)*(1-p.c.P)+(1-p.a)*p.b*(1-p.c.Q) := by
    unfold Cycle.P Cycle.Q
    ring
  rw [cert]
  exact add_pos (add_pos (mul_pos (sub_pos.mpr i) (sub_pos.mpr j))
    (mul_pos (mul_pos a (sub_pos.mpr j)) (sub_pos.mpr s.1.P_lt)))
    (mul_pos (mul_pos (sub_pos.mpr i) b) (sub_pos.mpr s.1.Q_lt))

theorem realise_pair {P Q : ℝ} (up : P < 1) (uq : Q < 1)
    (sum : 1 < P+Q) :
    ∃ c : Cycle, c.valid .allowed ∧ c.P = P ∧ c.Q = Q ∧ c.x = P+Q-1 := by
  let c : Cycle := ((1-Q)/(2-P-Q),P+Q-1,1,1)
  have e : 0 < 2-P-Q := by linarith
  refine ⟨c,⟨⟨div_pos (sub_pos.mpr uq) e,(div_lt_one e).mpr (by linarith),
      sub_pos.mpr sum,by change P+Q-1 < 1; linarith⟩,
    one_pos,sub_nonneg.mpr le_rfl,one_pos,sub_nonneg.mpr le_rfl⟩,?_,?_,rfl⟩
  all_goals
    simp only [Cycle.P,Cycle.Q,Cycle.g,Cycle.x,c]
    field_simp
    ring

theorem Point.inS_iff (z : Point) : z.inS ↔ z.sTest := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact h.S
  rintro ⟨⟨r,a,b⟩,r₁,i,_,f⟩
  have n₁ := lt_near i continuousAt_id continuousAt_const
  have n₂ : ∀ᶠ t in 𝓝 z.A, 0 < F z.ρ t z.B :=
    positive_near f (by unfold F; fun_prop)
  obtain ⟨P,x,hP,h⟩ := right_choice (n₁.and n₂)
  change P < 1 at hP
  have p := a.trans x
  have e : 0 < 1-z.ρ*P := by nlinarith
  let Q := (1-P)/(1-z.ρ*P)
  have y : z.B < Q := by
    unfold Q
    rw [lt_div_iff₀ e]
    unfold F at h
    linarith
  have q := b.trans y
  have hQ : Q < 1 := (div_lt_one e).mpr (by nlinarith)
  have eq : P+Q-1 = z.ρ*P*Q := by
    have t : Q*(1-z.ρ*P) = 1-P := div_mul_cancel₀ _ e.ne'
    linear_combination t
  obtain ⟨c,s,l,w,t⟩ := realise_pair hP hQ (sub_pos.mp (eq.symm ▸ mul_pos (mul_pos r p) q))
  refine ⟨(c,z.A/P,z.B/Q),⟨s,div_pos a p,(div_lt_one p).mpr x,div_pos b q,
    (div_lt_one q).mpr y⟩,?_⟩
  change (c.x/(c.P*c.Q),z.A/P*c.P,z.B/Q*c.Q) = (z.ρ,z.A,z.B)
  rw [l,w,t,eq,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ q.ne',mul_assoc,
    mul_div_cancel_right₀ _ (mul_pos p q).ne']

theorem Point.cut_iff (z : Point) : z.inA ↔ z.pos ∧ cut z.ρ z.A z.B := by
  constructor
  · rintro ⟨p,⟨s,a,i,b,j⟩,rfl⟩
    have k := s.K_pos
    have l := s.1.P_pos
    refine ⟨⟨div_pos s.M_pos (mul_pos k l),mul_pos a k,mul_pos b l⟩,p.c,s,?_,
      mul_lt_of_lt_one_left k i,mul_lt_of_lt_one_left l j⟩
    change p.c.M = p.c.M/(p.c.K*p.c.P)*p.c.P*p.c.K
    field_simp
  rintro ⟨⟨_,a,b⟩,c,s,e,x,y⟩
  have k := s.K_pos
  have l := s.1.P_pos
  refine ⟨(c,z.A/c.K,z.B/c.P),⟨s,div_pos a k,(div_lt_one k).mpr x,div_pos b l,
    (div_lt_one l).mpr y⟩,?_⟩
  change (c.M/(c.K*c.P),z.A/c.K*c.K,z.B/c.P*c.P) = (z.ρ,z.A,z.B)
  rw [e,div_mul_cancel₀ _ k.ne',div_mul_cancel₀ _ l.ne']
  congr 1
  field_simp

end Small

end TriangleRegions
