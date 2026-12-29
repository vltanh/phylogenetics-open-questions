module

public import TriangleRegions.SmallBoundary

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

theorem K_upper {c : Cycle} (h : c.valid .allowed) : c.K < 5/4 := by
  have a := mul_nonneg (sq_nonneg c.g) (Mode.upper_nonneg h.2.2.1)
  have b := mul_nonneg (sq_nonneg (1-c.g)) (Mode.upper_nonneg h.2.2.2.2)
  have e := mul_pos h.1.mix_pos h.1.2.2.1
  unfold Cycle.mix at e
  unfold Cycle.K Cycle.U Cycle.V Cycle.mix
  linarith [sq_nonneg (c.g-1/2)]

theorem K_range (s : ℝ) :
    (∃ c : Cycle, c.valid .allowed ∧ c.K = s) ↔ 0 < s ∧ s < 5/4 := by
  constructor
  · rintro ⟨c,h,rfl⟩
    exact ⟨h.K_pos,K_upper h⟩
  rintro ⟨p,l⟩
  let c : ℝ → Cycle := fun t => (t/2,1-t,t,t)
  have h : Continuous (fun t => (c t).K) := by
    unfold Cycle.K Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.h Cycle.k Cycle.x c
    fun_prop
  have v : s ∈ Ioo (c 0).K (c 1).K := by
    norm_num [c,Cycle.K,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.h,Cycle.k,Cycle.x]
    exact ⟨p,l⟩
  obtain ⟨t,⟨a,b⟩,e⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) h.continuousOn v
  refine ⟨c t,⟨?_,a,sub_nonneg.mpr b.le,a,sub_nonneg.mpr b.le⟩,e⟩
  simp only [Cycle.proper,Cycle.g,Cycle.x,c]
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

theorem large_iff (s : ℝ) : large s ↔ 0 < s ∧ s < 5/4 := by
  constructor
  · rintro ⟨c,p,h,v,w,rfl⟩
    exact ⟨mul_pos v h.K_pos,(mul_lt_of_lt_one_left h.K_pos w).trans (K_upper h)⟩
  rintro ⟨p,l⟩
  obtain ⟨t,a,b⟩ := exists_between l
  obtain ⟨c,h,e⟩ := (K_range t).mpr ⟨p.trans a,b⟩
  exact ⟨c,s/c.K,h,div_pos p h.K_pos,(div_lt_one h.K_pos).mpr (e.symm ▸ a),
    div_mul_cancel₀ _ h.K_pos.ne'⟩

theorem small_iff (s : ℝ) : small s ↔ 0 < s ∧ s < 1 := by
  constructor
  · rintro ⟨c,p,h,v,w,rfl⟩
    exact ⟨mul_pos v h.1.P_pos,(mul_lt_of_lt_one_left h.1.P_pos w).trans h.1.P_lt⟩
  rintro ⟨p,l⟩
  let c : Cycle := (s,1/2,1,1)
  have h : c.valid .allowed :=
    ⟨⟨p,l,by norm_num [c,Cycle.x],by norm_num [c,Cycle.x]⟩,
      one_pos,sub_nonneg.mpr le_rfl,one_pos,sub_nonneg.mpr le_rfl⟩
  have e : s < c.P := lt_add_of_pos_right _
    (mul_pos (sub_pos.mpr l) (by norm_num : (0:ℝ) < 1/2))
  exact ⟨c,s/c.P,h,div_pos p h.1.P_pos,(div_lt_one h.1.P_pos).mpr e,
    div_mul_cancel₀ _ h.1.P_pos.ne'⟩

theorem large_identified {s : ℝ} (h : large s) : ¬ small s ↔ 1 ≤ s := by
  rw [small_iff,and_iff_right ((large_iff _).mp h).1,not_lt]

theorem large_boundary (s : ℝ) :
    boundary large (fun t => ¬ small t) s ↔ s = 1 := by
  constructor
  · rintro ⟨_,a,b⟩
    rcases lt_trichotomy s 1 with h|e|h
    · obtain ⟨x,⟨p,t⟩,w⟩ := ((mem_closure_iff_frequently.mp a).and_eventually
        (show ∀ᶠ x in 𝓝 s, x < 1 from lt_near h continuousAt_id continuousAt_const)).exists
      exact (w.not_ge ((large_identified p).mp t)).elim
    · exact e
    obtain ⟨x,⟨p,t⟩,w⟩ := ((mem_closure_iff_frequently.mp b).and_eventually
      (show ∀ᶠ x in 𝓝 s, 1 < x from lt_near h continuousAt_const continuousAt_id)).exists
    exact (t ((large_identified p).mpr w.le)).elim
  rintro rfl
  have h := (large_iff 1).mpr (by norm_num)
  exact boundary_shrink h ((large_identified h).mpr le_rfl) id rfl continuous_id
    fun t p q => ⟨(large_iff t).mpr ⟨p,by linarith⟩,not_not.mpr ((small_iff t).mpr ⟨p,q⟩)⟩

theorem large_parameter (c : Cycle) (p : ℝ) :
    boundary (fun x : Cycle × ℝ => x.1.valid .allowed ∧ 0 < x.2 ∧ x.2 < 1)
        (fun x => ¬ small (x.2*x.1.K)) (c,p) ↔
      c.valid .allowed ∧ 0 < p ∧ p < 1 ∧ p*c.K = 1 := by
  constructor
  · intro h
    have a : Continuous (fun x : Cycle × ℝ => x.2*x.1.K) := by
      unfold Cycle.K Cycle.U Cycle.V Cycle.mix Cycle.g Cycle.h Cycle.k Cycle.x
      fun_prop
    have e := boundary_push (range:=large) (test:=fun t => ¬ small t)
      (fun x v => ⟨x.1,x.2,v.1,v.2.1,v.2.2,rfl⟩) a.continuousAt h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2,(large_boundary _).mp e⟩
  rintro ⟨v,a,b,e⟩
  have h : large (p*c.K) := ⟨c,p,v,a,b,rfl⟩
  apply boundary_shrink (p:=(c,p))
    (domain:=fun x : Cycle × ℝ => x.1.valid .allowed ∧ 0 < x.2 ∧ x.2 < 1)
    (test:=fun x => ¬ small (x.2*x.1.K)) ⟨v,a,b⟩ ((large_identified h).mpr e.ge) (fun t => (c,t*p))
    (by simp) (by fun_prop)
  intro t l r
  refine ⟨⟨v,mul_pos l a,(mul_lt_of_lt_one_left a r).trans b⟩,not_not.mpr ?_⟩
  change small (t*p*c.K)
  rw [mul_assoc,e,mul_one,small_iff]
  exact ⟨l,r⟩

end Small

theorem Values.product_excluded {d : Values} (h : d.yz = d.y*d.z) (m : Mode) :
    ¬d.attainable m := by
  intro a
  obtain ⟨r,s⟩ := (Values.chart _ _).mp a
  have u := s.2.1.1.1.1
  change 0 < 1-d.yz/(d.y*d.z) at u
  rw [h,div_self (mul_pos s.1.2.1 s.1.2.2.1).ne',sub_self] at u
  exact lt_irrefl 0 u

namespace Small

theorem Point.product_images {z : Point} (p : z.pos) (a : z.A < 1) (b : z.B < 1)
    (h : z.ρ = 1) : ¬z.inS ∧ z.inA ∧ z.swap.inA := by
  have k : 0 < F z.ρ z.A z.B := by
    rw [h]
    unfold F
    linarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]
  refine ⟨fun i => h.not_lt ((Point.inS_iff _).mp i).2.1,
    (Point.inA_iff _).mpr ⟨p,b,.inl ⟨h.le,?_,k⟩⟩,
    (Point.inA_iff _).mpr ⟨p.swap,a,.inl ⟨h.le,?_,?_⟩⟩⟩
  · rw [h]
    unfold I
    linarith
  · change I z.ρ z.B < 0
    rw [h]
    unfold I
    linarith
  change 0 < F z.ρ z.B z.A
  unfold F at *
  linarith

theorem contraction_pair (s : ℝ) : (0 < s ∧ s < 1) ↔ small s ∧ large s := by
  rw [small_iff,large_iff]
  exact ⟨fun h => ⟨h,h.1,by linarith [h.2]⟩,And.left⟩

end Small

end TriangleRegions
