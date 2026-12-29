module

public import TriangleRegions.Threshold

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ B : ℝ} {c : Cycle}

theorem weak_limits (s : c.valid .allowed) (e : c.M = ρ*c.P*c.K) :
    c.K*(1-ρ*c.P) ≤ 1-c.P ∧ c.K*D ρ c.P c.g ≤ c.g*(1-c.P)*(2-c.P) := by
  have g := s.1.1
  have p := sub_pos.mpr s.1.P_lt
  have j := sub_pos.mpr s.1.2.1
  obtain ⟨i,m⟩ := affine_cycle c
  have z : G ρ c.P c.g c.h c.k = 0 := by unfold G; rw [←m,←i,e,sub_self]
  obtain ⟨_,_,t,w⟩ := affines ρ c.P c.g c.h c.k
  rw [z,←i] at t w
  constructor
  · linarith [mul_nonneg (mul_pos p j).le (Mode.upper_nonneg s.2.2.2.2)]
  linarith [mul_nonneg (mul_pos (mul_pos g p) g).le (Mode.upper_nonneg s.2.2.1)]

theorem improve (s : c.valid .allowed) (e : c.M = ρ*c.P*c.K)
    (b : B < c.P) (u : 0 < ρ) (p : 0 < B) (nonunit : ρ ≠ 1) :
    cut ρ c.K B := by
  have k := s.K_pos
  have r := to_rect s e (half_lt_self k)
  have x := s.1.P_pos
  have y := s.1.P_lt
  have w := r.2.2.2.1
  obtain ⟨f,d⟩ := weak_limits s e
  rcases lt_or_gt_of_ne nonunit with l|l
  · have a : c.K < 1 := by
      apply (mul_lt_mul_iff_left₀ (sub_pos.mpr w)).mp
      linarith [mul_pos (sub_pos.mpr l) x]
    have t := mul_pos (show 0 < 1-ρ*c.K by nlinarith) (sub_pos.mpr b)
    have j := above_L₀ u (r.lower_bound l.le)
    have m : 0 < 2*ρ*F ρ c.K (L₀ ρ) := by
      apply mul_pos (by positivity)
      unfold F
      linarith [mul_pos (show 0 < 1-ρ*c.K by nlinarith) (sub_pos.mpr j)]
    rw [L₀_F u] at m
    exact low_cut u k p l.le (b.trans y) (neg_pos.mp m) (by unfold F; linarith)
  obtain ⟨a,v⟩ := r.weak_upper l k d
  apply high_cut l k p (b.trans y) (by linarith) (v.trans (V_decreases b w y a l))
  rcases le_or_gt c.K 1 with j|j
  · exact .inl j
  right
  rw [← neg_pos,C_factor]
  linarith [mul_pos (sub_pos.mpr a) (show 0 < ρ*c.K-1 by nlinarith)]

theorem bound_attained (u : 0 < ρ) (p : 0 < B) (h : admissible ρ B) :
    bound ρ B ∈ fibre ρ B ↔ ρ = 1 := by
  constructor
  · rintro ⟨c,s,e,b,z⟩
    by_contra y
    exact ((cut_bound u s.K_pos p).mp (improve s e b u p y)).2.ne z
  rintro rfl
  have lt := h.2.1
  let c : Cycle := (1/2,B,B,1)
  have b : bound 1 B = 1 := by
    norm_num [bound,κ,K₂,div_self (sub_pos.mpr lt).ne']
  have s : c.valid .allowed := by
    norm_num [c,Cycle.valid,Cycle.proper,Cycle.g,Cycle.x,Cycle.h,Cycle.k,Mode.lower,Mode.upper]
    exact ⟨⟨p,lt⟩,p,lt.le⟩
  refine ⟨c,s,?_,?_,?_⟩
  · simp only [Cycle.P,Cycle.K,Cycle.M,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.x,Cycle.h,
      Cycle.k,c]
    ring
  · change B < 1/2+(1-1/2)*B
    linarith
  rw [b]
  simp only [Cycle.K,Cycle.U,Cycle.V,Cycle.mix,Cycle.g,Cycle.x,Cycle.h,Cycle.k,c]
  ring

end Small

end TriangleRegions
