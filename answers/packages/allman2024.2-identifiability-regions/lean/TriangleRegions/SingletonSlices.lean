module

public import TriangleRegions.Threshold
public import TriangleRegions.StemFrontier

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ A B : ℝ}

theorem κ_le (u : 0 < ρ) : 0 ≤ I ρ A ↔ κ ρ ≤ A := by
  rw [κ,div_le_iff₀ (sq_pos_of_pos u)]
  unfold I
  constructor <;> intro h <;> linarith

theorem κ_sign (u : 0 < ρ) (y : ρ < 1) :
    0 < F ρ (κ ρ) (κ ρ) ↔ ρ^2+4*ρ < 4 := by
  have e : ρ^3*F ρ (κ ρ) (κ ρ) = (1-ρ)*(4-(ρ^2+4*ρ)) := by
    unfold κ F
    field_simp
    ring
  rw [← mul_pos_iff_of_pos_left (pow_pos u 3),e,mul_pos_iff_of_pos_left (sub_pos.mpr y),
    sub_pos]

theorem singleton_range (u : 0 < ρ) (y : ρ < 1) :
    (∃ z : Point, z.ρ = ρ ∧ z.inS ∧ z.identifiedS) ↔ ρ^2+4*ρ < 4 := by
  rcases le_or_gt (3*ρ) 2 with w|w
  · have t : ρ^2+4*ρ < 4 := by nlinarith
    let z : Point := (ρ,1/4,1/4)
    have s : z.inS := by
      rw [Point.inS_iff]
      norm_num [Point.sTest,Point.pos,Point.ρ,Point.A,Point.B,z,F]
      exact ⟨u,y,by linarith⟩
    refine iff_of_true ⟨z,rfl,s,?_⟩ t
    rw [Point.identifiedS_iff s]
    have i : 0 ≤ I ρ (1/4) := by unfold I; nlinarith
    exact ⟨i,i⟩
  have k : 0 < κ ρ := div_pos (sub_pos.mpr w) (sq_pos_of_pos u)
  have m : κ ρ < 1 := (div_lt_one (sq_pos_of_pos u)).mpr (by nlinarith)
  rw [← κ_sign u y]
  constructor
  · rintro ⟨z,rfl,s,i⟩
    obtain ⟨a,b⟩ := (Point.identifiedS_iff s).mp i
    obtain ⟨⟨_,p,_⟩,_,h,_,f⟩ := (Point.inS_iff _).mp s
    have l := (κ_le u).mp a
    have j := (κ_le u).mp b
    have e : 0 < 1-z.ρ*κ z.ρ := by nlinarith
    have t : 0 < 1-z.ρ*z.A := by nlinarith
    unfold F at *
    linarith [mul_nonneg (sub_nonneg.mpr j) t.le,mul_nonneg (sub_nonneg.mpr l) e.le]
  intro f
  let z : Point := (ρ,κ ρ,κ ρ)
  have s : z.inS := (Point.inS_iff _).mpr ⟨⟨u,k,k⟩,y,m,m,f⟩
  exact ⟨z,rfl,s,(Point.identifiedS_iff s).mpr
    ⟨(κ_le u).mpr le_rfl,(κ_le u).mpr le_rfl⟩⟩

theorem diagonal_identity (ρ A : ℝ) : diagonal ρ A = -V ρ A A := by
  unfold diagonal V n
  ring

theorem diagonal_strict (h : 1 < ρ) : StrictMono (diagonal ρ) := by
  have u : 0 < ρ := by linarith
  intro l r e
  have id : 4*(ρ+1)*(diagonal ρ r-diagonal ρ l) =
      (r-l)*(3*ρ*((ρ+1)*(r+l)-4)^2+ρ*(ρ+1)^2*(r-l)^2+12*(ρ-1)^2) := by
    unfold diagonal
    ring
  have g := sub_pos.mpr e
  have k := sub_pos.mpr h
  rw [← sub_pos,← mul_pos_iff_of_pos_left (by positivity : 0 < 4*(ρ+1)),id]
  positivity

theorem diagonal_root (h : 1 < ρ) :
    ∃! t, 0 < t ∧ ρ*t < 1 ∧ diagonal ρ t = 0 := by
  have u : 0 < ρ := by linarith
  have cont : Continuous (diagonal ρ) := by unfold diagonal; fun_prop
  have e : 0 ∈ Ioo (diagonal ρ 0) (diagonal ρ (1/ρ)) := by
    have j : diagonal ρ (1/ρ) = (ρ-1)^2/ρ^2 := by unfold diagonal; field_simp; ring
    exact ⟨by unfold diagonal; norm_num,j.symm ▸ div_pos
      (sq_pos_of_pos (sub_pos.mpr h)) (sq_pos_of_pos u)⟩
  obtain ⟨t,⟨a,b⟩,d⟩ := intermediate_value_Ioo
    (show 0 ≤ 1/ρ by positivity) cont.continuousOn e
  refine ⟨t,⟨a,by linarith [(lt_div_iff₀ u).mp b],d⟩,?_⟩
  exact fun _ p => (diagonal_strict h).injective (p.2.2.trans d.symm)

theorem V_difference (ρ A B : ℝ) :
    A*V ρ A B-B*V ρ B A = (A-B)*(1-ρ*A*B)*(2-A-B) := by
  unfold V n
  ring

theorem high_shift (a : 0 < A) (b : 0 < B) (i : A < 1) (j : B < 1)
    (k : ρ*B < 1) (v : 0 < V ρ A B) (w : V ρ B A ≤ 0) : B < A := by
  have x := mul_pos a v
  have z : 0 < 1-ρ*A*B := by linarith [mul_lt_mul_of_pos_right k a]
  have t : 0 < 2-A-B := by linarith
  have p : 0 < (A-B)*(1-ρ*A*B)*(2-A-B) := by
    rw [← V_difference]
    linarith [mul_nonpos_of_nonneg_of_nonpos b.le w]
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left p t.le) z.le)

theorem Point.past_diagonal {z : Point} (s : z.inA) (h : z.identifiedA) :
    z.B < z.A ∧ 0 < diagonal z.ρ z.A := by
  obtain ⟨p,j,_⟩ := (inA_iff _).mp s
  obtain ⟨u,d⟩ := (identifiedA_iff s).mp h
  rcases le_or_gt 1 z.A with k|k
  · refine ⟨j.trans_le k,?_⟩
    have e : diagonal z.ρ 1 = (z.ρ-1)^2 := by unfold diagonal; ring
    exact lt_of_lt_of_le (e.symm ▸ sq_pos_of_pos (sub_pos.mpr u)) ((diagonal_strict u).monotone k)
  have w := d.resolve_left k.not_ge
  have v := (s.high u).2.1
  have b := high_shift p.2.1 p.2.2 k j (V_lead p.2.1 j v) v w
  refine ⟨b,?_⟩
  rw [diagonal_identity]
  rcases w.lt_or_eq with l|e
  · unfold V at *
    linarith [mul_nonneg (sub_pos.mpr b).le (sq_nonneg (1-z.ρ*z.A))]
  have f : z.aFront := ⟨u,k,e⟩
  have gap := sq_pos_of_ne_zero f.gap
  unfold V at e ⊢
  linarith [mul_pos (sub_pos.mpr b) gap]

theorem Point.mirror_arc (z : Point) :
    boundary inA identifiedA z ↔ z.pos ∧ 1 < z.ρ ∧ z.ρ*z.A < 1 ∧
      0 < diagonal z.ρ z.A ∧ z.B = Kᵤ z.ρ z.A := by
  rw [A_boundary]
  constructor
  · rintro ⟨s,f⟩
    have p := ((inA_iff _).mp s).1
    obtain ⟨u,k,e⟩ := f
    have j : 0 < n z.ρ z.A := by
      have a := sq_pos_of_ne_zero (aFront.gap ⟨u,k,e⟩)
      have t := mul_pos p.2.2 a
      unfold V at e
      exact pos_of_mul_pos_right (show 0 < (1-z.A)*n z.ρ z.A by linarith) (sub_pos.mpr k).le
    have l := lead k j
    have h := (identifiedA_iff s).mpr ⟨u,.inr e.le⟩
    refine ⟨p,u,l,(past_diagonal s h).2,?_⟩
    exact (eq_div_iff (sq_pos_of_pos (sub_pos.mpr l)).ne').mpr (sub_eq_zero.mp e).symm
  rintro ⟨⟨r,a,b⟩,u,k,d,e⟩
  have i : z.A < 1 := by nlinarith
  have t : z.B*(1-z.ρ*z.A)^2 = (1-z.A)*n z.ρ z.A :=
    (eq_div_iff (sq_pos_of_pos (sub_pos.mpr k)).ne').mp e
  have v : V z.ρ z.B z.A = 0 := sub_eq_zero.mpr t.symm
  rw [diagonal_identity] at d
  have w : z.B < z.A := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr k))).mp
    unfold V at d
    linarith
  have g : 0 < 1-z.ρ*z.A*z.B := by linarith [mul_lt_mul_of_pos_right k b]
  have l : 0 < 2-z.A-z.B := by linarith
  have j : 0 < V z.ρ z.A z.B := by
    have t₀ := mul_pos (mul_pos (sub_pos.mpr w) g) l
    rw [← V_difference,v,mul_zero,sub_zero] at t₀
    exact pos_of_mul_pos_right t₀ a.le
  exact ⟨(inA_iff z).mpr ⟨⟨r,a,b⟩,w.trans i,.inr ⟨u,by linarith,j,.inl i.le⟩⟩,u,i,v⟩

end Small

end TriangleRegions
