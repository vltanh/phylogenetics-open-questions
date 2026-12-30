module

public import TriangleRegions.HighCut

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

namespace Point

variable {z : Point}

theorem pos.swap (h : z.pos) : z.swap.pos := ⟨h.1,h.2.2,h.2.1⟩

theorem inS.swap (h : z.inS) : z.swap.inS := by
  obtain ⟨p,w,a,b,f⟩ := (inS_iff _).mp h
  refine (inS_iff _).mpr ⟨p.swap,w,b,a,?_⟩
  change 0 < F z.ρ z.B z.A
  unfold F at *
  linarith

theorem inS.intersection (s : z.inS) : z.inA ↔ I z.ρ z.A < 0 := by
  obtain ⟨p,w,_,b,f⟩ := (inS_iff _).mp s
  rw [inA_iff]
  constructor
  · rintro ⟨_,_,⟨_,i,_⟩|⟨h,_⟩⟩
    · exact i
    exact (w.not_gt h).elim
  exact fun i => ⟨p,b,.inl ⟨w.le,i,f⟩⟩

theorem identifiedS_iff (s : z.inS) :
    z.identifiedS ↔ 0 ≤ I z.ρ z.A ∧ 0 ≤ I z.ρ z.B := by
  rw [identifiedS,s.intersection,s.swap.intersection,not_lt,not_lt]
  rfl

theorem inA.low (h : z.inA) (w : z.ρ ≤ 1) :
    z.A < 1 ∧ z.B < 1 ∧ 0 < F z.ρ z.A z.B := by
  obtain ⟨p,b,⟨_,_,f⟩|⟨g,_⟩⟩ := (inA_iff _).mp h
  · have k : 0 < 1-z.ρ*z.B := by nlinarith [p.2.2]
    refine ⟨?_,b,f⟩
    apply (mul_lt_mul_iff_left₀ k).mp
    rw [F_eq] at f
    linarith [mul_le_mul_of_nonneg_right w p.2.2.le]
  exact (w.not_gt g).elim

theorem inA.high (h : z.inA) (u : 1 < z.ρ) : z.highTest := by
  obtain ⟨_,_,⟨w,_⟩|⟨_,v⟩⟩ := (inA_iff _).mp h
  · exact (u.not_ge w).elim
  exact v

theorem inA.unit (h : z.inA) (w : z.ρ = 1) :
    z.A < 1 ∧ 0 < V z.ρ z.B z.A ∧ z.swap.inA := by
  obtain ⟨a,b,f⟩ := h.low w.le
  have e : V z.ρ z.B z.A = (1-z.A)^2*(2-z.A-z.B) := by rw [w]; unfold V n; ring
  refine ⟨a,e ▸ ?_,(inA_iff _).mpr ⟨((inA_iff _).mp h).1.swap,a,.inl ⟨w.le,?_,?_⟩⟩⟩
  · exact mul_pos (sq_pos_of_pos (sub_pos.mpr a)) (by linarith)
  · change I z.ρ z.B < 0
    rw [w]
    unfold I
    linarith
  change 0 < F z.ρ z.B z.A
  unfold F at *
  linarith

theorem inA.overlap (h : z.inA) (u : 1 < z.ρ) :
    z.swap.inA ↔ z.A < 1 ∧ 0 < V z.ρ z.B z.A := by
  have k := (inA_iff _).mp h
  have d := V_lead k.1.2.1 k.2.1 (h.high u).2.1
  constructor
  · intro j
    exact ⟨((inA_iff _).mp j).2.1,(j.high u).2.1⟩
  rintro ⟨a,v⟩
  exact (inA_iff _).mpr ⟨k.1.swap,a,.inr ⟨u,show z.ρ*z.B < 2-z.A by linarith,v,
    .inl k.2.1.le⟩⟩

theorem identifiedA_iff (h : z.inA) :
    z.identifiedA ↔ 1 < z.ρ ∧ (1 ≤ z.A ∨ V z.ρ z.B z.A ≤ 0) := by
  have p := ((inA_iff _).mp h).1
  rcases lt_trichotomy z.ρ 1 with l|e|g
  · have s := (inS_iff _).mpr (show z.sTest from ⟨p,l,h.low l.le⟩)
    exact iff_of_false (fun j => j.1 s) (fun j => l.not_gt j.1)
  · exact iff_of_false (fun j => j.2 (h.unit e).2.2) (fun j => e.not_gt j.1)
  have s : ¬ z.inS := fun j => g.not_gt ((inS_iff _).mp j).2.1
  rw [identifiedA,h.overlap g,not_and_or,not_lt,not_lt]
  exact and_congr_left' (iff_of_true s g)

theorem inA.anomaly (h : z.inA) (u : 1 < z.ρ) (a : z.A = 1) : V z.ρ z.B z.A < 0 := by
  have b := ((inA_iff _).mp h).1.2.2
  unfold V
  rw [a,sub_self,zero_mul,mul_one]
  exact sub_neg.mpr (mul_pos b (sq_pos_of_ne_zero (sub_ne_zero.mpr u.ne)))

theorem S_example :
    ∃ z : Point, z.inS ∧ I z.ρ z.A = 0 ∧ I z.ρ z.B < 0 ∧ ¬z.identifiedS := by
  let z : Point := (4/5,5/8,1/10)
  have s : z.inS := by norm_num [inS_iff,sTest,z,pos,F,ρ,A,B]
  refine ⟨z,s,?_,?_,?_⟩ <;> norm_num [identifiedS_iff s,I,z,ρ,A,B]

theorem A_example :
    ∃ z : Point, z.inA ∧ 1 < z.A ∧ V z.ρ z.B z.A = 0 ∧ z.identifiedA := by
  let z : Point := (6/5,11/10,127/256)
  have h : z.inA := by norm_num [inA_iff,aTest,highTest,z,V,n,C,pos,ρ,A,B]
  refine ⟨z,h,?_,?_,?_⟩ <;> norm_num [identifiedA_iff h,V,n,z,ρ,A,B]

end Point

end Small

end TriangleRegions
