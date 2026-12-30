module

public import TriangleRegions.BoundDefs
public import TriangleRegions.HighCut

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ A B : ℝ}

theorem lead (b : B < 1) (v : 0 < n ρ B) : ρ*B < 1 := by
  by_contra! h
  unfold n at v
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 3-B by linarith)]

theorem c₃_equiv (y : 1 < ρ) (k : ρ*A < 2) :
    A < c₃ ρ ↔ A ≤ 1 ∨ C ρ A < 0 := by
  have u : 0 < ρ := by linarith
  have d : 0 < (5*ρ-1)*(ρ-1) := mul_pos (by linarith) (sub_pos.mpr y)
  have s := Real.sq_sqrt d.le
  have w := Real.sqrt_pos.mpr d
  have e : (2*ρ^2*A-(3*ρ-1))^2-(5*ρ-1)*(ρ-1) = 4*ρ^2*C ρ A := by unfold C; ring
  rw [c₃,lt_div_iff₀ (by positivity : 0 < 2*ρ^2)]
  constructor
  · intro h
    rcases le_or_gt A 1 with a|a
    · exact .inl a
    have p : 0 < 2*ρ^2*A-(3*ρ-1) := by
      linarith [mul_pos (sq_pos_of_pos u) (sub_pos.mpr a),
        mul_pos (show 0 < 2*ρ-1 by linarith) (sub_pos.mpr y)]
    have z := pow_lt_pow_left₀
      (show 2*ρ^2*A-(3*ρ-1) < Real.sqrt ((5*ρ-1)*(ρ-1)) by linarith) p.le
      (by norm_num : (2:ℕ) ≠ 0)
    exact .inr (neg_of_mul_neg_right (show 4*ρ^2*C ρ A < 0 by linarith) (by positivity))
  intro t
  by_cases j : ρ*A ≤ 1
  · linarith [mul_le_mul_of_nonneg_left j u.le]
  have z : C ρ A < 0 := by
    rcases t with h|h
    · rw [← neg_pos,C_factor]
      linarith [mul_pos (sub_pos.mpr k) (sub_pos.mpr (not_le.mp j))]
    exact h
  have b := mul_neg_of_pos_of_neg (show 0 < 4*ρ^2 by positivity) z
  by_contra! h
  have m := pow_le_pow_left₀ w.le
    (show Real.sqrt ((5*ρ-1)*(ρ-1)) ≤ 2*ρ^2*A-(3*ρ-1) by linarith) 2
  linarith

theorem cut_admissible (h : cut ρ A B) (u : 0 < ρ) (a : 0 < A) (p : 0 < B) :
    admissible ρ B := by
  rcases le_or_gt ρ 1 with y|y
  · obtain ⟨b,i,_⟩ := h.low u a y
    unfold I at i
    refine ⟨by linarith [mul_pos a (sq_pos_of_pos u)],b,?_⟩
    unfold n
    linarith [mul_pos (sub_pos.mpr b) (show 0 < 2-B by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr y) p.le) (show 0 ≤ 3-B by linarith)]
  obtain ⟨b,_,v,_⟩ := h.high a y
  exact ⟨by linarith,b,pos_of_mul_pos_right
    (show 0 < (1-B)*n ρ B from (mul_nonneg a.le (sq_nonneg _)).trans_lt (sub_pos.mp v))
      (sub_pos.mpr b).le⟩

theorem admissible.bound_pos (h : admissible ρ B) : 0 < bound ρ B := by
  have u : 0 < ρ := by linarith [h.1]
  have a := sub_pos.mpr h.2.1
  have m := sub_pos.mpr (lead h.2.1 h.2.2)
  have f := h.2.2
  have d : 0 < 3*ρ-2 := sub_pos.mpr h.1
  have e : 0 < 3*ρ-1 := by linarith
  have z : 0 < 2-B := by linarith
  unfold bound κ K₂ Kᵤ c₃
  split <;> positivity

theorem cut_bound (u : 0 < ρ) (a : 0 < A) (p : 0 < B) :
    cut ρ A B ↔ admissible ρ B ∧ A < bound ρ B := by
  have e : admissible ρ B → (cut ρ A B ↔ A < bound ρ B) := by
    intro h
    have b := h.2.1
    have w := sub_pos.mpr (lead b h.2.2)
    rcases le_or_gt ρ 1 with y|y
    · rw [bound,ite_eq_left y,lt_min_iff,κ,K₂,lt_div_iff₀ (sq_pos_of_pos u),lt_div_iff₀ w]
      constructor
      · intro s
        obtain ⟨_,i,f⟩ := s.low u a y
        unfold I at i
        unfold F at f
        constructor <;> linarith
      rintro ⟨i,f⟩
      exact low_cut u a p y b (by unfold I; linarith) (by unfold F; linarith)
    rw [bound,ite_eq_right y.not_ge,lt_min_iff,lt_min_iff,Kᵤ,lt_div_iff₀ u,
      lt_div_iff₀ (sq_pos_of_pos w)]
    constructor
    · intro s
      obtain ⟨_,k,v,c⟩ := s.high a y
      exact ⟨(c₃_equiv y (by linarith)).mpr c,by linarith,sub_pos.mp v⟩
    rintro ⟨c,k,v⟩
    exact high_cut y a p b (by linarith) (sub_pos.mpr v) ((c₃_equiv y (by linarith)).mp c)
  constructor
  · intro s
    have h := cut_admissible s u a p
    exact ⟨h,(e h).mp s⟩
  exact fun z => (e z.1).mpr z.2

theorem fibre_nonempty (u : 0 < ρ) (p : 0 < B) :
    (fibre ρ B).Nonempty ↔ admissible ρ B := by
  constructor
  · rintro ⟨_,c,h,e,b,rfl⟩
    have k := h.K_pos
    exact cut_admissible ⟨c,h,e,half_lt_self k,b⟩ u (half_pos k) p
  intro h
  have v := h.bound_pos
  obtain ⟨c,s,e,_,b⟩ := (cut_bound u (half_pos v) p).mpr ⟨h,half_lt_self v⟩
  exact ⟨_,c,s,e,b,rfl⟩

theorem bound_sup (u : 0 < ρ) (p : 0 < B) (h : admissible ρ B) :
    IsLUB (fibre ρ B) (bound ρ B) := by
  constructor
  · rintro _ ⟨c,s,e,b,rfl⟩
    by_contra! z
    exact (lt_irrefl _ ((cut_bound u h.bound_pos p).mp ⟨c,s,e,z,b⟩).2)
  intro t z
  by_contra! w
  obtain ⟨x,a,b⟩ := exists_between (max_lt w h.bound_pos)
  obtain ⟨c,s,e,k,l⟩ := (cut_bound u ((le_max_right _ _).trans_lt a) p).mpr ⟨h,b⟩
  have j : c.K ≤ t := z ⟨c,s,e,l,rfl⟩
  exact (k.trans_le j).not_ge ((le_max_left _ _).trans_lt a).le

end Small

end TriangleRegions
