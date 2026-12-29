module

public import TriangleRegions.LowCut

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

variable {ρ A B t l : ℝ}

theorem V_decreases (h : B < l) (w : ρ*l < 1) (p : l < 1)
    (a : ρ*A < 2-l) (y : 1 < ρ) : V ρ A l < V ρ A B := by
  have u : 0 < ρ := by linarith
  have e : V ρ A B - V ρ A l =
      (l-B)*(ρ*(1-B)^2+2*(ρ-1)*(1-l)+(2-l-ρ*A)*((1-ρ*l)+(1-ρ*B))) := by
    unfold V n
    ring
  have i := sub_pos.mpr h
  have j := sub_pos.mpr y
  have k := sub_pos.mpr p
  have m := sub_pos.mpr a
  have z := sub_pos.mpr w
  have d : 0 < 1-ρ*B := sub_pos.mpr ((mul_lt_mul_of_pos_left h u).trans w)
  rw [← sub_pos,e]
  positivity

theorem C_factor (ρ A : ℝ) : -C ρ A = (2-ρ*A)*(ρ*A-1)-(A-1) := by unfold C; ring

theorem cut.high (s : cut ρ A B) (a : 0 < A) (y : 1 < ρ) :
    B < 1 ∧ ρ*A < 2-B ∧ 0 < V ρ A B ∧ (A ≤ 1 ∨ C ρ A < 0) := by
  obtain ⟨l,g,b,h⟩ := (rect_iff _ _ _).mp s
  obtain ⟨k,v⟩ := h.upper_bound y a
  obtain ⟨_,_,p,w,_,_,f,_⟩ := h
  refine ⟨b.trans p,by linarith,v.trans (V_decreases b w p k y),?_⟩
  rcases le_or_gt A 1 with le|gt
  · exact .inl le
  have j : 0 < ρ*A-1 := by nlinarith
  right
  rw [← neg_pos,C_factor]
  linarith [mul_pos (sub_pos.mpr k) j]

theorem V_lead (a : 0 < A) (b : t < 1) (v : 0 < V ρ A t) : ρ*t < 1 := by
  have k : 0 < n ρ t := pos_of_mul_pos_right
    (show 0 < (1-t)*n ρ t from (mul_nonneg a.le (sq_nonneg _)).trans_lt (sub_pos.mp v))
    (sub_pos.mpr b).le
  by_contra! j
  unfold n at k
  linarith [mul_le_mul_of_nonneg_right j (show 0 ≤ 3-t by linarith)]

theorem V_test (y : 1 < ρ) (p : t < 1) (w : ρ*t < 1)
    (f : A*(1-ρ*t) ≤ 1-t) (h : ρ*(1-t) < (2-t)*(1-ρ*t)) : 0 < V ρ A t := by
  have z : 0 < n ρ t-(1-ρ*t) := by
    unfold n
    linarith [mul_pos (sub_pos.mpr y) (sub_pos.mpr p)]
  unfold V
  linarith [mul_pos (sub_pos.mpr p) z,mul_le_mul_of_nonneg_right f (sub_pos.mpr w).le]

def origin (ρ A B t : ℝ) :=
  B ≤ t ∧ L₀ ρ ≤ t ∧ t < 1 ∧ ρ*t < 1 ∧ A*(1-ρ*t) ≤ 1-t ∧
  (A*(1-ρ*t) < 1-t ∨ 1 < ρ*A) ∧ ρ*A < 2-t ∧ 0 < V ρ A t

theorem origin.cut (s : origin ρ A B t) (u : 0 < ρ) (a : 0 < A) (p : 0 < B) :
    cut ρ A B := by
  obtain ⟨j,k,b,w,f,e,h,v⟩ := s
  have n₁ : ∀ᶠ l in 𝓝 t, l < 1 := lt_near b continuousAt_id continuousAt_const
  have n₂ : ∀ᶠ l in 𝓝 t, ρ*l < 1 := lt_near w (by fun_prop) continuousAt_const
  have n₃ : ∀ᶠ l in 𝓝 t, ρ*A < 2-l := lt_near h continuousAt_const (by fun_prop)
  have n₄ : ∀ᶠ l in 𝓝 t, 0 < V ρ A l := positive_near v (by unfold V n; fun_prop)
  have n₅ : ∀ᶠ l in 𝓝 t, t < l → A*(1-ρ*l) < 1-l := by
    rcases e with e|e
    · have z : ∀ᶠ l in 𝓝 t, A*(1-ρ*l) < 1-l := lt_near e (by fun_prop) (by fun_prop)
      exact z.mono fun _ s _ => s
    exact Eventually.of_forall fun l hl => by linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr hl)]
  obtain ⟨l,i,y,z,o,r,d⟩ := right_choice (n₁.and (n₂.and (n₃.and (n₄.and n₅))))
  have q := k.trans_lt i
  exact slide (p.trans (j.trans_lt i)) y z
    (by linarith [L₀_eq u,mul_pos u (sub_pos.mpr q)]) (d i) o r (j.trans_lt i) a

theorem intermediate (y : 1 < ρ) (a : 0 < A) (p : 0 < B) (b : B < 1)
    (k : ρ*A < 2-B) (v : 0 < V ρ A B) (i : B ≤ t) (f : A*(1-ρ*t) ≤ 1-t)
    (e : A*(1-ρ*t) < 1-t ∨ 1 < ρ*A) (j : t < 1) (w : ρ*t < 1)
    (z : t = B ∨ (A*(1-ρ*t) = 1-t ∧ ρ*A < 2-t)) : cut ρ A B := by
  have u : 0 < ρ := by linarith
  rcases le_total (L₀ ρ) t with r|r
  · apply origin.cut (t:=t) _ u a p
    refine ⟨i,r,j,w,f,e,?_⟩
    rcases z with h|⟨h,d⟩
    · rw [h]
      exact ⟨k,v⟩
    have heq := congrArg (fun x => ρ*x) h
    exact ⟨d,V_test y j w f (by linarith [mul_lt_mul_of_pos_right d (sub_pos.mpr w)])⟩
  let l := L₀ ρ
  have d : 0 < l := (p.trans_le i).trans_le r
  have eq : ρ*(1+2*l) = 2 := L₀_eq u
  have q : ρ*l < 1 := by linarith
  have lt : l < 1 := by nlinarith
  have gap : ρ*(1-l) < (2-l)*(1-ρ*l) := by
    have h : (2-l)*(1-ρ*l)-ρ*(1-l) = ρ*l/2 := by linear_combination (l/2-1)*eq
    linarith [mul_pos u d]
  have F₀ : A*(1-ρ*l) ≤ 1-l ∧ (A*(1-ρ*l) < 1-l ∨ 1 < ρ*A) := by
    rcases lt_or_ge (ρ*A) 1 with n|n
    · have a₁ : A < 1 := by nlinarith
      have g : A*(1-ρ*l) < 1-l := by
        linarith [mul_lt_mul_of_pos_right a₁ (sub_pos.mpr q),mul_pos (sub_pos.mpr y) d]
      exact ⟨g.le,.inl g⟩
    have g := mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr (show t ≤ l from r))
    exact ⟨by linarith,e.imp_left fun h => by linarith⟩
  have z₀ : ρ*A < 2-l :=
    (mul_lt_mul_iff_left₀ (sub_pos.mpr q)).mp (by
      linarith [mul_le_mul_of_nonneg_left F₀.1 u.le])
  exact origin.cut (t:=l) ⟨i.trans r,le_rfl,lt,q,F₀.1,F₀.2,z₀,V_test y lt q F₀.1 gap⟩ u a p

theorem high_cut (y : 1 < ρ) (a : 0 < A) (p : 0 < B) (b : B < 1)
    (k : ρ*A < 2-B) (v : 0 < V ρ A B) (c : A ≤ 1 ∨ C ρ A < 0) : cut ρ A B := by
  have w := V_lead a b v
  rcases lt_or_ge (A*(1-ρ*B)) (1-B) with e|e
  · exact intermediate y a p b k v le_rfl e.le (.inl e) b w (.inl rfl)
  have u : 0 < ρ := by linarith
  have h : 1 < A := by
    by_contra! i
    linarith [mul_le_mul_of_nonneg_right i (sub_pos.mpr w).le,mul_pos (sub_pos.mpr y) p]
  have j : 0 < ρ*A-1 := by nlinarith
  let t := (A-1)/(ρ*A-1)
  have i : B ≤ t := (le_div_iff₀ j).mpr (by linarith)
  have l : t < 1 := (div_lt_one j).mpr (by nlinarith)
  have d : ρ*t < 1 := by
    unfold t
    rw [← mul_div_assoc,div_lt_one j]
    linarith
  have g : A*(1-ρ*t) = 1-t := by
    have eq : t*(ρ*A-1) = A-1 := div_mul_cancel₀ _ j.ne'
    linarith
  have z : ρ*A < 2-t := by
    have m := neg_pos.mpr (c.resolve_left h.not_ge)
    rw [C_factor] at m
    have lt : t < 2-ρ*A := (div_lt_iff₀ j).mpr (by linarith)
    linarith
  exact intermediate y a p b k v i g.le (.inr (sub_pos.mp j)) l d (.inr ⟨g,z⟩)

theorem Point.inA_iff (z : Point) : z.inA ↔ z.aTest := by
  rw [cut_iff]
  constructor
  · rintro ⟨⟨u,a,p⟩,h⟩
    rcases le_or_gt z.ρ 1 with l|l
    · obtain ⟨b,i,f⟩ := h.low u a l
      exact ⟨⟨u,a,p⟩,b,.inl ⟨l,i,f⟩⟩
    obtain ⟨b,k,w,c⟩ := h.high a l
    exact ⟨⟨u,a,p⟩,b,.inr ⟨l,k,w,c⟩⟩
  rintro ⟨⟨u,a,p⟩,b,⟨l,i,f⟩|⟨l,k,w,c⟩⟩
  · exact ⟨⟨u,a,p⟩,low_cut u a p l b i f⟩
  exact ⟨⟨u,a,p⟩,high_cut l a p b k w c⟩

end Small

end TriangleRegions
