module
public import BrownianSearch.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

variable {h : ℝ} {S : State}

theorem harmonic (u v a b r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u + v)
    (ha : r ≤ a * u) (hb : r ≤ b * v) :
    r ≤ (a + b) * (u * v / (u + v)) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_right ha hv, mul_le_mul_of_nonneg_right hb hu]

theorem prune (sep : Separated h S) (hp : 0 < h) :
    1 ≤ S.tips ∧ 0 ≤ S.near ∧ 0 ≤ S.eff ∧ S.near ≤ S.tips * S.eff ∧
    (∀ w ∈ S.piv, 0 < w ∧ h ≤ S.tips * w) ∧
    (∀ e ∈ S.edges, 0 ≤ e ∧ ∃ w ∈ S.piv, e ≤ w) := by
  induction sep with
  | tip => simp
  | @node A B a b l r ha hb pair il ir =>
    obtain ⟨la, na, ea, ca, wa, da⟩ := il
    obtain ⟨lb, nb, eb, cb, wb, db⟩ := ir
    have pa : 0 < A.tips := by linarith
    have pb : 0 < B.tips := by linarith
    let u := a + A.eff
    let v := b + B.eff
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : 0 ≤ v := by unfold v; positivity
    have ua : a + A.near ≤ A.tips * u := by unfold u; nlinarith
    have vb : b + B.near ≤ B.tips * v := by unfold v; nlinarith
    have tot : h ≤ (A.tips + B.tips) * (u + v) := by
      nlinarith [mul_nonneg pa.le hv, mul_nonneg pb.le hu]
    have pos : 0 < u + v := by
      by_contra! e
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) e)) (hp.trans_le tot)
    refine ⟨by change 1 ≤ A.tips + B.tips; linarith,
      le_min (by linarith) (by linarith), div_nonneg (mul_nonneg hu hv) pos.le,
      harmonic u v _ _ _ hu hv pos ((min_le_left _ _).trans ua) ((min_le_right _ _).trans vb),
      ?_, ?_⟩
    · intro w hw
      change w ∈ (u + v) :: A.piv ++ B.piv at hw
      simp only [List.mem_append, List.mem_cons] at hw
      change 0 < w ∧ h ≤ (A.tips + B.tips) * w
      rcases hw with (rfl | e) | e
      · exact ⟨pos, tot⟩
      · obtain ⟨p, t⟩ := wa w e
        exact ⟨p, by nlinarith⟩
      · obtain ⟨p, t⟩ := wb w e
        exact ⟨p, by nlinarith⟩
    · intro e he
      simp only [merge, List.mem_append, List.mem_cons] at he ⊢
      rcases he with (rfl | rfl | eq) | eq
      · exact ⟨ha, _, Or.inl (Or.inl rfl), by linarith⟩
      · exact ⟨hb, _, Or.inl (Or.inl rfl), by linarith⟩
      · obtain ⟨p, w, hw, ew⟩ := da e eq
        exact ⟨p, w, Or.inl (Or.inr hw), ew⟩
      · obtain ⟨p, w, hw, ew⟩ := db e eq
        exact ⟨p, w, Or.inr hw, ew⟩

theorem factor (L : List ℝ) (c : ℝ) (hc : 0 < c) (lo : ∀ w ∈ L, c ≤ w) :
    c ^ L.length ≤ L.prod ∧ ∀ w ∈ L, w * c ^ L.length ≤ c * L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := lo a (by simp)
    obtain ⟨p, q⟩ := ih (fun x h' => lo x (List.mem_cons_of_mem _ h'))
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have tp := (show 0 < c ^ L.length by positivity).trans_le p
    refine ⟨by rw [mul_comm a]; gcongr, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · nlinarith [mul_le_mul_of_nonneg_left p (mul_pos hc (hc.trans_le ha)).le]
    · have r := q w hw
      nlinarith [mul_le_mul_of_nonneg_left r hc.le, mul_le_mul_of_nonneg_left ha (mul_pos hc tp).le]

theorem edgeBound (sep : Separated h S) (hp : 0 < h) (e : ℝ) (he : e ∈ S.edges) :
    e * (h / S.tips) ^ S.piv.length ≤ h / S.tips * S.piv.prod := by
  obtain ⟨nt, _, _, _, piv, edges⟩ := prune sep hp
  have pt : 0 < S.tips := by linarith
  have lo (w : ℝ) (hw : w ∈ S.piv) : h / S.tips ≤ w :=
    (div_le_iff₀ pt).mpr (by rw [mul_comm]; exact (piv w hw).2)
  obtain ⟨_, w, hw, le⟩ := edges e he
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans
    ((factor S.piv _ (by positivity) lo).2 w hw)

end BrownianSearch
