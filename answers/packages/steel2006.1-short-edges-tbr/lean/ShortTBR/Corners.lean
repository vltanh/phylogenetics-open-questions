module
public import ShortTBR.Equal
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def bracket (h a b c d : ℝ) := a*b+c*d-h*(a*c+b*d)

theorem endpoint (f : ℝ → ℝ) {l h x : ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (hf : (h-x)*f l + (x-l)*f h = (h-l)*f x) :
    ∃ y, (y = l ∨ y = h) ∧ f y ≤ f x := by
  by_cases hh : f l ≤ f x
  · exact ⟨l,Or.inl rfl,hh⟩
  obtain rfl|he := hx.eq_or_lt
  · exact ⟨l,Or.inl rfl,le_rfl⟩
  refine ⟨h,Or.inr rfl,?_⟩
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr bad),
    mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr (le_of_not_ge hh))]

def minimum (l h : ℝ) := min (2*(1-h)*l^2) (h*(2*l-l^2-h^2))

theorem bracket_min {a b c d l h θ : ℝ} (hl : 0 < l) (hh : h < 1) (hθ : θ ≤ h)
    (ha : l ≤ a ∧ a ≤ h) (hb : l ≤ b ∧ b ≤ h)
    (hc : l ≤ c ∧ c ≤ h) (hd : l ≤ d ∧ d ≤ h) :
    minimum l h ≤ bracket θ a b c d := by
  have base : bracket h a b c d ≤ bracket θ a b c d := by
    unfold bracket
    have ap := hl.trans_le ha.1
    have bp := hl.trans_le hb.1
    have cp := hl.trans_le hc.1
    have dp := hl.trans_le hd.1
    gcongr
  obtain ⟨x,hx,ex⟩ := endpoint (fun x => bracket h x b c d) ha.1 ha.2 (by unfold bracket; ring)
  obtain ⟨y,hy,ey⟩ := endpoint (fun y => bracket h x y c d) hb.1 hb.2 (by unfold bracket; ring)
  obtain ⟨z,hz,ez⟩ := endpoint (fun z => bracket h x y z d) hc.1 hc.2 (by unfold bracket; ring)
  obtain ⟨w,hw,ew⟩ := endpoint (fun w => bracket h x y z w) hd.1 hd.2 (by unfold bracket; ring)
  refine le_trans ?_ (ew.trans (ez.trans (ey.trans (ex.trans base))))
  have lh := ha.1.trans ha.2
  have hp := hl.trans_le lh
  have k := sub_nonneg.mpr lh
  have t := sub_nonneg.mpr hh.le
  have sq := sq_nonneg (h-l)
  have l₁ := mul_nonneg t (mul_nonneg hl.le k)
  have h₁ := mul_nonneg t (mul_nonneg hp.le k)
  have L : minimum l h ≤ 2*(1-h)*l^2 := min_le_left _ _
  have H : minimum l h ≤ h*(2*l-l^2-h^2) := min_le_right _ _
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
    unfold bracket <;> linarith only [l₁,h₁,L,H,sq]

end ShortTBR
