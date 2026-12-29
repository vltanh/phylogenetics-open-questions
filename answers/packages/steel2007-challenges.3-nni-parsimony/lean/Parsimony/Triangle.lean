module
public import Parsimony.Rows
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

/-! The correlation, lower bias and fixed singleton probability share a rational
parameter. The admissible messages form a triangle in (present, delta) coordinates. -/

def corr (y : ℝ) := (2*y^2+6*y+3)/(2*(y^2+4*y+2))
def low (y : ℝ) := y/(1+y)
def base (y : ℝ) := 2*(y+1)^2/(2*y^2+6*y+3)
def fixed (y : ℝ) := base y * low y
def slope (y : ℝ) := (4*y^3+24*y^2+28*y+9)/(2*(2*y+1)*(y^2+4*y+2))

def getS (a b c d : ℝ) := a+c-3*a*c/2+b*d/2
def getD (h a b c d : ℝ) := h*(b+d-(a*d+b*c)/2)

def Triangle (y s d : ℝ) :=
  base y < s ∧ d ≤ corr y*s ∧ fixed y + slope y*(s-base y) ≤ d

variable {y s d : ℝ}

theorem limits (hy : 0 < y) :
    0 < base y ∧ base y < 1 ∧ 0 < low y ∧ low y < corr y ∧ corr y < 1 := by
  unfold base low corr
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  all_goals field_simp; nlinarith [sq_nonneg y]

theorem slope_eq (hy : 0 < y) :
    slope y * (1-base y) = corr y - fixed y := by
  unfold slope fixed base low corr
  field_simp
  ring

theorem slope_gt (hy : 0 < y) : low y < slope y := by
  obtain ⟨_,hs,_,hx,_⟩ := limits hy
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hs.le)
  rw [slope_eq hy]
  unfold fixed
  linarith

theorem barycentric (hy : 0 < y) (ht : Triangle y s d) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 < w ∧ u+v+w = 1 ∧
      u * base y + v * base y + w = s ∧
      u * fixed y + v * (base y*corr y) + w * corr y = d := by
  obtain ⟨hs,hs',_,hx,_⟩ := limits hy
  have hp : 0 < base y * (corr y-low y) := mul_pos hs (sub_pos.mpr hx)
  let u := (corr y*s-d)/(base y*(corr y-low y))
  let v := (d-fixed y-slope y*(s-base y))/(base y*(corr y-low y))
  let w := (s-base y)/(1-base y)
  have hc := slope_eq hy
  have hw : w*(1-base y) = s-base y := div_mul_cancel₀ _ (sub_ne_zero.mpr hs'.ne')
  have hu : u*(base y*(corr y-low y)) = corr y*s-d := div_mul_cancel₀ _ hp.ne'
  have hv : v*(base y*(corr y-low y)) = d-fixed y-slope y*(s-base y) :=
    div_mul_cancel₀ _ hp.ne'
  have ht' : u+v+w = 1 := by
    apply mul_right_cancel₀ hp.ne'
    unfold fixed at hc hv
    linear_combination hu + hv + slope y * hw - w * hc - corr y * hw
  have hx' : u * base y + v * base y + w = s := by
    linear_combination base y * ht' + hw
  exact ⟨u,v,w,div_nonneg (sub_nonneg.mpr ht.2.1) hp.le,
    div_nonneg (by linarith [ht.2.2]) hp.le,div_pos (sub_pos.mpr ht.1) (sub_pos.mpr hs'),
    ht',hx',by unfold fixed; linear_combination corr y * hx' - hu⟩

def LinearTest (f : ℝ → ℝ → ℝ) := ∀ a b c i j u v w : ℝ,
  u+v+w = 1 → f (u*a+v*c+w) (u*b+v*i+w*j) = u*f a b + v*f c i + w*f 1 j

theorem interpolate (hy : 0 < y) (ht : Triangle y s d) (f : ℝ → ℝ → ℝ)
    (hf : LinearTest f) (hb : 0 ≤ f (base y) (fixed y))
    (hq : 0 ≤ f (base y) (base y*corr y)) (hr : 0 ≤ f 1 (corr y)) :
    0 ≤ f s d ∧ (0 < f 1 (corr y) → 0 < f s d) := by
  obtain ⟨u,v,w,hu,hv,hw,e,rfl,rfl⟩ := barycentric hy ht
  rw [hf _ _ _ _ _ u v w e]
  constructor
  · positivity
  · intro hx
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hw hx)

def spare (y a b c d : ℝ) := getD (corr y) a b c d - fixed y -
  slope y*(getS a b c d - base y)

def feasible (y a b c d : ℝ) :=
  0 ≤ getS a b c d - base y ∧ 0 ≤ spare y a b c d

theorem mirror {a b c : ℝ} (h : feasible y a b c d) : feasible y c d a b := by
  unfold feasible spare getD getS at *
  constructor <;> linarith [h.1,h.2]

theorem extend (hy : 0 < y) (ht : Triangle y s d) {a b : ℝ}
    (hb : feasible y a b (base y) (fixed y))
    (hq : feasible y a b (base y) (base y*corr y))
    (hr : feasible y a b 1 (corr y)) :
    feasible y a b s d ∧ (0 < getS a b 1 (corr y) - base y → 0 < getS a b s d - base y) := by
  have z := interpolate hy ht (fun c e => getS a b c e - base y)
    (by
      intro i j k m n u v w e
      unfold getS
      linear_combination (base y - a) * e) hb.1 hq.1 hr.1
  have t := interpolate hy ht (fun c e => spare y a b c e)
    (by
      intro i j k m n u v w e
      unfold spare getS getD
      linear_combination (fixed y - corr y*b + slope y*(a-base y)) * e) hb.2 hq.2 hr.2
  exact ⟨⟨z.1,t.1⟩,z.2⟩

end Parsimony
