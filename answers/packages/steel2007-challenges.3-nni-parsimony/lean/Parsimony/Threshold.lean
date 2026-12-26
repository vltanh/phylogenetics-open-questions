module
public import Parsimony.Sharp
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def poly (y : ℝ) := 8*y^5 + 44*y^4 + 68*y^3 + 15*y^2 - 22*y - 9

variable {r y : ℝ}

theorem corr_lt (hr : 0 < r) (hy : r < y) : corr r < corr y := by
  have h := hr.trans hy
  unfold corr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (sub_pos.mpr hy) (show 0 < 2*r*y+r+y by positivity)]

theorem cross (hr : 0 < r) (hy : r < y) : poly r * y^2 < poly y * r^2 := by
  have h := hr.trans hy
  apply sub_pos.mp
  rw [show poly y * r^2 - poly r * y^2 =
    (y-r)*(8*r^4*y^2+8*r^3*y^3+44*r^3*y^2+8*r^2*y^4+44*r^2*y^3+
      68*r^2*y^2+22*r*y+9*r+9*y) by unfold poly; ring]
  exact mul_pos (sub_pos.mpr hy) (by positivity)

theorem boundary (hy : 0 < y) :
    2*low y-(low y)^2-(corr y)^2 = poly y / (4*(y+1)^2*(y^2+4*y+2)^2) := by
  unfold low corr poly
  field_simp
  ring

theorem root : ∃ r, 0 < r ∧ poly r = 0 ∧
    116412549225/10^12 < (1-corr r)/2 ∧ (1-corr r)/2 < 116412549226/10^12 := by
  let a : ℝ := 55899719920/10^11
  let b : ℝ := 55899719921/10^11
  have h : Continuous poly := by unfold poly; fun_prop
  obtain ⟨r,⟨lo,hi⟩,hr⟩ := intermediate_value_Icc (by norm_num [a,b] : a ≤ b)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc (poly a) (poly b) by norm_num [poly,a,b,Set.mem_Icc])
  have ar : 0 < a := by norm_num [a]
  have rr := ar.trans_le lo
  have lower : corr a ≤ corr r := lo.eq_or_lt.elim (fun t => le_of_eq (congrArg corr t))
    (fun t => (corr_lt ar t).le)
  have upper : corr r ≤ corr b := hi.eq_or_lt.elim (fun t => le_of_eq (congrArg corr t))
    (fun t => (corr_lt rr t).le)
  have u : 116412549225/10^12 < (1-corr b)/2 := by norm_num [corr,b]
  have l : (1-corr a)/2 < 116412549226/10^12 := by norm_num [corr,a]
  exact ⟨r,rr,hr,u.trans_le (by gcongr),lt_of_le_of_lt (by gcongr) l⟩

theorem below {p : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hle : p ≤ (1-corr r)/2) :
    ∃ y, 0 < y ∧ 1-2*p = corr y ∧ r ≤ y := by
  have h : 3/4 < corr r := by
    unfold corr
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨x,hx,hx',e⟩ := solve_corr (by linarith : 3/4 < 1-2*p) (by linarith)
  obtain ⟨y,hy,hc,_⟩ := parameter hx hx' e
  refine ⟨y,hy,hc,?_⟩
  by_contra! h
  linarith [corr_lt hy h]

theorem corr_eq (hy : 0 < y) : corr y * (4-2*(low y)^2) = 3-(low y)^2 := by
  unfold corr low
  field_simp
  ring

theorem threshold : ∃ p₀ : ℝ, 116412549225/10^12 < p₀ ∧ p₀ < 116412549226/10^12 ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ v, bounded v p p → 0 < meanGap v) ∧
    (∀ p : ℝ, 0 < p → p < p₀ → ∃ μ : ℝ, 0 < μ ∧ ∀ v, bounded v p p →
      μ ≤ meanGap v ∧ ∀ m, bad v m ≤ Real.exp (-(m : ℝ)*(μ^2/2))) ∧
    (∀ p : ℝ, p₀ < p → p < 1/2 → ∃ n, meanGap (witness p n) < 0) := by
  obtain ⟨r,hr,hz,l,u⟩ := root
  refine ⟨(1-corr r)/2,l,u,?_,?_,?_⟩
  · intro p hp hle
    obtain ⟨y,hy,hc,hry⟩ := below hp hr hle
    obtain ⟨_,_,hl,hx,hh⟩ := limits hy
    apply region_positive
    refine ⟨low y,hl,hx.trans hh,by rw [hc,corr_eq hy],?_⟩
    have ph : 0 ≤ poly y := by
      rcases hry.eq_or_lt with e|e
      · rw [← e,hz]
      · have t := cross hr e
        rw [hz,zero_mul] at t
        exact (pos_of_mul_pos_left t (sq_nonneg r)).le
    have b : 0 ≤ 2*low y-(low y)^2-(corr y)^2 := by
      rw [boundary hy]
      positivity
    rw [hc]
    linarith
  · intro p hp hp'
    obtain ⟨y,hy,hc,hry⟩ := below hp hr hp'.le
    have hlt : r < y := hry.lt_of_ne (by intro eq; rw [eq] at hp'; linarith)
    have ph : 0 < poly y := by
      have t := cross hr hlt
      rw [hz,zero_mul] at t
      exact pos_of_mul_pos_left t (sq_nonneg r)
    obtain ⟨hs,_,hl,hx,hh⟩ := limits hy
    have m₀ : 0 < 2*low y-(low y)^2-(corr y)^2 := by
      rw [boundary hy]
      positivity
    have m : 0 < minimum (low y) (corr y) :=
      lt_min (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) (by positivity))
        (mul_pos (hl.trans hx) m₀)
    let g := (base y)^4/4 * minimum (low y) (corr y)
    have hg : 0 < g := by unfold g; positivity
    refine ⟨min (1/2) g,lt_min (by norm_num) hg,?_⟩
    intro v hv
    have box {t : Fringe} (ht : within p p t) :
        base y ≤ present t ∧ low y ≤ bias t ∧ bias t ≤ corr y := by
      obtain ⟨a,b,c⟩ := inner hy hc ht
      exact ⟨a.le,b.le,c⟩
    have lb : g ≤ meanGap v := lower_gap hs hl hh (by linarith [hv.1]) m.le
      (box hv.2.2.1) (box hv.2.2.2.1) (box hv.2.2.2.2.1) (box hv.2.2.2.2.2)
    have lm := (min_le_right (1/2) g).trans lb
    exact ⟨lm, mean_tail (valid hv hp.le (by linarith))
      (lt_min (by norm_num) hg) (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) lm⟩
  · intro p hgt hp'
    have hp : 0 < p := by linarith
    by_contra! bad
    obtain ⟨x,hx,hx',e,t⟩ := necessary hp hp' bad
    obtain ⟨y,hy,hc,ex⟩ := parameter hx hx' e
    have hyr : y < r := by
      by_contra! h
      rcases h.eq_or_lt with h|h
      · rw [h] at hgt; linarith
      · linarith [corr_lt hr h]
    have ph : 0 ≤ poly y := by
      have b := boundary hy
      rw [ex,hc] at t
      have he := (le_div_iff₀ (by positivity : 0 < 4*(y+1)^2*(y^2+4*y+2)^2)).mp
        (show 0 ≤ poly y / (4*(y+1)^2*(y^2+4*y+2)^2) by rw [← b]; linarith)
      simpa using he
    have c := cross hy hyr
    rw [hz,zero_mul] at c
    exact (not_lt.mpr (by positivity)) c

end Parsimony
