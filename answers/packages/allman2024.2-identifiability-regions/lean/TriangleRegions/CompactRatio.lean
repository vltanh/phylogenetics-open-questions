module

public import TriangleRegions.RatioOpen

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Ratio

section Forms

variable (v : Ratio) (p s : ℝ)
def denH := v.a*p*(s+v.u*p)+v.b*s*(p+s)
def leftH := v.denH p s+v.b*s^2-v.u*p*s
def rightH := v.denH p s+v.a*v.u*p^2-v.u*p*s
def auxH := s^2+2*v.u*p*s+v.u*p^2
def firstH := v.auxH p s*(v.u*p-v.b*s)-(s+v.u*p)*v.denH p s
def secondH := v.auxH p s*(s-v.a*p)-(p+s)*v.denH p s
def lowerA := v.a*(3*p^3*v.u^2+5*p^2*s*v.u^2+2*p^2*s*v.u+5*p*s^2*v.u+s^3)+
  p^3*v.u^2+p^2*s*v.u^2-p*s^2*v.u^2-s^3*v.u
def lowerB := v.b*(p^3*v.u+5*p^2*s*v.u+5*p*s^2*v.u+2*p*s^2+3*s^3)-
  p^3*v.u^2-p^2*s*v.u^2+p*s^2*v.u+s^3

def signs := 0 ≤ v.denH p s ∧ 0 ≤ v.leftH p s ∧ 0 ≤ v.rightH p s ∧
  0 ≤ v.firstH p s ∧ 0 ≤ v.secondH p s ∧ 0 ≤ v.lowerA p s ∧ 0 ≤ v.lowerB p s

end Forms

variable {v : Ratio} {p s r : ℝ} {m : Mode}

theorem affine (e : p = r*s) :
    v.denH p s = v.D r*s^2 ∧ v.leftH p s = v.E₁ r*s^2 ∧ v.rightH p s = v.E₂ r*s^2 ∧
    v.firstH p s = v.N₁ r*s^3 ∧ v.secondH p s = v.N₂ r*s^3 := by
  subst p
  simp only [firstH,secondH,leftH,rightH,denH,auxH,N₁,N₂,E₁,E₂,D,F,A]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem lower_product (e : p = r*s) :
    r*v.lowerA p s = ((1+r)*v.N₁ r+(v.F r+v.A r*(1+r))*v.E₂ r)*s^3 ∧
      v.lowerB p s = (v.A r*v.N₂ r+(v.F r+v.A r*(1+r))*v.E₁ r)*s^3 := by
  subst p
  unfold lowerA lowerB N₁ N₂ E₁ E₂ D F A
  constructor <;> ring

theorem feasible.homogeneous (h : v.feasible r m) (hs : 0 < s) (e : p = r*s) :
    v.signs p s := by
  have d := h.1.2.2
  have o := h.1.2.1
  have f := h.1.1.F_pos o
  have a := h.1.1.A_pos o
  have n := Mode.lower_nonneg h.2.1
  have l := Mode.upper_nonneg h.2.2.1
  have k := Mode.lower_nonneg h.2.2.2.1
  have j := Mode.upper_nonneg h.2.2.2.2
  obtain ⟨i,b,c,t,y⟩ := affine (v:=v) e
  obtain ⟨al,bl⟩ := lower_product (v:=v) e
  unfold signs
  rw [i,b,c,t,y,← mul_nonneg_iff_of_pos_left o (b:=v.lowerA p s),al,bl]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,
    by positivity,by positivity⟩

theorem signs.finite (h : v.signs p s) (hv : v.valid) (hs : 0 < s) (hp : 0 < p) :
    v.attainable .closed := by
  let r := p/s
  have o : 0 < r := div_pos hp hs
  obtain ⟨i,b,c,t,y⟩ := affine (v:=v) (show p = r*s from (div_mul_cancel₀ _ hs.ne').symm)
  have a := pow_pos hs 2
  have f := pow_pos hs 3
  unfold signs at h
  rw [i,b,c,t,y,mul_nonneg_iff_of_pos_right a,mul_nonneg_iff_of_pos_right a,
    mul_nonneg_iff_of_pos_right a,mul_nonneg_iff_of_pos_right f,mul_nonneg_iff_of_pos_right f] at h
  obtain ⟨d,l,e,n,k,_⟩ := h
  refine (chart v _).mpr ⟨r,⟨hv,o,?_⟩,n,l,k,e⟩
  by_contra! hn
  have dz := le_antisymm hn d
  have u := hv.1
  unfold E₁ at l
  unfold E₂ at e
  rw [dz] at l e
  have b₀ : 0 < v.b := by linarith [mul_pos u o]
  have a₀ : 0 < v.a := pos_of_mul_pos_left
    (show 0 < v.a*(v.u*r^2) by linarith [mul_pos u o]) (by positivity)
  have z := hv.A_pos o
  unfold D at dz
  exact (by positivity : 0 < v.a*r*v.A r+v.b*(1+r)).ne' dz

theorem signs.ends (h : v.signs p (1-p)) (hp : p ∈ Icc 0 1) (hv : v.valid) :
    v.attainable .closed ∨ (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b) := by
  rcases hp.1.eq_or_lt with e|a
  · subst p
    simp [signs,leftH,rightH,firstH,secondH,denH,auxH,lowerA,lowerB] at h
    right; left
    constructor <;> linarith
  rcases hp.2.eq_or_lt with e|b
  · subst p
    simp [signs,leftH,rightH,firstH,secondH,denH,auxH,lowerA,lowerB] at h
    right; right
    have u := hv.1
    constructor
    · apply mul_right_cancel₀ u.ne'
      linarith
    exact (mul_le_mul_iff_left₀ u).mp (by linarith)
  exact .inl (h.finite hv (sub_pos.mpr b) a)

def compactSet := {w : Ratio × Icc (0:ℝ) 1 | w.1.signs w.2 (1-w.2.val)}

theorem compactSet_closed : IsClosed compactSet := by
  unfold compactSet signs lowerA lowerB firstH secondH leftH rightH auxH denH a b u
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

theorem image_compact : {v : Ratio | v.attainable .allowed} ⊆ Prod.fst '' compactSet := by
  intro v h
  obtain ⟨r,s⟩ := (chart _ _).mp h
  have o := s.1.2.1
  have t : 0 < 1+r := by positivity
  have p : r/(1+r) < 1 := (div_lt_one t).mpr (by linarith)
  refine ⟨(v,⟨r/(1+r),by positivity,p.le⟩),s.homogeneous (sub_pos.mpr p) ?_,rfl⟩
  field_simp
  ring

theorem compact_limits (h : v ∈ closure {w : Ratio | w.attainable .allowed}) (hv : v.valid) :
    v.attainable .closed ∨ (v.b = 0 ∧ v.u ≤ v.a) ∨ (v.a = 0 ∧ v.u ≤ v.b) := by
  obtain ⟨⟨w,p⟩,s,rfl⟩ := closure_minimal image_compact
    (isClosedMap_fst_of_compactSpace _ compactSet_closed) h
  exact signs.ends s p.property hv

end Ratio

end TriangleRegions
