module

public import CycleSpectral.Defs

public import Brooqs.Common.Spectral.Angles

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Complex Real Phylogenetics

variable {d : ℕ}

def complexPoint (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩

theorem complexPoint_ne {p : ℝ × ℝ} : complexPoint p ≠ 0 ↔ p ≠ (0,0) := by
  rw [Ne,Ne,Complex.ext_iff,Prod.mk.injEq] ; rfl

private lemma arctan_pos {z : ℂ} (hx : 0 < z.re) :
    Real.arctan (z.im / z.re) = Complex.arg z := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hx))
  rw [← Complex.tan_arg]
  exact Real.arctan_tan h.1 h.2

theorem polar_arg {p : ℝ × ℝ} (hp : p ≠ (0,0)) : polar p = Complex.arg (complexPoint p) := by
  let z := complexPoint p
  change (if 0 < z.re then _ else if z.re < 0 then _ else _) = Complex.arg z
  rcases lt_trichotomy 0 z.re with hx|hx|hx
  · exact (ite_eq_left hx).trans (arctan_pos hx)
  · rw [ite_eq_right hx.not_gt, ite_eq_right hx.not_lt]
    change (if 0 ≤ z.im then _ else _) = _
    rcases lt_or_ge z.im 0 with hy|hy
    · rw [ite_eq_right hy.not_ge,Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hx.symm,hy⟩,neg_div]
    have hy' : 0 < z.im := hy.lt_of_ne fun he => complexPoint_ne.mpr hp (Complex.ext hx.symm he.symm)
    rw [ite_eq_left hy,Complex.arg_eq_pi_div_two_iff.mpr ⟨hx.symm,hy'⟩]
  rw [ite_eq_right hx.not_gt, ite_eq_left hx]
  have ht := arctan_pos (z := -z) (show 0 < -z.re from neg_pos.mpr hx)
  rw [Complex.neg_re,Complex.neg_im,neg_div_neg_eq] at ht
  change Real.arctan (z.im / z.re) + (if 0 ≤ z.im then _ else _) = _
  rw [ht]
  rcases lt_or_ge z.im 0 with hy|hy
  · rw [ite_eq_right hy.not_ge, Complex.arg_neg_eq_arg_add_pi_of_im_neg hy]
    ring
  rw [ite_eq_left hy, Complex.arg_neg_eq_arg_sub_pi_iff.mpr
    (hy.eq_or_lt.elim (fun h => Or.inr ⟨h.symm,hx⟩) Or.inl)]
  ring

lemma cycleIndex_true (s i : Fin d) : cycleIndex s i true = s - i := by
  rw [Fin.sub_def]; apply Fin.ext
  change (_ + _ - _) % d = (_ - _ + _) % d
  congr 1; omega

lemma cycleIndex_false (s i : Fin d) : cycleIndex s i false = i + s := by
  rw [add_comm,Fin.add_def]; rfl

def cyclePerm (r : Fin d) (b : Bool) : Equiv.Perm (Fin d) where
  toFun i := cycleIndex r i b
  invFun i := if b then r-i else i-r
  left_inv i := by have : NeZero d := ⟨(lt_of_le_of_lt (Nat.zero_le _) r.isLt).ne'⟩; cases b <;> simp [cycleIndex_true,cycleIndex_false]
  right_inv i := by have : NeZero d := ⟨(lt_of_le_of_lt (Nat.zero_le _) r.isLt).ne'⟩; cases b <;> simp [cycleIndex_true,cycleIndex_false]

lemma cyclePerm_apply (r i : Fin d) (b : Bool) :
    cyclePerm r b i = cycleIndex r i b := rfl

lemma angular_iff {p : Fin d → ℝ × ℝ} {ord : Equiv.Perm (Fin d)} :
    AngularOrder p ord ↔ (∀ i, p i ≠ (0,0)) ∧
      ∃ τ : Equiv.Perm (Fin d), SameCyclicOrder τ ord ∧
        StrictMono fun k => Complex.arg (complexPoint (p (τ k))) := by
  constructor
  · rintro ⟨hn,r,b,hs⟩
    refine ⟨hn,(cyclePerm r b).trans ord,⟨r,?_⟩,?_⟩
    · cases b <;> simp [cyclePerm_apply,cycleIndex_false,cycleIndex_true]
    simpa only [Equiv.trans_apply,cyclePerm_apply,← polar_arg (hn _)] using hs
  rintro ⟨hn,τ,⟨r,h|h⟩,hs⟩
  · exact ⟨hn,r,false,by simpa only [cycleIndex_false, polar_arg (hn _), h] using hs⟩
  exact ⟨hn,r,true,by simpa only [cycleIndex_true, polar_arg (hn _), h] using hs⟩

end CycleSpectral
