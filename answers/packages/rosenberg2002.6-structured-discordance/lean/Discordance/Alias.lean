module

public import Discordance.TripletPosterior

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

def residue (r t u w x : ℝ) : ℝ := (r+x)*(t+x)*(u+x)*(w+x)

lemma residue_factor {r t u w : ℝ} {x : ℝ} (hx : 0 < x) (he : x = r ∨ x = t ∨ x = u ∨ x = w) :
    1 + (residue r t u w 1 / 6) / (x+1) + (residue r t u w 3 / 2) / (x+3) =
      (residue r t u w 2 / 2) / (x+2) + (residue r t u w 4 / 6) / (x+4) := by
  have hfactor : (x-r)*(x-t)*(x-u)*(x-w) = 0 := by
    rcases he with h | h | h | h <;> simp [h]
  unfold residue
  field_simp
  linarith only [hfactor]

lemma residue_order {r t u w : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u)
    (hw : 0 < w) :
    (residue r t u w 4 / 6) * (residue r t u w 1 / 6) <
      (residue r t u w 3 / 2) * (residue r t u w 2 / 2) := by
  have h (x : ℝ) : (x+4)*(x+1) < (x+3)*(x+2) := by linarith
  have he :
      (residue r t u w 4) * (residue r t u w 1) <
      (residue r t u w 3) * (residue r t u w 2) := by
    unfold residue
    calc
      _ = ((r+4)*(r+1))*((t+4)*(t+1))*((u+4)*(u+1))*((w+4)*(w+1)) := by ring
      _ < ((r+3)*(r+2))*((t+3)*(t+2))*((u+3)*(u+2))*((w+3)*(w+2)) := by
        gcongr ?_ * ?_ * ?_ * ?_ <;> apply h
      _ = _ := by ring
  have h₁ : 0 < residue r t u w 4 * residue r t u w 1 := by unfold residue; positivity
  linarith only [he, h₁]

lemma realize_residues {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (U L : ℝ)
    (a v : ℝ) (ha : a = 4*q/(3*(p+q))) (hv : v = 3*L*(p+q)/(2*c))
    {s : ℝ} (hs : 0 < s) :
    tripletCurve c a (2-a) U v s = U + L*(p/(s+c) + q/(s+(c+2))) := by
  unfold tripletCurve
  rw [show c+a+(2-a) = c+2 by ring, ha, hv]
  field_simp
  ring

lemma scale_residues {p q m n : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ L : ℝ, 0 < L ∧ L < 1/12 ∧ 3*L*(p+q) < 1 ∧ 3*L*(m+n) < 1 := by
  let D := 12*(1+p+q+m+n)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨1/D, by positivity, ?_, ?_, ?_⟩
  all_goals
    field_simp
    unfold D
    linarith

/-- `thm:alias` Every panel of four clock rates admits distinct regular exchange rates. -/
theorem triplet_alias (r t u w : ℝ) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hw : 0 < w) :
    ∃ a b U v a' b' U' v' : ℝ,
      (0 < a ∧ 0 < b ∧ 0 < v ∧ a ≠ 2*b ∧ calibration U v (1/4)) ∧
      (0 < a' ∧ 0 < b' ∧ 0 < v' ∧ a' ≠ 2*b' ∧ calibration U' v' (1/4)) ∧
      a' < a ∧ b < b' ∧
      ∀ s, s = r ∨ s = t ∨ s = u ∨ s = w →
        tripletCurve 1 a b U v s = tripletCurve 2 a' b' U' v' s := by
  let p := residue r t u w 1 / 6
  let q := residue r t u w 3 / 2
  let m := residue r t u w 2 / 2
  let n := residue r t u w 4 / 6
  have hp : 0 < p := by unfold p residue; positivity
  have hq : 0 < q := by unfold q residue; positivity
  have hm : 0 < m := by unfold m residue; positivity
  have hn : 0 < n := by unfold n residue; positivity
  obtain ⟨L, hl, hL, h₁, h₂⟩ := scale_residues hp hq hm hn
  let a := 4*q/(3*(p+q))
  let a' := 4*n/(3*(m+n))
  let v := 3*L*(p+q)/(2*1)
  let v' := 3*L*(m+n)/(2*2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : 0 < a' := by unfold a'; positivity
  have hb : a < 4/3 := by unfold a; field_simp; linarith
  have hb' : a' < 4/3 := by unfold a'; field_simp; linarith
  have hlt : a' < a := by
    have he : n*p < q*m := residue_order hr ht hu hw
    unfold a' a
    field_simp
    linarith only [he]
  have hv : 0 < v := by unfold v; positivity
  have hv' : 0 < v' := by unfold v'; positivity
  refine ⟨a, 2-a, 1/3, v, a', 2-a', 1/3-L, v',
    ⟨ha, by linarith, hv, by intro h; linarith, ?_⟩,
    ⟨ha', by linarith, hv', by intro h; linarith, ?_⟩,
    hlt, by linarith, fun s h => ?_⟩
  · rw [calibration_range]
    simp only [max_le_iff]
    unfold v
    exact ⟨hv.le, by constructor <;> norm_num, by linarith⟩
  · rw [calibration_range]
    simp only [max_le_iff]
    unfold v'
    exact ⟨hv'.le, ⟨by norm_num, by constructor <;> linarith⟩, by linarith⟩
  · have hs : 0 < s := by rcases h with h | h | h | h <;> linarith
    rw [realize_residues (by norm_num : (0:ℝ) < 1) hp hq _ L _ _ rfl rfl hs,
      realize_residues (by norm_num : (0:ℝ) < 2) hm hn _ L _ _ rfl rfl hs]
    norm_num
    have he : 1 + p/(s+1) + q/(s+3) = m/(s+2) + n/(s+4) := residue_factor hs h
    rw [← he]
    ring

end Discordance.Proof
