module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem point_append {d : ℕ} (x y : Level (d+1)) :
    realPoint (projected (x++y)) = realPoint (projected x) + realPoint (projected y) := by
  funext i
  simp [realPoint, projected, counts]

theorem add_fluctuations {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {xs ys : Level (d+1)} {P Q R : Block d}
    (hP : describes P F h (xs++ys)) (hQ : describes Q F h xs) (hR : describes R F h ys)
    (s : ℝ) (x y : Level (d+1)) :
    fluctuation s P (x++y) = fluctuation s Q x + fluctuation s R y := by
  have hadd (u v : Level (d+1)) : divided s (u++v) = divided s u + divided s v := by
    rw [divided, point_append, smul_add]
    rfl
  have hmean : blockCenter s P = blockCenter s Q + blockCenter s R := by
    funext i
    rw [blockCenter, product_avg hp hh hP hQ hR]
    simp only [hadd, Pi.add_apply, FinLaw.avg_add, FinLaw.avg_const]
    rfl
  rw [fluctuation, hadd, hmean, add_sub_add_comm]
  rfl

theorem product_phi {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) (L : Frame d) (s : ℝ) (t : Vec d)
    {Q : Fin (d+1) → Block d} (hQ : ∀ i, describes (Q i) F h [i])
    {xs : Level (d+1)} {P : Block d} (hP : describes P F h xs) :
    phi L s P t = (xs.map (fun i => phi L s (Q i) t)).prod := by
  induction xs generalizing P with
  | nil =>
    have hnil (f) : P.avg f = f [] := (hP f).symm.trans ((hp h hh).1 f)
    have hzero : fluctuation s P [] = 0 := by
      funext i
      simp [fluctuation, blockCenter, hnil]
    rw [phi, FinLaw.complex_eq, hnil, hnil, Complex.re_add_im]
    simp [angle, hzero, wave_zero]
  | cons i xs ih =>
    obtain ⟨R, hR⟩ := finite_representation hp hh xs
    change describes P F h ([i] ++ xs) at hP
    have hmul (x y : Level (d+1)) :
        wave (angle L s P t (x++y)) = wave (angle L s (Q i) t x) * wave (angle L s R t y) := by
      rw [angle, add_fluctuations hp hh hP (hQ i) hR, map_add, dotProduct_add, wave_add]
      rfl
    rw [List.map_cons, List.prod_cons, ← ih hR, phi, product_cavg hp hh hP (hQ i) hR]
    simp only [hmul, FinLaw.cavg_mul]
    simp only [phi, FinLaw.cavg, Finset.sum_mul, mul_assoc]

private theorem avg_pos_witness {α : Type} {P : FinLaw α} {f : α → ℝ}
    (hf : 0 < P.avg f) : ∃ x ∈ P.support, 0 < f x := by
  by_contra! h
  exact hf.not_ge ((P.avg_mono (g := fun _ => 0) h).trans_eq (P.avg_const 0))

theorem support_grid {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {L : Frame d} (hg : gridded F H L)
    {xs : Level (d+1)} {P : Block d} (hP : describes P F h xs) :
    ∀ y ∈ P.support, onGrid L (realPoint (projected y)) := by
  have hpos (Q : Block d) (y : Level (d+1)) (hy : y ∈ Q.support) :
      0 < Q.avg (fun t => if t = y then 1 else 0) := by
    simp [FinLaw.avg, mul_ite, hy, Q.pos y hy]
  induction xs generalizing P with
  | nil =>
    intro y hy
    have htest := hpos P y hy
    rw [← hP, (hp h hh).1] at htest
    have hy' : y = [] := by
      by_contra hne
      simp [Ne.symm hne] at htest
    subst y
    have hnil : projected ([] : Level (d+1)) = 0 := by ext; simp [projected, counts]
    have hz : realPoint (d := d) 0 = 0 := by ext; simp [realPoint]
    exact ⟨0, by rw [hnil, hz, map_zero]⟩
  | cons i xs ih =>
    intro y hy
    obtain ⟨Q, hQ⟩ := finite_representation hp hh [i]
    obtain ⟨R, hR⟩ := finite_representation hp hh xs
    change describes P F h ([i] ++ xs) at hP
    have htest := hpos P y hy
    rw [product_avg hp hh hP hQ hR] at htest
    obtain ⟨u, hu, hu'⟩ := avg_pos_witness htest
    obtain ⟨v, hv, hv'⟩ := avg_pos_witness hu'
    have heq : u ++ v = y := by
      by_contra hne
      simp [hne] at hv'
    subst y
    obtain ⟨a, ha⟩ := hg h hh i u ((occurrence_iff hQ u).mpr hu)
    obtain ⟨c, hc⟩ := ih hR v hv
    refine ⟨a+c, ?_⟩
    rw [point_append, map_add, ha, hc]
    funext j
    simp [realPoint]

end CriticalCensus
