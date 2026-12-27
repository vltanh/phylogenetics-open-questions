module
public import ParityTree.Defs
@[expose] public noncomputable section
namespace ParityTree

theorem concordant (x y z : ℝ) : 0 ≤ x*y ∨ 0 ≤ x*z ∨ 0 ≤ y*z := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz <;>
      first | exact .inl (mul_nonneg hx hy) | exact .inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
            | exact .inr (.inl (mul_nonneg hx hz)) | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
            | exact .inr (.inr (mul_nonneg hy hz)) | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos hy hz))

theorem combine {a x y z b u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Good a x y z) (q : Good b u v w)
    (pos : 0 ≤ (a*u-b*x)*(a*v-b*y)) : Good (a+b) (x+u) (y+v) (z+w) := by
  unfold Good at *
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have g := mul_nonneg (mul_nonneg (add_nonneg ha.le hb.le) hb.le) (sub_nonneg.mpr p)
  have h := mul_nonneg (mul_nonneg (add_nonneg ha.le hb.le) ha.le) (sub_nonneg.mpr q)
  linarith only [show 0 ≤ a*b*((a+b)*(z+w)-(x+u)*(y+v)) by
    convert add_nonneg (add_nonneg g h) pos using 1
    ring]

theorem zero_pair {a x y z d e f : ℝ} (ha : a = 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (p : Good a x y d) (q : Good a x z e) (r : Good a y z f) :
    (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = 0) := by
  have eq {u v g : ℝ} (h : Good a u v g) (u0 : 0 ≤ u) (v0 : 0 ≤ v) : u = 0 ∨ v = 0 := by
    apply mul_eq_zero.mp
    exact le_antisymm (by simpa [Good,ha] using h) (mul_nonneg u0 v0)
  rcases eq p hx hy with x0|y0
  · rcases eq r hy hz with y0|z0
    · exact .inl ⟨x0,y0⟩
    · exact .inr (.inl ⟨x0,z0⟩)
  rcases eq q hx hz with x0|z0
  · exact .inl ⟨x0,y0⟩
  · exact .inr (.inr ⟨y0,z0⟩)

theorem sum_face (p q : Table) (s : Cube) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (p₁ : Good (p s) (p (flipX s)) (p (flipY s)) (p (flipX (flipY s))))
    (p₂ : Good (p s) (p (flipX s)) (p (flipZ s)) (p (flipX (flipZ s))))
    (p₃ : Good (p s) (p (flipY s)) (p (flipZ s)) (p (flipY (flipZ s))))
    (q₁ : Good (q s) (q (flipX s)) (q (flipY s)) (q (flipX (flipY s))))
    (q₂ : Good (q s) (q (flipX s)) (q (flipZ s)) (q (flipX (flipZ s))))
    (q₃ : Good (q s) (q (flipY s)) (q (flipZ s)) (q (flipY (flipZ s)))) :
    Face (fun t => p t + q t) s := by
  unfold Face
  rcases (hp s).eq_or_lt with a|a
  · rcases zero_pair a.symm (hp _) (hp _) (hp _) p₁ p₂ p₃ with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · left
      simp only [Good,← a,u,v,zero_add]
      exact le_trans q₁ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _)) (hq _))
    · right; left
      simp only [Good,← a,u,v,zero_add]
      exact le_trans q₂ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _)) (hq _))
    · right; right
      simp only [Good,← a,u,v,zero_add]
      exact le_trans q₃ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _)) (hq _))
  rcases (hq s).eq_or_lt with b|b
  · rcases zero_pair b.symm (hq _) (hq _) (hq _) q₁ q₂ q₃ with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · left
      simp only [Good,← b,u,v,add_zero]
      exact le_trans p₁ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq _)) (hp _))
    · right; left
      simp only [Good,← b,u,v,add_zero]
      exact le_trans p₂ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq _)) (hp _))
    · right; right
      simp only [Good,← b,u,v,add_zero]
      exact le_trans p₃ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hq _)) (hp _))
  let t := fun r => p s * q r - q s * p r
  rcases concordant (t (flipX s)) (t (flipY s)) (t (flipZ s)) with g|g|g
  · exact .inl (combine a b p₁ q₁ g)
  · exact .inr (.inl (combine a b p₂ q₂ g))
  · exact .inr (.inr (combine a b p₃ q₃ g))

end ParityTree
