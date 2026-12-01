module
public import StarBias.Finite

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- An affine difference with no sign crossing at interval endpoints has the same weak
order at every two interior points. The zero function is treated explicitly. -/
theorem affine_no_cross (p q : Affine) (l u a b : ℝ)
    (ha : l < a ∧ a < u) (hb : l < b ∧ b < u)
    (hc : 0 ≤ (evalR p l - evalR q l) * (evalR p u - evalR q u)) :
    (evalR p a ≤ evalR q a ↔ evalR p b ≤ evalR q b) := by
  let c : ℝ := (p.1 : ℝ) - (q.1 : ℝ)
  let d : ℝ := (p.2 : ℝ) - (q.2 : ℝ)
  have hlo : evalR p l - evalR q l = c + d*l := by dsimp [evalR,c,d]; ring
  have hup : evalR p u - evalR q u = c + d*u := by dsimp [evalR,c,d]; ring
  have hpa : evalR p a - evalR q a = c + d*a := by dsimp [evalR,c,d]; ring
  have hpb : evalR p b - evalR q b = c + d*b := by dsimp [evalR,c,d]; ring
  rw [hlo,hup] at hc
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rcases mul_nonneg_iff.mp hc with hp | hn
    · have ea : 0 < c+d*a := by
        have hm := mul_lt_mul_of_neg_left ha.2 hd
        linarith
      have eb : 0 < c+d*b := by
        have hm := mul_lt_mul_of_neg_left hb.2 hd
        linarith
      constructor <;> intro hh <;> exfalso <;> linarith
    · have ea : c+d*a < 0 := by
        have hm := mul_lt_mul_of_neg_left ha.1 hd
        linarith
      have eb : c+d*b < 0 := by
        have hm := mul_lt_mul_of_neg_left hb.1 hd
        linarith
      constructor <;> intro hh <;> linarith
  · have hh : evalR p a - evalR q a = evalR p b - evalR q b := by
      rw [hpa,hpb,hd]; ring
    constructor <;> intro hh' <;> linarith
  · rcases mul_nonneg_iff.mp hc with hp | hn
    · have ea : 0 < c+d*a := by
        have hm := mul_lt_mul_of_pos_left ha.1 hd
        linarith
      have eb : 0 < c+d*b := by
        have hm := mul_lt_mul_of_pos_left hb.1 hd
        linarith
      constructor <;> intro hh <;> exfalso <;> linarith
    · have ea : c+d*a < 0 := by
        have hm := mul_lt_mul_of_pos_left ha.2 hd
        linarith
      have eb : c+d*b < 0 := by
        have hm := mul_lt_mul_of_pos_left hb.2 hd
        linarith
      constructor <;> intro hh <;> linarith

/-- Identical weak orders yield identical minimizing sets, including every tie. -/
theorem minR_eq_of_order {n : ℕ} (f g : Fin n → ℝ)
    (h : ∀ i j, f i ≤ f j ↔ g i ≤ g j) : minR f = minR g := by
  classical
  ext i
  simp only [minR, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' (fun j => h i j)

/-- Equality of all relevant score orders preserves the complete randomized UPGMA law. -/
theorem kernel_eq_of_order (a b : ℝ) (g h t : Fin 15)
    (hfirst : ∀ p q : Fin 6,
      evalR (firstForm g h p) a ≤ evalR (firstForm g h q) a ↔
        evalR (firstForm g h p) b ≤ evalR (firstForm g h q) b)
    (hsecond : ∀ p : Fin 6, ∀ i j : Fin 3,
      evalR (secondForm g h p i) a ≤ evalR (secondForm g h p j) a ↔
        evalR (secondForm g h p i) b ≤ evalR (secondForm g h p j) b) :
    kernel a g h t = kernel b g h t := by
  have hm := minR_eq_of_order _ _ hfirst
  have hs := fun p => minR_eq_of_order _ _ (hsecond p)
  simp only [kernel,hm,hs]

/-- Exact interpolation from each open refined interval to its rational midpoint. -/
theorem refined_kernel (r : Fin 5) (a : ℝ)
    (ha : (lower r : ℝ) < a ∧ a < (upper r : ℝ)) (g h t : Fin 15) :
    kernel a g h t = (kernelQ (representative (refinedClass r)) g h t : ℝ) := by
  have hlu : (lower r : ℝ) < (upper r : ℝ) := by fin_cases r <;> norm_num [lower,upper]
  let b : ℝ := (((lower r + upper r)/2 : ℚ) : ℝ)
  have hb : (lower r : ℝ) < b ∧ b < (upper r : ℝ) := by
    dsimp [b]; push_cast; constructor <;> linarith
  have hc := refined_certificates r g h
  have eqb : kernel a g h t = kernel b g h t := by
    apply kernel_eq_of_order
    · intro p q
      apply affine_no_cross _ _ _ _ _ _ ha hb
      have hq := hc.1 p q
      dsimp [NoCross,evalQ,evalR] at hq ⊢
      exact_mod_cast hq
    · intro p i j
      apply affine_no_cross _ _ _ _ _ _ ha hb
      have hq := hc.2 p i j
      dsimp [NoCross,evalQ,evalR] at hq ⊢
      exact_mod_cast hq
  rw [eqb]
  change kernel (((lower r + upper r)/2 : ℚ) : ℝ) g h t = _
  rw [kernel_cast,refined_representatives]

/-- Every admissible normalized numbering belongs to a class. -/
theorem class_exists (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ c : Fin 7, Class a c := by
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · exact ⟨0, by simpa [Class] using h0.symm⟩
  rcases lt_trichotomy a (1/2) with h | h | h
  · exact ⟨1, by simpa [Class] using And.intro h0 h⟩
  · exact ⟨2, by simpa [Class] using h⟩
  rcases lt_trichotomy a (2/3) with h' | h' | h'
  · exact ⟨3, by simpa [Class] using And.intro h h'⟩
  · exact ⟨4, by simpa [Class] using h'⟩
  rcases lt_or_eq_of_le ha1 with h1 | h1
  · exact ⟨5, by simpa [Class] using And.intro h' h1⟩
  · exact ⟨6, by simpa [Class] using h1⟩

/-- The complete seven-class reduction covers every real numbering, not only tested points. -/
theorem class_kernel (a : ℝ) (c : Fin 7) (ha : Class a c) (g h t : Fin 15) :
    kernel a g h t = (kernelQ (representative c) g h t : ℝ) := by
  fin_cases c
  · have hh : a = 0 := by simpa [Class] using ha
    subst a
    simpa [representative] using kernel_cast 0 g h t
  · have hh : 0 < a ∧ a < 1/2 := by simpa [Class] using ha
    rcases lt_trichotomy a (1/3) with hlt | heq | hgt
    · simpa [refinedClass] using refined_kernel 0 a (by norm_num [lower,upper]; exact ⟨hh.1,hlt⟩) g h t
    · subst a
      change kernel (1/3 : ℝ) g h t = (kernelQ (representative 1) g h t : ℝ)
      rw [show (1/3 : ℝ) = ((1/3 : ℚ) : ℝ) by norm_num, kernel_cast, third_point]
    · simpa [refinedClass] using refined_kernel 1 a (by norm_num [lower,upper]; exact ⟨hgt,hh.2⟩) g h t
  · have hh : a = 1/2 := by simpa [Class] using ha
    subst a
    simpa [representative] using kernel_cast (1/2) g h t
  · have hh : 1/2 < a ∧ a < 2/3 := by simpa [Class] using ha
    simpa [refinedClass] using refined_kernel 2 a (by simpa [lower,upper] using hh) g h t
  · have hh : a = 2/3 := by simpa [Class] using ha
    subst a
    simpa [representative] using kernel_cast (2/3) g h t
  · have hh : 2/3 < a ∧ a < 1 := by simpa [Class] using ha
    rcases lt_trichotomy a (3/4) with hlt | heq | hgt
    · simpa [refinedClass] using refined_kernel 3 a (by norm_num [lower,upper]; exact ⟨hh.1,hlt⟩) g h t
    · subst a
      simpa [representative] using kernel_cast (3/4) g h t
    · simpa [refinedClass] using refined_kernel 4 a (by norm_num [lower,upper]; exact ⟨hgt,hh.2⟩) g h t
  · have hh : a = 1 := by simpa [Class] using ha
    subst a
    simpa [representative] using kernel_cast 1 g h t

end StarBias
