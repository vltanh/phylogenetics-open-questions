module

public import PairwiseBlob.Graph

@[expose] public section

namespace PairwiseBlob

/-- Theorem 3.1: the six matching identities, without probabilistic hypotheses. -/
theorem balanced_collision (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleKernel q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) =
      triangleReduced k f g a b c d := by
  have hu2 : u^2 ≠ 0 := pow_ne_zero 2 hu
  have hden : 2*q^2*u^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)) hu2
  have hk : f*g/u^2 = k := (div_eq_iff hu2).2 (by nlinarith [hfg])
  have hs : (1+q^2)/(2*q^2*u^2) = 1 := by
    rw [← hshape]
    exact div_self hden
  calc
    cycleKernel q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) =
        ![a*b*f,a*c*g,a*d,b*c*(f*g/u^2),
          b*d*f*((1+q^2)/(2*q^2*u^2)),c*d*g*((1+q^2)/(2*q^2*u^2))] := by
      funext i
      fin_cases i <;> simp [cycleKernel] <;> field_simp [hq,hu,ht] <;> ring
    _ = triangleReduced k f g a b c d := by simp [hk,hs,triangleReduced]

/-- Theorem 3.2: explicit positive shape parameters. -/
theorem shape_parameters (k F : ℝ) (hk : 0 < k) (hF : k < F) :
    0 < shapeU k F ∧ 0 < shapeQ k F ∧ shapeQ k F < 1 ∧
    (shapeU k F)^2*k = F ∧
    2*(shapeQ k F)^2*(shapeU k F)^2 = 1+(shapeQ k F)^2 ∧
    (shapeQ k F*shapeU k F)^2*(2*F-k) = F := by
  have hF0 : 0 < F := lt_trans hk hF
  have hden : 0 < 2*F-k := by linarith
  have hu : 0 < shapeU k F := Real.sqrt_pos.2 (div_pos hF0 hk)
  have hq : 0 < shapeQ k F := Real.sqrt_pos.2 (div_pos hk hden)
  have hu2 : (shapeU k F)^2 = F/k := Real.sq_sqrt (le_of_lt (div_pos hF0 hk))
  have hq2 : (shapeQ k F)^2 = k/(2*F-k) :=
    Real.sq_sqrt (le_of_lt (div_pos hk hden))
  have hq2lt : (shapeQ k F)^2 < 1 := by
    rw [hq2]
    exact (div_lt_one hden).2 (by linarith)
  have hq1 : shapeQ k F < 1 := (sq_lt_one_iff₀ hq.le).1 hq2lt
  refine ⟨hu,hq,hq1,?_,?_,?_⟩
  · rw [hu2]
    field_simp [ne_of_gt hk,ne_of_gt hden]
  · rw [hu2,hq2]
    field_simp [ne_of_gt hk,ne_of_gt hden]
    <;> ring
  · rw [mul_pow,hu2,hq2]
    field_simp [ne_of_gt hk,ne_of_gt hden]
    <;> ring

/-- Theorem 3.3: polynomial inequalities ensure all four new pendants are interior. -/
theorem pendant_bounds (k F f g q u a b c d : ℝ)
    (hk : 0 < k) (hF : k < F) (hf : 0 < f) (hg : 0 < g)
    (hq : 0 < q) (hu : 0 < u)
    (hu2 : u^2*k = F) (hqu2 : (q*u)^2*(2*F-k) = F)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a^2*F < k)
    (hbB : b^2*f^2*(2*F-k) < F)
    (hcB : c^2*g^2*(2*F-k) < F)
    (hdB : 4*d^2*(2*F-k) < F) :
    (0 < a*u ∧ a*u < 1) ∧
    (0 < b*f/(q*u) ∧ b*f/(q*u) < 1) ∧
    (0 < c*g/(q*u) ∧ c*g/(q*u) < 1) ∧
    (0 < 2*d/(q*u) ∧ 2*d/(q*u) < 1) := by
  have hden : 0 < 2*F-k := by linarith
  have hqu : 0 < q*u := mul_pos hq hu
  have haU : 0 < a*u := mul_pos ha hu
  have haSq : (a*u)^2 < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hk).mp
    nlinarith [haB,congrArg (fun z : ℝ => a^2*z) hu2]
  have hbSq : (b*f)^2 < (q*u)^2 := by
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    nlinarith [hbB,hqu2]
  have hcSq : (c*g)^2 < (q*u)^2 := by
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    nlinarith [hcB,hqu2]
  have hdSq : (2*d)^2 < (q*u)^2 := by
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    nlinarith [hdB,hqu2]
  refine ⟨⟨haU,(sq_lt_one_iff₀ haU.le).1 haSq⟩,⟨div_pos (mul_pos hb hf) hqu,?_⟩,
    ⟨div_pos (mul_pos hc hg) hqu,?_⟩,⟨div_pos (by linarith) hqu,?_⟩⟩
  · exact (div_lt_one hqu).2 ((sq_lt_sq₀ (mul_pos hb hf).le hqu.le).1 hbSq)
  · exact (div_lt_one hqu).2 ((sq_lt_sq₀ (mul_pos hc hg).le hqu.le).1 hcSq)
  · exact (div_lt_one hqu).2 ((sq_lt_sq₀ (by positivity) hqu.le).1 hdSq)

/-- Theorem 3.4: the new fourth-order coefficient differs by a strict amount. -/
theorem fourth_order_gap (k f g q u t a b c d : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (hfg : u^2*k = f*g) (hshape : 2*q^2*u^2 = 1+q^2) :
    cycleFourth q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u)) (d/(q*t*u)) -
      triangleFourth k a b c d = 2*a*b*c*d*(f*g-k) := by
  have hden : q^2*u^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 hu)
  have hquot : f*g/(q^2*u^2) = 2*f*g-k := (div_eq_iff hden).2 (by
    nlinarith [congrArg (fun z : ℝ => z*(f*g)) hshape,
      congrArg (fun z : ℝ => z*q^2) hfg])
  have heval : cycleFourth q q t t (1/2) (a*u) (b*f/(q*u)) (c*g/(q*u))
      (d/(q*t*u)) = a*b*c*d*(f*g/(q^2*u^2)) := by
    unfold cycleFourth
    field_simp [hq,hu,ht]
    <;> ring
  rw [heval,hquot]
  unfold triangleFourth
  ring

/-- Theorem 4.1(a): the cycle's crossing product is strictly below both alternatives. -/
theorem cycle_product_gaps (x y z w γ a b c d : ℝ) :
    products (cycleKernel x y z w γ a b c d) 0 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*(1-γ)*x*w*(1-y^2) ∧
    products (cycleKernel x y z w γ a b c d) 1 -
      products (cycleKernel x y z w γ a b c d) 2 =
        a*b*c*d*γ*y*z*(1-x^2) := by
  constructor <;> simp [products, cycleKernel] <;> ring

/-- Theorem 4.1(b): the positive four-cycle has a unique smallest quartet product. -/
theorem positive_cycle_unique_minimum (x y z w γ a b c d : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z) (hw : 0 < w) (hγ : 0 < γ ∧ γ < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    hasUniqueMinimum (products (cycleKernel x y z w γ a b c d)) := by
  rcases cycle_product_gaps x y z w γ a b c d with ⟨h0,h1⟩
  have hxs : 0 < 1-x^2 := by nlinarith
  have hys : 0 < 1-y^2 := by nlinarith
  have hx0 := hx.1
  have hy0 := hy.1
  have hγ0 := hγ.1
  have hγ1 : 0 < 1-γ := by linarith [hγ.2]
  have hp0 : 0 < a*b*c*d*(1-γ)*x*w*(1-y^2) := by positivity
  have hp1 : 0 < a*b*c*d*γ*y*z*(1-x^2) := by positivity
  refine ⟨2,?_⟩
  intro j hj
  fin_cases j
  · change products (cycleKernel x y z w γ a b c d) 2 < products (cycleKernel x y z w γ a b c d) 0
    linarith
  · change products (cycleKernel x y z w γ a b c d) 2 < products (cycleKernel x y z w γ a b c d) 1
    linarith
  · exact (hj rfl).elim

/-- Theorem 4.2: the nonanomalous triangle has tied minimum products. -/
theorem triangle_no_unique_minimum (k f g a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : f*g ≤ k) :
    ¬hasUniqueMinimum (products (triangleReduced k f g a b c d)) := by
  have h01 : products (triangleReduced k f g a b c d) 0 =
      products (triangleReduced k f g a b c d) 1 := by
    simp [products,triangleReduced]
    ring
  have h02 : products (triangleReduced k f g a b c d) 0 ≤
      products (triangleReduced k f g a b c d) 2 := by
    have hp : 0 ≤ a*b*c*d := by positivity
    have hh := mul_le_mul_of_nonneg_left h hp
    simp [products,triangleReduced]
    nlinarith [hh]
  rintro ⟨i,hi⟩
  fin_cases i
  · have hh : products (triangleReduced k f g a b c d) 0 < products (triangleReduced k f g a b c d) 1 := by simpa using hi 1 (by decide)
    exact (ne_of_lt hh) h01
  · have hh : products (triangleReduced k f g a b c d) 1 < products (triangleReduced k f g a b c d) 0 := by simpa using hi 0 (by decide)
    exact (ne_of_lt hh) h01.symm
  · have hh : products (triangleReduced k f g a b c d) 2 < products (triangleReduced k f g a b c d) 0 := by simpa using hi 0 (by decide)
    exact not_lt_of_ge h02 hh

/-- Theorem 4.3(a): unique-minimum detection is invariant under any relabelling. -/
theorem unique_minimum_permutation (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    hasUniqueMinimum (v ∘ σ) ↔ hasUniqueMinimum v := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨σ i,?_⟩
    intro j hj
    have hne : σ.symm j ≠ i := by
      intro heq
      apply hj
      simpa using congrArg σ heq
    simpa using hi (σ.symm j) hne
  · rintro ⟨i,hi⟩
    refine ⟨σ.symm i,?_⟩
    intro j hj
    have hne : σ j ≠ i := by
      intro heq
      apply hj
      simpa using congrArg σ.symm heq
    simpa using hi (σ j) hne

/-- Theorem 4.3(b): no positive cycle, in any leaf order, can equal a nonanomalous
triangle's quartet-product array. -/
theorem no_cycle_match_nonanomalous (k f g a b c d x y z w γ A B C D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : f*g ≤ k)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z) (hw : 0 < w)
    (hγ : 0 < γ ∧ γ < 1) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (σ : Equiv.Perm (Fin 3)) :
    products (cycleKernel x y z w γ A B C D) ∘ σ ≠
      products (triangleReduced k f g a b c d) := by
  intro heq
  have hu := positive_cycle_unique_minimum x y z w γ A B C D hx hy hz hw hγ hA hB hC hD
  have hup := (unique_minimum_permutation _ σ).2 hu
  rw [heq] at hup
  exact triangle_no_unique_minimum k f g a b c d ha hb hc hd h hup

private theorem small_four (A B C D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ e^2*A < 1 ∧ e^2*B < 1 ∧ e^2*C < 1 ∧ e^2*D < 1 := by
  let S := 1+A+B+C+D
  have hS : 0 < S := by dsimp [S]; linarith
  let e := 1/S
  have he : 0 < e := one_div_pos.mpr hS
  have he1 : e < 1 := (div_lt_one hS).2 (by dsimp [S]; linarith)
  have heS : e*S = 1 := one_div_mul_cancel (ne_of_gt hS)
  have hsA : A < S := by dsimp [S]; linarith
  have hsB : B < S := by dsimp [S]; linarith
  have hsC : C < S := by dsimp [S]; linarith
  have hsD : D < S := by dsimp [S]; linarith
  have bound : ∀ X : ℝ, 0 < X → X < S → e^2*X < 1 := by
    intro X hX hXS
    have hEX : e*X < 1 := by
      have hh := mul_lt_mul_of_pos_left hXS he
      linarith [heS]
    have heSq : e^2 < e := by nlinarith
    have hh := mul_lt_mul_of_pos_right heSq hX
    linarith
  exact ⟨e,he,he1,bound A hA hsA,bound B hB hsB,bound C hC hsC,bound D hD hsD⟩

/-- Theorem 4.4: every anomalous positive core admits an open pendant range
satisfying the collision construction. -/
theorem attenuate_pendants (k f g : ℝ) (hk : 0 < k) (hf : 0 < f) (hg : 0 < g)
    (hF : k < f*g) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      e^2*(f*g) < k ∧ e^2*f^2*(2*f*g-k) < f*g ∧
      e^2*g^2*(2*f*g-k) < f*g ∧ 4*e^2*(2*f*g-k) < f*g := by
  have hfg : 0 < f*g := mul_pos hf hg
  have hden : 0 < 2*f*g-k := by linarith
  rcases small_four ((f*g)/k) (f^2*(2*f*g-k)/(f*g))
      (g^2*(2*f*g-k)/(f*g)) (4*(2*f*g-k)/(f*g))
      (by positivity) (by positivity) (by positivity) (by positivity) with
    ⟨e,he,he1,hA,hB,hC,hD⟩
  refine ⟨e,he,he1,?_,?_,?_,?_⟩
  · apply (div_lt_one hk).mp
    convert hA using 1 <;> ring
  · apply (div_lt_one hfg).mp
    convert hB using 1 <;> ring
  · apply (div_lt_one hfg).mp
    convert hC using 1 <;> ring
  · apply (div_lt_one hfg).mp
    convert hD using 1 <;> ring

/-- Theorem 5.1: equal coefficients give equal full pair matrices and logDet values. -/
theorem pairwise_observables_equal (K L : Six) (h : K = L) :
    (∀ p i j, jcPair (K p) i j = jcPair (L p) i j) ∧
    (∀ p, logDet (K p) = logDet (L p)) := by
  subst L
  exact ⟨fun _ _ _ => rfl,fun _ => rfl⟩

/-- Theorem 5.2: any common independent pendant decoration preserves the collision. -/
theorem graft_preserves_equality {α : Type*} [DecidableEq α]
    (block : α → Fin 4) (attachment : α → ℝ) (within : α → α → ℝ)
    (K L : Fin 4 → Fin 4 → ℝ) (h : K = L) :
    graftKernel block attachment within K = graftKernel block attachment within L := by
  subst L
  rfl

/-- Theorem 5.3: no deterministic decoder can distinguish identical pair summaries. -/
theorem no_decoder {D O : Type*} (x y : D) (h : x = y) (A B : O) (hne : A ≠ B) :
    ¬∃ decoder : D → O, decoder x = A ∧ decoder y = B := by
  rintro ⟨decoder,hA,hB⟩
  apply hne
  calc
    A = decoder x := hA.symm
    _ = decoder y := congrArg decoder h
    _ = B := hB

end PairwiseBlob
