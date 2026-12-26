import IndependentSwitching.RateDefs

/-! Source-reviewed, uncompiled proof draft. The square matrix is derived from
the actual product switching kernel. No HMM or graph-identifiability theorem is
assumed in this matrix-level development. -/

open scoped BigOperators
noncomputable section

namespace IndependentSwitching

universe u v

section BitIdentities

theorem bit_transition_mask (p : ℝ) (a b : Bool) :
    bitTransition p a b = bernoulliMass p (Bool.xor a b) := by
  cases a <;> cases b <;> rfl

theorem bit_transition_positive (p : ℝ) (hp : 0 < p ∧ p < 1) (a b : Bool) :
    0 < bitTransition p a b := by
  unfold bitTransition
  split_ifs <;> linarith [hp.1, hp.2]

theorem bit_transition_square (p : ℝ) (a b : Bool) :
    (∑ z : Bool, bitTransition p a z * bitTransition p z b) =
      bitTransition (squaredRate p) a b := by
  cases a <;> cases b <;> simp [Fintype.sum_bool, bitTransition, squaredRate] <;> ring

theorem squared_rate_range (p : ℝ) (hp : 0 < p ∧ p < 1) (hh : p ≠ 1 / 2) :
    0 < squaredRate p ∧ squaredRate p < 1 / 2 := by
  constructor
  · unfold squaredRate
    exact mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)
  · have hs : 0 < (p - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hh)
    unfold squaredRate
    nlinarith

theorem bit_interval_le (p : ℝ) (hp : 0 < p ∧ p < 1 / 2) (a z b : Bool) :
    bitTransition p a z * bitTransition p z b ≤
      bitTransition p a a * bitTransition p a b := by
  cases a <;> cases z <;> cases b <;> simp [bitTransition] <;>
    nlinarith [hp.1, hp.2]

theorem bit_interval_eq_iff (p : ℝ) (hp : 0 < p ∧ p < 1 / 2) (a z b : Bool) :
    bitTransition p a z * bitTransition p z b =
        bitTransition p a a * bitTransition p a b ↔
      (a = b → z = a) := by
  cases a <;> cases z <;> cases b <;> simp [bitTransition] <;>
    nlinarith [hp.1, hp.2]

end BitIdentities

section CubeProducts

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_transition_mask (p : I → ℝ) (x y : I → Bool) :
    cubeTransition p x y = switchMass p (fun i => Bool.xor (x i) (y i)) := by
  unfold cubeTransition switchMass
  apply Finset.prod_congr rfl
  intro i _
  exact bit_transition_mask _ _ _

theorem cube_transition_square (p : I → ℝ) (x y : I → Bool) :
    matrixSquare (cubeTransition p) x y =
      cubeTransition (fun i => squaredRate (p i)) x y := by
  unfold matrixSquare cubeTransition
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitTransition (p i) (x i) b * bitTransition (p i) b (y i))]
  simp_rw [bit_transition_square]

theorem cube_interval_le (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y ≤
      cubeTransition p x x * cubeTransition p x y := by
  unfold cubeTransition
  simp_rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    have hpi : 0 < p i ∧ p i < 1 := ⟨(hp i).1, by linarith [(hp i).2]⟩
    exact (mul_pos (bit_transition_positive _ hpi _ _)
      (bit_transition_positive _ hpi _ _)).le
  · intro i _
    exact bit_interval_le _ (hp i) _ _ _

theorem cube_interval_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y z : I → Bool) :
    cubeTransition p x z * cubeTransition p z y =
        cubeTransition p x x * cubeTransition p x y ↔ cubeBetween x y z := by
  have hpos : ∀ i, 0 < bitTransition (p i) (x i) (z i) *
      bitTransition (p i) (z i) (y i) := by
    intro i
    have hpi : 0 < p i ∧ p i < 1 := ⟨(hp i).1, by linarith [(hp i).2]⟩
    exact mul_pos (bit_transition_positive _ hpi _ _) (bit_transition_positive _ hpi _ _)
  have hle := fun i => bit_interval_le (p i) (hp i) (x i) (z i) (y i)
  constructor
  · intro he
    by_contra hn
    unfold cubeBetween at hn
    push_neg at hn
    obtain ⟨i, hxy, hz⟩ := hn
    have hneq : bitTransition (p i) (x i) (z i) * bitTransition (p i) (z i) (y i) ≠
        bitTransition (p i) (x i) (x i) * bitTransition (p i) (x i) (y i) := by
      intro h
      exact hz ((bit_interval_eq_iff _ (hp i) _ _ _).mp h hxy)
    have hlt := Finset.prod_lt_prod₀ (fun j _ => hpos j) (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hneq⟩
    simp only [cubeTransition, ← Finset.prod_mul_distrib] at he
    exact (ne_of_lt hlt) he
  · intro hb
    unfold cubeTransition
    simp_rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (bit_interval_eq_iff _ (hp i) _ _ _).mpr (hb i)

theorem cube_flip_ne (x : I → Bool) (i : I) : cubeFlip x i ≠ x := by
  intro h
  have hi := congrFun h i
  cases hxi : x i <;> simp [cubeFlip, hxi] at hi

theorem cube_flip_injective (x : I → Bool) : Function.Injective (cubeFlip x) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  cases hxi : x i <;> simp [cubeFlip, hij, hxi] at he

theorem flip_between_iff (x y : I → Bool) (i : I) :
    cubeBetween x y (cubeFlip x i) ↔ x i ≠ y i := by
  constructor
  · intro hb he
    have h := hb i he
    cases hxi : x i <;> simp [cubeFlip, hxi] at h
  · intro hi j hj
    have hji : j ≠ i := by
      intro he
      subst j
      exact hi hj
    simp [cubeFlip, hji]

theorem between_one_flip (x z : I → Bool) (i : I)
    (hb : cubeBetween x (cubeFlip x i) z) :
    z = x ∨ z = cubeFlip x i := by
  by_cases hi : z i = x i
  · left
    funext j
    by_cases hji : j = i
    · subst j
      exact hi
    · exact hb j (by simp [cubeFlip, hji])
  · right
    funext j
    by_cases hji : j = i
    · subst j
      cases hz : z i <;> cases hx : x i <;> simp_all [cubeFlip]
    · simpa [cubeFlip, hji] using hb j (by simp [cubeFlip, hji])

theorem cube_edge_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1 / 2)
    (x y : I → Bool) :
    matrixEdge (cubeTransition p) x y ↔ ∃ i, y = cubeFlip x i := by
  constructor
  · rintro ⟨hne, hedge⟩
    have hex : ∃ i, x i ≠ y i := by
      by_contra hn
      push_neg at hn
      exact hne (funext hn)
    obtain ⟨i, hi⟩ := hex
    have hb : cubeBetween x y (cubeFlip x i) := (flip_between_iff x y i).mpr hi
    have he := hedge (cubeFlip x i) ((cube_interval_iff p hp x y _).mpr hb)
    rcases he with he | he
    · exact False.elim (cube_flip_ne x i he)
    · exact ⟨i, he.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Ne.symm (cube_flip_ne x i), ?_⟩
    intro z he
    exact between_one_flip x z i ((cube_interval_iff p hp x _ z).mp he)

theorem square_edge_iff (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) :
    matrixEdge (matrixSquare (cubeTransition p)) x y ↔ ∃ i, y = cubeFlip x i := by
  have hsq : matrixSquare (cubeTransition p) =
      cubeTransition (fun i => squaredRate (p i)) := by
    funext a b
    exact cube_transition_square p a b
  rw [hsq]
  exact cube_edge_iff _ (fun i => squared_rate_range _ (hp i) (hh i)) x y

theorem square_coordinate_test (p : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hh : ∀ i, p i ≠ 1 / 2)
    (x y : I → Bool) (i : I) :
    matrixSquare (cubeTransition p) x (cubeFlip x i) *
        matrixSquare (cubeTransition p) (cubeFlip x i) y =
      matrixSquare (cubeTransition p) x x * matrixSquare (cubeTransition p) x y ↔
      x i ≠ y i := by
  simp_rw [cube_transition_square]
  rw [cube_interval_iff _ (fun j => squared_rate_range _ (hp j) (hh j))]
  exact flip_between_iff x y i

theorem edge_rate_recovers (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (x : I → Bool) (i : I) : edgeRate (cubeTransition p) x (cubeFlip x i) = p i := by
  let c : ℝ := ∏ j ∈ Finset.univ.erase i, (1 - p j)
  have hc : 0 < c := Finset.prod_pos fun j _ => by linarith [(hp j).2]
  have hdiag : cubeTransition p x x = (1 - p i) * c := by
    simp only [cubeTransition, bitTransition, if_true]
    exact (Finset.mul_prod_erase Finset.univ (fun j => 1 - p j) (Finset.mem_univ i)).symm
  have hedge : cubeTransition p x (cubeFlip x i) = p i * c := by
    unfold cubeTransition
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => bitTransition (p j) (x j) (cubeFlip x i j)) (Finset.mem_univ i)]
    have hi : bitTransition (p i) (x i) (cubeFlip x i i) = p i := by
      cases hxi : x i <;> simp [bitTransition, cubeFlip, hxi]
    rw [hi]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [bitTransition, cubeFlip, hji]
  rw [edgeRate, hdiag, hedge]
  have hsum : (1 - p i) * c + p i * c = c := by ring
  rw [hsum]
  field_simp [ne_of_gt hc]

end CubeProducts

section Relabellings

variable {S : Type u} {T : Type v} [Fintype S] [Fintype T]

theorem square_relabels (P : S → S → ℝ) (Q : T → T → ℝ) (e : S ≃ T)
    (he : ∀ x y, P x y = Q (e x) (e y)) (x y : S) :
    matrixSquare P x y = matrixSquare Q (e x) (e y) := by
  unfold matrixSquare
  exact Fintype.sum_equiv e _ _ (fun z => by rw [he x z, he z y])

theorem matrix_edge_relabels (P : S → S → ℝ) (Q : T → T → ℝ) (e : S ≃ T)
    (he : ∀ x y, P x y = Q (e x) (e y)) (x y : S) :
    matrixEdge P x y ↔ matrixEdge Q (e x) (e y) := by
  constructor
  · rintro ⟨hne, hbetween⟩
    refine ⟨fun h => hne (e.injective h), ?_⟩
    intro z hz
    have h : P x (e.symm z) * P (e.symm z) y = P x x * P x y := by
      simpa only [he, Equiv.apply_symm_apply] using hz
    rcases hbetween (e.symm z) h with h | h
    · left
      simpa using congrArg e h
    · right
      simpa using congrArg e h
  · rintro ⟨hne, hbetween⟩
    refine ⟨fun h => hne (congrArg e h), ?_⟩
    intro z hz
    have h : Q (e x) (e z) * Q (e z) (e y) = Q (e x) (e x) * Q (e x) (e y) := by
      simpa only [he] using hz
    rcases hbetween (e z) h with h | h
    · exact Or.inl (e.injective h)
    · exact Or.inr (e.injective h)

end Relabellings

section CoordinateIdentification

variable {I : Type u} {J : Type v} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem switching_cube_identifiable (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool))
    (he : ∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) :
    ∃ sigma : I ≃ J, (∀ i, p i = q (sigma i)) ∧
      ∀ y i, e y (sigma i) = Bool.xor (e (fun _ => false) (sigma i)) (y i) := by
  classical
  let x : I → Bool := fun _ => false
  have hesq := square_relabels (cubeTransition p) (cubeTransition q) e he
  have hneighbors : ∀ i, ∃ j, e (cubeFlip x i) = cubeFlip (e x) j := by
    intro i
    apply (square_edge_iff q hq hqh (e x) (e (cubeFlip x i))).mp
    apply (matrix_edge_relabels _ _ e hesq x (cubeFlip x i)).mp
    exact (square_edge_iff p hp hph x _).mpr ⟨i, rfl⟩
  let sigma : I → J := fun i => Classical.choose (hneighbors i)
  have hsigma : ∀ i, e (cubeFlip x i) = cubeFlip (e x) (sigma i) :=
    fun i => Classical.choose_spec (hneighbors i)
  have hinj : Function.Injective sigma := by
    intro i j hij
    apply cube_flip_injective x
    apply e.injective
    rw [hsigma i, hsigma j, hij]
  have hsurj : Function.Surjective sigma := by
    intro j
    let y : I → Bool := e.symm (cubeFlip (e x) j)
    have hay : matrixEdge (matrixSquare (cubeTransition p)) x y := by
      apply (matrix_edge_relabels _ _ e hesq x y).mpr
      have hey : e y = cubeFlip (e x) j := e.apply_symm_apply _
      rw [hey]
      exact (square_edge_iff q hq hqh _ _).mpr ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (square_edge_iff p hp hph x y).mp hay
    refine ⟨i, cube_flip_injective (e x) ?_⟩
    calc
      cubeFlip (e x) (sigma i) = e (cubeFlip x i) := (hsigma i).symm
      _ = e y := congrArg e hi.symm
      _ = cubeFlip (e x) j := e.apply_symm_apply _
  refine ⟨Equiv.ofBijective sigma ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro i
    change p i = q (sigma i)
    calc
      p i = edgeRate (cubeTransition p) x (cubeFlip x i) := (edge_rate_recovers p hp x i).symm
      _ = edgeRate (cubeTransition q) (e x) (e (cubeFlip x i)) := by
        unfold edgeRate
        rw [he x (cubeFlip x i), he x x]
      _ = edgeRate (cubeTransition q) (e x) (cubeFlip (e x) (sigma i)) := by rw [hsigma i]
      _ = q (sigma i) := edge_rate_recovers q hq _ _
  · intro y i
    change e y (sigma i) = Bool.xor (e x (sigma i)) (y i)
    have htest : e x (sigma i) ≠ e y (sigma i) ↔ x i ≠ y i := by
      rw [← square_coordinate_test q hq hqh (e x) (e y) (sigma i), ← hsigma i]
      rw [← hesq x (cubeFlip x i), ← hesq (cubeFlip x i) y, ← hesq x x, ← hesq x y]
      exact square_coordinate_test p hp hph x y i
    cases hb : e x (sigma i) <;> cases hy : y i <;> cases hey : e y (sigma i) <;>
      simp_all [x]

theorem switching_rates_identifiable (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool))
    (he : ∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) :
    ∃ sigma : I ≃ J, ∀ i, p i = q (sigma i) := by
  obtain ⟨sigma, hrates, _⟩ := switching_cube_identifiable p q hp hq hph hqh e he
  exact ⟨sigma, hrates⟩

theorem affine_cube_preserves (p : I → ℝ) (q : J → ℝ) (sigma : I ≃ J)
    (offset : J → Bool) (e : (I → Bool) → (J → Bool))
    (hrates : ∀ i, p i = q (sigma i))
    (hcoords : ∀ y i, e y (sigma i) = Bool.xor (offset (sigma i)) (y i))
    (x y : I → Bool) :
    cubeTransition p x y = cubeTransition q (e x) (e y) := by
  unfold cubeTransition
  apply Fintype.prod_equiv sigma
  intro i
  rw [← hrates i, hcoords x i, hcoords y i]
  cases ho : offset (sigma i) <;> cases hx : x i <;> cases hy : y i <;>
    simp [bitTransition]

theorem switching_cube_iff (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ j, 0 < q j ∧ q j < 1)
    (hph : ∀ i, p i ≠ 1 / 2) (hqh : ∀ j, q j ≠ 1 / 2)
    (e : (I → Bool) ≃ (J → Bool)) :
    (∀ x y, cubeTransition p x y = cubeTransition q (e x) (e y)) ↔
      ∃ sigma : I ≃ J, (∀ i, p i = q (sigma i)) ∧
        ∀ y i, e y (sigma i) = Bool.xor (e (fun _ => false) (sigma i)) (y i) := by
  constructor
  · exact switching_cube_identifiable p q hp hq hph hqh e
  · rintro ⟨sigma, hrates, hcoords⟩ x y
    exact affine_cube_preserves p q sigma (e (fun _ => false)) e hrates hcoords x y

end CoordinateIdentification

section BoundaryObstruction

theorem shear_involutive : Function.Involutive shearBits := by
  intro x
  funext b
  cases b <;> cases hf : x false <;> cases ht : x true <;> simp [shearBits, hf, ht]

theorem boundary_kernels_conjugate (x y : Bool → Bool) :
    cubeTransition boundaryFrozenRates x y =
      cubeTransition boundaryFlippingRates (shearBits x) (shearBits y) := by
  cases hxf : x false <;> cases hxt : x true <;>
    cases hyf : y false <;> cases hyt : y true <;>
    norm_num [cubeTransition, Fintype.prod_bool, bitTransition,
      boundaryFrozenRates, boundaryFlippingRates, shearBits, hxf, hxt, hyf, hyt]

theorem boundary_rates_not_equivalent :
    ¬ ∃ sigma : Bool ≃ Bool, ∀ i, boundaryFrozenRates i = boundaryFlippingRates (sigma i) := by
  rintro ⟨sigma, h⟩
  have hh := h true
  norm_num [boundaryFrozenRates, boundaryFlippingRates] at hh

end BoundaryObstruction

end IndependentSwitching
