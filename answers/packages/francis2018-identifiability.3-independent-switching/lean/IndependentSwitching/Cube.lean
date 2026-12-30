module

public import IndependentSwitching.Fibre
public import IndependentSwitching.Minimal

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Matrix

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

theorem indexed_inverse {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (hp : ∀ i, p i ≠ 1/2) :
    Matrix.of (fun x y : I → Bool => ∏ i, inverseBitKernel (p i) (x i) (y i)) *
      Matrix.of (fun x y => cubeTransition p x y) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, cubeTransition, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b =>
    inverseBitKernel (p i) (x i) b * bitTransition (p i) b (y i))]
  have h (i : I) : (∑ b, inverseBitKernel (p i) (x i) b * bitTransition (p i) b (y i)) =
      if x i = y i then 1 else 0 := by
    rw [← Matrix.one_apply]
    exact congrFun (congrFun (inverseBitKernel_mul _ (hp i)) (x i)) (y i)
  simp only [h]
  by_cases he : x = y
  · simp [he]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem cube_inverse (r : ℕ) (p : Fin r → ℝ) (hp : ∀ i, p i ≠ 1/2) :
    Matrix.of (fun x y : Fin r → Bool => ∏ i, inverseBitKernel (p i) (x i) (y i)) *
      Matrix.of (fun x y => cubeTransition p x y) = 1 := by
  exact indexed_inverse p hp

theorem channel_nonsingular (D : K → Channel S a) (θ : Parameters D)
    (hp : ∀ i, θ.2.2.val i ≠ 1/2) : Nonsingular (familyModel D θ) := by
  intro v w h
  let Q : Matrix (Fin (D θ.1).r → Bool) (Fin (D θ.1).r → Bool) ℝ :=
    fun x y => ∏ i, inverseBitKernel (θ.2.2.val i) (x i) (y i)
  have hQ : Q * (familyModel D θ).transition = 1 := cube_inverse _ _ hp
  have he := congrArg (fun u => Q *ᵥ u) h
  simpa only [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec] using he

theorem channel_separation (C : Channel S a) : pairSeparated S C.history := by
  intro s t h
  obtain ⟨x,rfl⟩ := C.labels.surjective s
  obtain ⟨y,rfl⟩ := C.labels.surjective t
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x ≠ y from fun e => h (congrArg _ e))
  refine ⟨C.landmark i, ?_⟩
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · exact ((C.short i x hx).trans_lt (C.long i y hy)).ne
  · exact ((C.short i y hy).trans_lt (C.long i x hx)).ne'
  · exact (hi (hx.trans hy.symm)).elim

/-- `thm:family` The stated finite block decides equality of the full laws for arbitrary rates. -/
theorem family_block_law (D : K → Channel S a) (θ φ : Parameters D) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ (D φ.1).r ≤ n + 1) :
    SameWordLaw (familyModel D θ) (familyModel D φ) ↔
    ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w := by
  apply block_law
  simpa [Fintype.card_fun] using hb

/-- `thm:family` A nonhalf model is identified against every nonhalf competitor and every competitor of at most its order. -/
theorem family_identification (hk : 1 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (hq : (D φ.1).r ≤ (D θ.1).r ∨ ∀ i, φ.2.2.val i ≠ 1/2)
    (n : ℕ) (hb : 2 ^ (D θ.1).r + 2 ^ (D φ.1).r ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  have hl := (family_block_law D θ φ n hb).mpr h
  have hM := channel_nonsingular D θ hp
  have he (ψ : Parameters D) : Separated (familyModel D ψ) :=
    emission_separation hk ψ.2.1.property.1 ψ.2.1.property.2 (channel_separation _) (channel_path _ _)
  have hN : Nonsingular (familyModel D φ) := by
    rcases hq with hs|hq
    · apply (equal_order _ _ hM (he θ) hl ?_).1
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hs
    · exact channel_nonsingular _ _ hq
  obtain ⟨g,hg,_⟩ := hmm_identifiable _ _ hM hN (he θ) (he φ) hl
  obtain ⟨_,hw,ow⟩ := hd.2 θ.1
  obtain ⟨_,hv,ov⟩ := hd.2 φ.1
  have hhist := history_transport pick S _ _ a hk _ _ θ.2.1.property.1 θ.2.1.property.2
    φ.2.1.property.1 φ.2.1.property.2 ow ov hw hv _ _ _ _
    (channel_path D θ) (channel_path D φ) g hg
  apply fixed_fibre hk D θ φ _ (hd.1 hhist.2)
  funext s t
  rw [← channel_adjacent, ← channel_adjacent, hl]

end IndependentSwitching
