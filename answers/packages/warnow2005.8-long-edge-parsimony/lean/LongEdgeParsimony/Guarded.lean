module

public import LongEdgeParsimony.Minimum

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}

theorem guarded_fit (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (L : Layout M b) (hValid : ∀ x, WordOK (CoreWord L x)) (A : V → Genome M)
    (hFit : Fits T (fun v => ⟨CoreWord L (D v), hValid (D v)⟩) A) :
    coreFit T D L A := by
  intro v hv
  exact ⟨[], by rw [hFit v hv, List.append_nil]⟩

/-- Lemma 1. Guarded orientations transfer the exact optimum and all feature minima. -/
theorem guarded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v), hValid (D v)⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D ∧
    Minimum (ICost T) T G = BinaryMinimum T D ∧
    ∀ A : V → Genome M, Fits T G A →
      (ICost T A = BinaryMinimum T D ∨ BCost T A = 2 * BinaryMinimum T D) →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) := by
  let gen := fun x => (⟨CoreWord L x, hValid x⟩ : Genome M)
  let G := fun v => gen (D v)
  have hgen (x) : (gen x).val = CoreWord L x ++ [] := by simp [gen]
  obtain ⟨X, hX, hx⟩ := best_bits T D
  let B := fun v => gen (X v)
  have hb : Fits T G B := fun v hv => congrArg gen (hX v hv)
  have hi : ICost T B ≤ BinaryMinimum T D := by
    rw [← hx, ICost, EdgeSum]
    exact sum_le_sum fun _ _ => (guarded_upper L [] gen hgen _ _).1
  have floor (A : V → Genome M) (ha : Fits T G A) :=
    feature_floor T D L A (guarded_fit T D L hValid A ha)
  have hmin (A : V → Genome M) (ha : Fits T G A) :
      2 * BinaryMinimum T D ≤ BCost T A := by
    have ha' := (floor A ha).1.trans (feature_bound T L A)
    omega
  obtain ⟨u, hu, heu⟩ := minimum_attained T (BCost T) G
  obtain ⟨v, hv, hev⟩ := minimum_attained T (ICost T) G
  have hlu := hmin u hu
  have hlv := (hmin v hv).trans (inversion_sum T v)
  have hbu := (minimum_le T (BCost T) G B hb).trans (inversion_sum T B)
  have hbv := (minimum_le T (ICost T) G B hb).trans hi
  change Minimum (BCost T) T G = _ ∧ Minimum (ICost T) T G = _ ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro A hFit ho
  apply (floor A hFit).2
  have hu' := feature_bound T L A
  have hv' := inversion_sum T A
  omega

omit [DecidableEq V] [Fintype V] in
theorem changed_features (L : Layout M b) (J : Finset (Fin b)) (g h : Genome M)
    (hc : ∀ i ∈ J, ∀ a c, Feature L i a c ∈
      ((Adj g \ Adj h) ∪ (Adj h \ Adj g))) : 2 * J.card ≤ BDistance g h := by
  have he := card_le_card_of_injOn
    (s := J ×ˢ (univ : Finset (Bool × Bool))) (t := ((Adj g \ Adj h) ∪ (Adj h \ Adj g)))
    (fun p => Feature L p.1 p.2.1 p.2.2)
    (fun p hp => hc p.1 (mem_product.mp hp).1 _ _) (feature_injective L).injOn
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool, changes_bound] at he
  omega

omit [DecidableEq V] [Fintype V] in
/-- The guarded representation realizes a Hamming cube isometrically for inversions
and with scale two for breakpoints. A fixed suffix is allowed. -/
theorem guarded_distances {M b : ℕ} (L : Layout M b) (t : List (Signed M))
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ t) (x y : Bits b) :
    IDistance (G x) (G y) = (changes x y).card ∧
    BDistance (G x) (G y) = 2 * (changes x y).card := by
  have hl : 2 * (changes x y).card ≤ BDistance (G x) (G y) := by
    apply changed_features L
    intro i hi a c
    have hne := (mem_filter.mp hi).2
    simp only [mem_union, mem_sdiff, feature_at L x (G x) ⟨_, hG x⟩,
      feature_at L y (G y) ⟨_, hG y⟩]
    cases hx : x i <;> cases hy : y i <;> cases c <;> simp [hx,hy] at hne ⊢
  have hu := guarded_upper L t G hG x y
  have hi := breakpoint_le_inversion (G x) (G y)
  omega

end LongEdgeParsimonyProof
