module

public import LongEdgeParsimony.Color

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset


theorem padded_floor {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (A : V → Genome M)
    (hfit : ∀ v ∈ Leaves T, (A v).val = CoreWord L (D v) ++ PadWord P (step v)) :
    featureCost T L A + 2 * (((Leaves T).card-1)*(q+1)) ≤ 2 * BCost T A := by
  have hv := vertex_count T
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (Leaves T).card by omega)
  have h : WordOK (CoreWord L (D r) ++ PadWord P (step r)) := by
    rw [← hfit r hr]
    exact (A r).property
  have hg := (pad_ok L (D r) P (step r) h).1
  have hp : ∀ f : Adjacency M, (PadEnds P ∩ f).Nonempty →
      (Support A f ∩ Leaves T).card ≤ 1 := by
    intro f hf
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu',hu⟩ := mem_inter.mp hu
    obtain ⟨hv',hv⟩ := mem_inter.mp hv
    exact hInject hu hv (pad_private P hg hOdd _ _ (hStep u hu) (hStep v hv) _ _ _ _
      (hfit u hu) (hfit v hv) f hf (mem_filter.mp hu').2 (mem_filter.mp hv').2)
  have he := private_endpoint_bound T (PadEnds P) A hp
  rw [pad_card P hg, show Fintype.card V = 2 * ((Leaves T).card - 1) by omega,
    show 2 * ((Leaves T).card - 1) * (2 * (q+1)) =
      2 * (2 * (((Leaves T).card - 1) * (q+1))) by ring] at he
  apply le_trans (Nat.add_le_add_left (Nat.le_of_mul_le_mul_left he (by decide)) _)
  change featureCost T L A + (∑ f ∈ touches (PadEnds P), (Boundary T (Support A f)).card) ≤ _
  rw [featureCost,← sum_union (pad_disjoint L (D r) P (step r) h),← breakpoint_sum]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Theorem 3. Every odd modulus with valid words gives the same cost formula. -/
theorem odd_padded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) ∧
    (∀ u ∈ Leaves T, ∀ v ∈ Leaves T, u ≠ v → BDistance (G u) (G v) =
      2 * (changes (D u) (D v)).card + (q+1)) ∧
    ∀ A : V → Genome M, Fits T G A →
      BCost T A = Minimum (BCost T) T G →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) := by
  let gen := fun v x => (⟨CoreWord L x ++ PadWord P (step v),hValid x v⟩ : Genome M)
  let G := fun v => gen v (D v)
  have fit (A : V → Genome M) (ha : Fits T G A) (v) (hv : v ∈ Leaves T) :
      (A v).val = CoreWord L (D v) ++ PadWord P (step v) := by rw [ha v hv]
  have hc (A : V → Genome M) (ha : Fits T G A) :=
    feature_floor T D L A (fun v hv => ⟨_, fit A ha v hv⟩)
  have hp (A : V → Genome M) (ha : Fits T G A) :=
    padded_floor T D L P step hOdd hStep hInject A (fit A ha)
  have hu : Minimum (BCost T) T G ≤ 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) :=
    padded_upper T D L P step hValid
  refine ⟨le_antisymm hu ?_, ?_, ?_⟩
  · obtain ⟨A,ha,he⟩ := minimum_attained T (BCost T) G
    have hf := (hc A ha).1
    have hb := hp A ha
    rw [he]
    omega
  · intro u hu v hv hn
    have hne : step u ≠ step v := fun he => hn (hInject hu hv he)
    have h := pad_distances L P hOdd _ _ (hStep u hu) (hStep v hv) (gen u) (fun _ => rfl)
      (D u) (D v) (G v) rfl
    rw [ite_eq_right hne] at h
    exact h
  · intro A ha he
    apply (hc A ha).2
    have hb := hp A ha
    have := he.le.trans hu
    omega

/-- Theorem 3. A prime modular pad adds the same cost to every topology. -/
theorem padded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (_hPrime : q.Prime) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, 1 ≤ step v ∧ step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) ∧
    (∀ u ∈ Leaves T, ∀ v ∈ Leaves T, u ≠ v → q+1 ≤ BDistance (G u) (G v)) ∧
    ∀ A : V → Genome M, Fits T G A →
      BCost T A = Minimum (BCost T) T G →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) := by
  obtain ⟨he,hd,hc⟩ := odd_padded_scores T D L P step hOdd (fun v hv => (hStep v hv).2)
    hInject hValid
  refine ⟨he,?_,hc⟩
  intro u hu v hv hn
  rw [hd u hu v hv hn]
  omega

end LongEdgeParsimonyProof
