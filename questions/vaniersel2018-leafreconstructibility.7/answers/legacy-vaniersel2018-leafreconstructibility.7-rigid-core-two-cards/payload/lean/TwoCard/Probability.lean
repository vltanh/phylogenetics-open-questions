import TwoCard.ConfigurationCount

/-! Finite probability of hitting a prescribed defect set by actual
oriented, distinct marked edges.  The uniformity is proved by explicit
codomain permutations and the already proved marking equivalence.
Source-reviewed draft; no compilation or kernel checking is claimed. -/

namespace TwoCard
open scoped BigOperators

-- BEGIN PROBABILITY SHARED DEFINITIONS
noncomputable def finiteProbability {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {ω : Ω // P ω} : ℝ) / (Nat.card Ω : ℝ)

def MarkHit {Core Label : Type*} [LinearOrder Core]
    (Q : Pairing Core) (D : Finset (EdgeRepresentative Q))
    (M : FixedMarks Q Label) : Prop :=
  ∃ i, markedRepresentatives Q M i ∈ D

def JointMarkHit {Core Label : Type*} [LinearOrder Core]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q))
    (M : MarkedPairing Core Label) : Prop :=
  MarkHit M.pairing (D M.pairing) ⟨M.ends, M.paired⟩
-- END PROBABILITY SHARED DEFINITIONS

theorem finiteProbability_nonneg {Ω : Type*} (P : Ω → Prop) :
    0 ≤ finiteProbability P := by
  unfold finiteProbability
  positivity

theorem finiteProbability_equiv {Ω Ξ : Type*} (e : Ω ≃ Ξ) (P : Ξ → Prop) :
    finiteProbability (fun ω => P (e ω)) = finiteProbability P := by
  unfold finiteProbability
  rw [Nat.card_congr e,
    Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))]

theorem finiteProbability_sum {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    finiteProbability P =
      (∑ ω : Ω, if P ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  classical
  unfold finiteProbability
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_boole]

private def embeddingPerm {L E : Type*} (σ : Equiv.Perm E) :
    (L ↪ E) ≃ (L ↪ E) where
  toFun f := f.trans σ.toEmbedding
  invFun f := f.trans σ.symm.toEmbedding
  left_inv f := by ext i; exact σ.symm_apply_apply (f i)
  right_inv f := by ext i; exact σ.apply_symm_apply (f i)

section EmbeddingProbability

variable {L E O : Type*} [Fintype L] [Fintype E] [Fintype O]

private noncomputable def coordinateCount (i : L) (e : E) : ℝ := by
  classical
  exact ∑ m : (L ↪ E) × O, if m.1 i = e then 1 else 0

/-- A literal permutation of the edge set gives equal coordinate fibres. -/
private theorem coordinateCount_equal (i : L) (e f : E) :
    coordinateCount (O := O) i e = coordinateCount (O := O) i f := by
  classical
  let σ := Equiv.swap e f
  let T := Equiv.prodCongr (embeddingPerm (L := L) σ) (Equiv.refl O)
  apply Fintype.sum_equiv T
    (fun m : (L ↪ E) × O => if m.1 i = e then (1 : ℝ) else 0)
    (fun m : (L ↪ E) × O => if m.1 i = f then (1 : ℝ) else 0)
  intro m
  have hs : σ e = f := Equiv.swap_apply_left e f
  have hi : σ (m.1 i) = f ↔ m.1 i = e := by
    rw [← hs]
    exact σ.injective.eq_iff
  change (if m.1 i = e then (1 : ℝ) else 0) =
    (if σ (m.1 i) = f then 1 else 0)
  rw [hi]

private theorem coordinateCount_formula (i : L) (e : E) :
    coordinateCount (O := O) i e =
      (Fintype.card ((L ↪ E) × O) : ℝ) / (Fintype.card E : ℝ) := by
  classical
  have hE : (0 : ℝ) < Fintype.card E := by
    letI : Nonempty E := ⟨e⟩
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ f : E, coordinateCount (O := O) i f) =
      (Fintype.card ((L ↪ E) × O) : ℝ) := by
    unfold coordinateCount
    rw [Finset.sum_comm]
    simp
  have hconstant : (∑ f : E, coordinateCount (O := O) i f) =
      (Fintype.card E : ℝ) * coordinateCount (O := O) i e := by
    calc
      _ = ∑ _f : E, coordinateCount (O := O) i e := by
        apply Finset.sum_congr rfl
        intro f _
        exact coordinateCount_equal i f e
      _ = _ := by simp
  apply (eq_div_iff (ne_of_gt hE)).2
  nlinarith [hsum, hconstant]

private theorem coordinate_mem_count (i : L) (D : Finset E) :
    (∑ m : (L ↪ E) × O, if m.1 i ∈ D then (1 : ℝ) else 0) =
      (D.card : ℝ) *
        ((Fintype.card ((L ↪ E) × O) : ℝ) / (Fintype.card E : ℝ)) := by
  classical
  calc
    _ = ∑ m : (L ↪ E) × O, ∑ e ∈ D,
        if m.1 i = e then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      simp
    _ = ∑ e ∈ D, coordinateCount (O := O) i e := by
      rw [Finset.sum_comm]
      rfl
    _ = _ := by
      simp_rw [coordinateCount_formula]
      simp

/-- Union bound for a genuinely uniform injective marking, with arbitrary
independent finite tags such as orientation bits. Empty marking spaces are
allowed, with the explicit zero-over-zero convention in finiteProbability. -/
theorem uniform_embedding_hit_le (D : Finset E) :
    finiteProbability (fun m : (L ↪ E) × O => ∃ i, m.1 i ∈ D) ≤
      (Fintype.card L : ℝ) * (D.card : ℝ) / (Fintype.card E : ℝ) := by
  classical
  by_cases hM : Fintype.card ((L ↪ E) × O) = 0
  · rw [finiteProbability_sum, hM]
    simp only [Nat.cast_zero, div_zero]
    positivity
  have hMpos : (0 : ℝ) < Fintype.card ((L ↪ E) × O) := by
    exact_mod_cast Nat.pos_of_ne_zero hM
  have hunion :
      (∑ m : (L ↪ E) × O, if (∃ i, m.1 i ∈ D) then (1 : ℝ) else 0) ≤
      ∑ m : (L ↪ E) × O, ∑ i : L,
        if m.1 i ∈ D then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro m _
    by_cases h : ∃ i, m.1 i ∈ D
    · obtain ⟨i, hi⟩ := h
      rw [if_pos ⟨i, hi⟩]
      have hs := Finset.single_le_sum
        (s := (Finset.univ : Finset L))
        (f := fun j => if m.1 j ∈ D then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_univ i)
      simpa only [if_pos hi] using hs
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
  have htotal :
      (∑ m : (L ↪ E) × O, ∑ i : L,
        if m.1 i ∈ D then (1 : ℝ) else 0) =
      (Fintype.card L : ℝ) * (D.card : ℝ) *
        ((Fintype.card ((L ↪ E) × O) : ℝ) / (Fintype.card E : ℝ)) := by
    rw [Finset.sum_comm]
    simp_rw [coordinate_mem_count]
    simp [mul_assoc]
  rw [finiteProbability_sum]
  apply (div_le_iff₀ hMpos).2
  rw [htotal] at hunion
  calc
    _ ≤ (Fintype.card L : ℝ) * (D.card : ℝ) *
        ((Fintype.card ((L ↪ E) × O) : ℝ) / (Fintype.card E : ℝ)) := hunion
    _ = _ := by ring

end EmbeddingProbability

/-- The defect-hit bound for the actual endpoints of a fixed pairing.
Orientations and the injectivity constraint are both included. -/
theorem fixed_mark_hit_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label]
    (Q : Pairing Core) (D : Finset (EdgeRepresentative Q)) :
    finiteProbability (MarkHit (Label := Label) Q D) ≤
      (Nat.card Label : ℝ) * (D.card : ℝ) / (Nat.card Core / 2 : ℕ) := by
  classical
  let e := markedEdgeEquiv (Label := Label) Q
  have he : finiteProbability (MarkHit (Label := Label) Q D) =
      finiteProbability (fun m : (Label ↪ EdgeRepresentative Q) × (Label → Bool) =>
        ∃ i, m.1 i ∈ D) :=
    finiteProbability_equiv e (fun m => ∃ i, m.1 i ∈ D)
  rw [he]
  have h := uniform_embedding_hit_le (L := Label) (O := Label → Bool) D
  simpa only [← Nat.card_eq_fintype_card, edge_representative_card Q] using h

private def sigmaEventEquiv {A : Type*} {B : A → Type*}
    (P : (Σ a, B a) → Prop) :
    {z : Σ a, B a // P z} ≃ Σ a, {b : B a // P ⟨a, b⟩} where
  toFun z := ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

/-- A derived finite conditional-uniformity law. Constant fibre size is an
explicit hypothesis here and is proved for actual markings above. -/
theorem finiteProbability_sigma_of_constant {A : Type*} {B : A → Type*}
    [Fintype A] [∀ a, Fintype (B a)] (K : ℕ)
    (hK : ∀ a, Nat.card (B a) = K) (P : (Σ a, B a) → Prop) :
    finiteProbability P =
      (∑ a : A, finiteProbability (fun b : B a => P ⟨a, b⟩)) /
        (Nat.card A : ℝ) := by
  classical
  have hden : Nat.card (Σ a, B a) = Nat.card A * K := by
    rw [Nat.card_sigma]
    simp_rw [hK]
    simp [Nat.card_eq_fintype_card]
  have hnum : Nat.card {z : Σ a, B a // P z} =
      ∑ a : A, Nat.card {b : B a // P ⟨a, b⟩} :=
    (Nat.card_congr (sigmaEventEquiv P)).trans Nat.card_sigma
  unfold finiteProbability
  rw [hden, hnum]
  simp_rw [hK]
  push_cast
  rw [← Finset.sum_div, div_div]
  congr 1
  ring

/-- The actual joint marked-pairing distribution is the uniform average of
the fixed-pairing distributions. The equal fibres are supplied by their
proved exact cardinalities, not by an assumption of independence. -/
theorem joint_mark_probability_eq {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) =
      (∑ Q : Pairing Core, finiteProbability (MarkHit (Label := Label) Q (D Q))) /
        (Nat.card (Pairing Core) : ℝ) := by
  classical
  letI : ∀ Q : Pairing Core, Fintype (FixedMarks Q Label) :=
    fun _ => Fintype.ofFinite _
  let P : (Σ Q : Pairing Core, FixedMarks Q Label) → Prop :=
    fun z => MarkHit z.1 (D z.1) z.2
  have ht : finiteProbability (JointMarkHit (Label := Label) D) =
      finiteProbability P :=
    finiteProbability_equiv (markedPairingSigmaEquiv Core Label) P
  rw [ht]
  exact finiteProbability_sigma_of_constant
    ((Nat.card Core / 2).descFactorial (Nat.card Label) * 2 ^ Nat.card Label)
    (fun Q => marked_edge_count Q) P

/-- Averaging the finite hitting bound over actual core pairings. This
reduces a marked-defect error to the mean number of defective core edges. -/
theorem joint_mark_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) ≤
      (Nat.card Label : ℝ) / (Nat.card Core / 2 : ℕ) *
        ((∑ Q : Pairing Core, ((D Q).card : ℝ)) / (Nat.card (Pairing Core) : ℝ)) := by
  classical
  rw [joint_mark_probability_eq]
  have hs :
      (∑ Q : Pairing Core, finiteProbability (MarkHit (Label := Label) Q (D Q))) ≤
      ∑ Q : Pairing Core,
        (Nat.card Label : ℝ) * ((D Q).card : ℝ) / (Nat.card Core / 2 : ℕ) := by
    apply Finset.sum_le_sum
    intro Q _
    exact fixed_mark_hit_probability_le Q (D Q)
  have hdiv := div_le_div_of_nonneg_right hs
    (show (0 : ℝ) ≤ Nat.card (Pairing Core) by positivity)
  calc
    _ ≤ (∑ Q : Pairing Core,
        (Nat.card Label : ℝ) * ((D Q).card : ℝ) / (Nat.card Core / 2 : ℕ)) /
        (Nat.card (Pairing Core) : ℝ) := hdiv
    _ = _ := by
      simp only [div_eq_mul_inv]
      have hf :
          (∑ Q : Pairing Core, (Nat.card Label : ℝ) * ((D Q).card : ℝ) *
            ((Nat.card Core / 2 : ℕ) : ℝ)⁻¹) =
          ((Nat.card Label : ℝ) * ((Nat.card Core / 2 : ℕ) : ℝ)⁻¹) *
            ∑ Q : Pairing Core, ((D Q).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Q _
        ring
      rw [hf]
      ring

end TwoCard
