import DivergingKmers.Decoder

/-! Simultaneous guarantees under an explicit finite joint sampling law.

The model assumptions identify full-word marginals with the uniform single-word
law and the actual iid correlated-pair law. They do not assume a tail bound,
covariance conclusion, boundary-recovery conclusion or decoder property.
All dependence between different leaf pairs is allowed.

Source-reviewed draft, not compiled.
-/

noncomputable section
open scoped BigOperators
namespace DivergingKmers

/-- The actual finite pushforward law, defined by summing each fiber. -/
def pushLaw {Ω A : Type*} [Fintype Ω] [Fintype A]
    (Q : FiniteLaw Ω) (f : Ω → A) : FiniteLaw A := by
  classical
  refine {
    weight := fun a => ∑ ω, if f ω = a then Q.weight ω else 0
    nonnegative := ?_
    normalized := ?_
  }
  · intro a
    apply Finset.sum_nonneg
    intro ω _
    split_ifs <;> first | exact Q.nonnegative ω | rfl
  · rw [Finset.sum_comm]
    simp [Q.normalized]

theorem event_pushLaw {Ω A : Type*} [Fintype Ω] [Fintype A]
    (Q : FiniteLaw Ω) (f : Ω → A) (E : A → Prop) :
    eventMass (pushLaw Q f) E = eventMass Q (fun ω => E (f ω)) := by
  classical
  change (∑ a, if E a then (∑ ω, if f ω = a then Q.weight ω else 0) else 0) =
    ∑ ω, if E (f ω) then Q.weight ω else 0
  calc
    _ = ∑ a, ∑ ω, if f ω = a then (if E a then Q.weight ω else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : E a <;> simp [ha]
    _ = ∑ ω, ∑ a, if f ω = a then (if E a then Q.weight ω else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by simp

/-- Projection of one joint sample to the two words indexed by a pair. -/
def jointPair {Ω V P : Type*} {L R : ℕ}
    (sample : V → Ω → Fin (L + R) → Bool) (left right : P → V)
    (p : P) (ω : Ω) : Fin (L + R) → Bool × Bool :=
  fun i => (sample (left p) ω i, sample (right p) ω i)

/-- The procedure declares failure for an ambiguous suffix, or if any requested
clipped estimate errs by at least epsilon. Each estimate is computed from counts. -/
def familyFailure {Ω V P : Type*} {L R h : ℕ}
    (sample : V → Ω → Fin (L + R) → Bool) (left right : P → V)
    (ρ : P → ℝ) (hR : R ≤ h) (ε : ℝ) (ω : Ω) : Prop :=
  (∃ v, boundaryCollision (sample v ω) h) ∨
    ∃ p, ε ≤ |max 0 (min 1 (decodedPair hR (jointPair sample left right p ω))) - (ρ p)^2|

/-- The sharp simultaneous union bound counts each leaf's boundary event once.
No independence between pairs is needed. The marginal equalities are the finite
sampling-model specification, not statistical conclusions. -/
theorem simultaneous_decoded_risk {Ω V P : Type*}
    [Fintype Ω] [Fintype V] [Fintype P]
    (L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h) (hm : h < L + R)
    (Q : FiniteLaw Ω) (sample : V → Ω → Fin (L + R) → Bool)
    (left right : P → V) (ρ : P → ℝ)
    (hρ0 : ∀ p, 0 ≤ ρ p) (hρ1 : ∀ p, ρ p ≤ 1)
    (hleaf : ∀ v, pushLaw Q (sample v) = uniformWordLaw (L + R))
    (hpair : ∀ p, pushLaw Q (jointPair sample left right p) =
      pairIID (I := Fin (L + R)) (ρ p) (by linarith [hρ0 p]) (hρ1 p))
    (ε : ℝ) (hε : 0 < ε) :
    eventMass Q (familyFailure sample left right ρ hR ε) ≤
      (Fintype.card V : ℝ) / (2 : ℝ)^h +
        (Fintype.card P : ℝ) * (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  classical
  let bad : Ω → Prop := fun ω => ∃ v, boundaryCollision (sample v ω) h
  let tail : P → Ω → Prop := fun p ω =>
    ε ≤ |max 0 (min 1 (actualAverage (jointPair sample left right p ω))) - (ρ p)^2|
  have hb : eventMass Q bad ≤ (Fintype.card V : ℝ) / (2 : ℝ)^h := by
    calc
      _ ≤ ∑ v, eventMass Q (fun ω => boundaryCollision (sample v ω) h) :=
        event_family_union Q (fun v ω => boundaryCollision (sample v ω) h)
      _ = ∑ _v : V, (1 / (2 : ℝ)^h) := by
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = eventMass (pushLaw Q (sample v)) (fun x => boundaryCollision x h) :=
            (event_pushLaw Q (sample v) (fun x => boundaryCollision x h)).symm
          _ = _ := by rw [hleaf v, uniform_boundary_mass (L + R) h hm]
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have ht : eventMass Q (fun ω => ∃ p, tail p ω) ≤
      (Fintype.card P : ℝ) * ((3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := by
    calc
      _ ≤ ∑ p, eventMass Q (tail p) := event_family_union Q tail
      _ ≤ ∑ _p : P, ((3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := by
        apply Finset.sum_le_sum
        intro p _
        calc
          _ = eventMass (pushLaw Q (jointPair sample left right p))
              (fun z => ε ≤ |max 0 (min 1 (actualAverage z)) - (ρ p)^2|) :=
            (event_pushLaw Q (jointPair sample left right p) _).symm
          _ ≤ _ := by
            rw [hpair p]
            exact actual_clipped_tail_bound (ρ p) (hρ0 p) (hρ1 p)
              L R hL hRpos ε hε
      _ = _ := by simp [nsmul_eq_mul]
  have hsub : ∀ ω, familyFailure sample left right ρ hR ε ω →
      (bad ω ∨ ∃ p, tail p ω) := by
    intro ω hw
    by_cases hbad : bad ω
    · exact Or.inl hbad
    · rcases hw with hw | ⟨p, hp⟩
      · exact False.elim (hbad hw)
      · have hx : ¬boundaryCollision (fun i => (jointPair sample left right p ω i).1) h := by
          intro hx
          exact hbad ⟨left p, hx⟩
        have hy : ¬boundaryCollision (fun i => (jointPair sample left right p ω i).2) h := by
          intro hy
          exact hbad ⟨right p, hy⟩
        have he := decodedPair_eq_actual hR hm (jointPair sample left right p ω) hx hy
        refine Or.inr ⟨p, ?_⟩
        change ε ≤ |max 0 (min 1 (actualAverage (jointPair sample left right p ω))) - (ρ p)^2|
        simpa only [he] using hp
  calc
    _ ≤ eventMass Q (fun ω => bad ω ∨ ∃ p, tail p ω) := event_mono Q _ _ hsub
    _ ≤ eventMass Q bad + eventMass Q (fun ω => ∃ p, tail p ω) :=
      event_union Q bad (fun ω => ∃ p, tail p ω)
    _ ≤ (Fintype.card V : ℝ) / (2 : ℝ)^h +
        (Fintype.card P : ℝ) * ((3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := add_le_add hb ht
    _ = _ := by ring

/-- Each unordered pair is listed once: choose its larger endpoint, then a
strictly smaller endpoint. -/
def PairIndex (n : ℕ) := Σ j : Fin n, Fin j.val

def lowerEndpoint {n : ℕ} (p : PairIndex n) : Fin n :=
  ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩

def upperEndpoint {n : ℕ} (p : PairIndex n) : Fin n := p.1

theorem endpoints_ordered {n : ℕ} (p : PairIndex n) :
    (lowerEndpoint p).val < (upperEndpoint p).val := p.2.isLt

theorem endpoints_complete {n : ℕ} (i j : Fin n) (hij : i.val < j.val) :
    ∃ p : PairIndex n, lowerEndpoint p = i ∧ upperEndpoint p = j := by
  exact ⟨⟨j, ⟨i.val, hij⟩⟩, rfl, rfl⟩

private theorem sum_indices_eq_choose_two (n : ℕ) :
    (∑ j ∈ Finset.range n, j) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    omega

theorem pairIndex_card (n : ℕ) : Fintype.card (PairIndex n) = n.choose 2 := by
  calc
    _ = ∑ j : Fin n, j.val := by simp [PairIndex, Fintype.card_sigma]
    _ = ∑ j ∈ Finset.range n, j := Fin.sum_univ_eq_sum_range (fun j => j) n
    _ = _ := sum_indices_eq_choose_two n

/-- Simultaneous count-only correlation recovery for all unordered pairs of n
leaves under the actual uniform/paired iid word marginals of the CFN model. -/
theorem simultaneous_nleaf_risk {Ω : Type*} [Fintype Ω]
    (n L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h) (hm : h < L + R)
    (Q : FiniteLaw Ω) (sample : Fin n → Ω → Fin (L + R) → Bool)
    (ρ : PairIndex n → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hρ1 : ∀ p, ρ p ≤ 1)
    (hleaf : ∀ v, pushLaw Q (sample v) = uniformWordLaw (L + R))
    (hpair : ∀ p, pushLaw Q (jointPair sample lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L + R)) (ρ p) (by linarith [hρ0 p]) (hρ1 p))
    (ε : ℝ) (hε : 0 < ε) :
    eventMass Q (familyFailure sample lowerEndpoint upperEndpoint ρ hR ε) ≤
      (n : ℝ) / (2 : ℝ)^h +
        (n.choose 2 : ℝ) * (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  simpa only [Fintype.card_fin, pairIndex_card] using
    simultaneous_decoded_risk L R h hL hRpos hR hm Q sample lowerEndpoint upperEndpoint
      ρ hρ0 hρ1 hleaf hpair ε hε

theorem event_le_one {Ω : Type*} [Fintype Ω] (Q : FiniteLaw Ω) (E : Ω → Prop) :
    eventMass Q E ≤ 1 := by
  classical
  change (∑ ω, if E ω then Q.weight ω else 0) ≤ 1
  calc
    _ ≤ ∑ ω, Q.weight ω := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : E ω
      · simp only [if_pos h, le_refl]
      · simpa only [if_neg h] using Q.nonnegative ω
    _ = 1 := Q.normalized

/-- The probability bound includes the universal cap at one. -/
theorem simultaneous_nleaf_risk_clipped {Ω : Type*} [Fintype Ω]
    (n L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h) (hm : h < L + R)
    (Q : FiniteLaw Ω) (sample : Fin n → Ω → Fin (L + R) → Bool)
    (ρ : PairIndex n → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hρ1 : ∀ p, ρ p ≤ 1)
    (hleaf : ∀ v, pushLaw Q (sample v) = uniformWordLaw (L + R))
    (hpair : ∀ p, pushLaw Q (jointPair sample lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L + R)) (ρ p) (by linarith [hρ0 p]) (hρ1 p))
    (ε : ℝ) (hε : 0 < ε) :
    eventMass Q (familyFailure sample lowerEndpoint upperEndpoint ρ hR ε) ≤
      min 1 ((n : ℝ) / (2 : ℝ)^h +
        (n.choose 2 : ℝ) * (3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := by
  exact le_min (event_le_one Q _)
    (simultaneous_nleaf_risk n L R h hL hRpos hR hm Q sample ρ hρ0 hρ1
      hleaf hpair ε hε)

/-- Lag choice for length-m data and words of length h+1. -/
def selectedR (m h : ℕ) : ℕ := min h (m / 2)

def selectedL (m h : ℕ) : ℕ := m - selectedR m h

/-- The deterministic choice in the paper meets every finite-risk hypothesis. -/
theorem selected_parameters (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (hsmall : h < m) :
    0 < selectedL m h ∧ 0 < selectedR m h ∧ selectedR m h ≤ h ∧
      selectedL m h + selectedR m h = m ∧ h < selectedL m h + selectedR m h := by
  have hrh : min h (m / 2) ≤ h := min_le_left _ _
  have hrm : min h (m / 2) ≤ m / 2 := min_le_right _ _
  have hrpos : 0 < min h (m / 2) := lt_min (by omega) (by omega)
  dsimp [selectedL, selectedR]
  omega

/-- The displayed catalogue-level risk budget is exactly the substituted bound. -/
theorem riskBudget_selected (n m h : ℕ) (ε : ℝ) :
    riskBudget n m (h + 1) ε = (n : ℝ) / (2 : ℝ)^h +
      (n.choose 2 : ℝ) *
        (3/(selectedR m h : ℝ) + 4/(selectedL m h : ℝ)) / ε^2 := by
  simp [riskBudget, selectedR, selectedL]

end DivergingKmers
