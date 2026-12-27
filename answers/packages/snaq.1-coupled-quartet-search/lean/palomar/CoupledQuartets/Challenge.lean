module

public import CoupledQuartets.Statements

@[expose] public section

open CoupledQuartets Filter Topology

namespace CoupledQuartetsChallenge

theorem advance_decreases {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (h : (latest s).val ≠ 0) :
    (∑ i : Label, (advance N s a i).val) < ∑ i : Label, (s i).val := by
  sorry

theorem cf_distribution {v : ℕ} (N : Network v) (h : valid N)
    (common : Bool) (s : QuartetState v) :
    (∀ i, 0 ≤ cf N common s i) ∧ (∑ i, cf N common s i) = 1 := by
  sorry

theorem shared_state_count (v : ℕ) : Fintype.card (QuartetState v) = v^4 := by
  sorry

theorem cf_polynomial {v : ℕ} (shape : Network v) (common : Bool)
    (s : QuartetState v) (i : Resolution) :
    ∃ P : MvPolynomial (Parameter v) ℚ,
      ∀ N : Network v, N.parent = shape.parent →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (parameters N) P = cf N common s i := by
  sorry

theorem zero_survival_displayed_law {v : ℕ} (N : Network v)
    (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2)
    (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) (i : Resolution) :
    cf N true s i = switchLaw N s i := by
  sorry

theorem profile_attained {q : ℕ} (I : Set (CFTable q)) (h : IsCompact I)
    (hne : I.Nonempty) (c : Counts q) :
    ∃ p ∈ I, score c p = profile I c ∧ ∀ b ∈ I, score c b ≤ score c p := by
  sorry

theorem profile_equivalence {q : ℕ} (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, isCF p) (hcj : ∀ p ∈ J, isCF p) :
    I = J ↔ ∀ c : Counts q, equalTotal c → profile I c = profile J c := by
  sorry

theorem fuel_stable {v : ℕ} (N : Network v) (common : Bool) (s : QuartetState v) (i : Resolution)
    (k l : ℕ) (hk : (latest s).val ≤ k) (hl : (latest s).val ≤ l) :
    value N common k s i = value N common l s i := by
  sorry

theorem cf_recursion {v : ℕ} (N : Network v) (common : Bool) (s : QuartetState v) (i : Resolution) :
    cf N common s i =
      if (latest s).val = 0 then 1/3 else
      ∑ a : Label → Slot, allocationMass N common s a *
        (hit N s a 0 i + keep N s a 0 * hit N s a 1 i +
          keep N s a 0 * keep N s a 1 * cf N common (advance N s a) i) := by
  sorry

theorem edge_order {v : ℕ} (N : Network v) (s : QuartetState v) (a : Label → Slot)
    (i : Resolution) :
    hit N s a 0 i + keep N s a 0 * hit N s a 1 i =
    hit N s a 1 i + keep N s a 1 * hit N s a 0 i := by
  sorry

theorem genealogy_projection {v : ℕ} {G : Type} [Fintype G] (N : Network v) (b : Bool)
    (C : Completion v G) (k : ℕ) (s : QuartetState v) (i : Resolution) :
    project (history N b C k s) i = value N b k s i := by
  sorry

theorem history_law {v : ℕ} {G : Type} [Fintype G] (N : Network v) (h : valid N)
    (b : Bool) (C : Completion v G) (s : QuartetState v) :
    (∀ p g, 0 ≤ history N b C (4*v) s p g) ∧
    (∑ p, ∑ g, history N b C (4*v) s p g) = 1 ∧
    ∀ i, project (history N b C (4*v) s) i = cf N b s i := by
  sorry

theorem independent_displayed_law {v : ℕ} (N : Network v)
    (h : valid N) (zero : ∀ x j, N.survival x j = 0)
    (binary : ∀ x, (possibleChildren N x).card ≤ 2) (split : separated N)
    (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) (i : Resolution) :
    cf N false s i = switchLaw N s i := by
  sorry

theorem coupled_compact {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (D : Set (Parameter v → ℝ))
    (hc : IsCompact D) (hne : D.Nonempty) (hv : ∀ x ∈ D, valid (realize shape x)) :
    let I := coupled shape common rows '' D
    IsCompact I ∧ I.Nonempty ∧ ∀ p ∈ I, isCF p := by
  sorry

theorem rounded_counts {q : ℕ} (p : CFTable q) (hp : isCF p) (n : ℕ) :
    ∃ c : Counts q, rowTotal c n ∧ capacity p c ((n:ℝ)+2) := by
  sorry

theorem score_bound {q n : ℕ} (p b : CFTable q) (c : Counts q) (a : ℝ)
    (hp : isCF p) (hb : isCF b) (hc : capacity p c a)
    (ht : rowTotal c n) :
    score c b ≤ score c p * Real.exp (2 * (a * affinity p b - q * (n:ℝ))) := by
  sorry

theorem score_separates {q n : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty) (hcj : ∀ b ∈ J, isCF b)
    (c : Counts q) (ht : rowTotal c n) (a : ℝ) (hc : capacity p c a)
    (gap : ∀ b ∈ J, a * affinity p b < q * (n:ℝ)) : profile J c < score c p := by
  sorry

theorem finite_witness {q n : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty) (hcj : ∀ b ∈ J, isCF b)
    (gap : ∀ b ∈ J, ((n:ℝ)+2) * affinity p b < q * (n:ℝ)) :
    ∃ c : Counts q, rowTotal c n ∧ profile J c < score c p := by
  sorry

theorem exclusion_margin {q : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty)
    (hcj : ∀ b ∈ J, isCF b) (outside : p ∉ J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ c : Counts q, rowTotal c n →
      capacity p c ((1+δ) * n) → profile J c < score c p := by
  sorry

theorem profile_inclusion {q : ℕ} (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, isCF p) (hcj : ∀ p ∈ J, isCF p) :
    I ⊆ J ↔ dominates I J := by
  sorry

theorem empirical_selection {q : ℕ} (p : CFTable q) (J : Set (CFTable q))
    (hp : isCF p) (hj : IsCompact J) (hnj : J.Nonempty)
    (hcj : ∀ b ∈ J, isCF b) (outside : p ∉ J)
    (c : ℕ → Counts q) (totals : ∀ n, rowTotal (c n) n)
    (support : ∀ n k i, p k i = 0 → c n k i = 0)
    (converges : ∀ k i, Tendsto (fun n : ℕ => (c n k i:ℝ) / n) atTop (𝓝 (p k i))) :
    ∀ᶠ n in atTop, profile J (c n) < score (c n) p := by
  sorry

theorem joint_rounding {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (p : CFTable q)
    (h : jointLaw readout p) (n : ℕ) :
    ∃ d : G → ℕ, ∑ g, d g = n ∧
      capacity p (tableOf readout d) ((n:ℝ)+Fintype.card G) := by
  sorry

theorem joint_inclusion {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, jointLaw readout p) (hcj : ∀ p ∈ J, isCF p) :
    I ⊆ J ↔ ∀ d : G → ℕ, 0 < ∑ g, d g →
      profile I (tableOf readout d) ≤ profile J (tableOf readout d) := by
  sorry

theorem joint_equivalence {q : ℕ} {G : Type} [Fintype G]
    (readout : G → Fin q → Resolution) (I J : Set (CFTable q))
    (hi : IsCompact I) (hj : IsCompact J) (hni : I.Nonempty) (hnj : J.Nonempty)
    (hci : ∀ p ∈ I, jointLaw readout p) (hcj : ∀ p ∈ J, jointLaw readout p) :
    I = J ↔ ∀ d : G → ℕ, 0 < ∑ g, d g →
      profile I (tableOf readout d) = profile J (tableOf readout d) := by
  sorry

theorem identify_maximizers {q : ℕ} {T : Type} (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty) (c : Counts q) (t : T) :
    t ∈ maximizers I c ↔ ∃ p ∈ optimal I c, t ∈ signature I p := by
  sorry

theorem winner_exists {q : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty) (c : Counts q) :
    (maximizers I c).Nonempty ∧ (optimal I c).Nonempty := by
  sorry

theorem panel_selection {q : ℕ} {T : Type} [Fintype T] (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty)
    (good : ∀ t b, b ∈ I t → isCF b) (p : CFTable q) (trueModel : T) (hp : p ∈ I trueModel)
    (c : ℕ → Counts q) (totals : ∀ n, rowTotal (c n) n)
    (support : ∀ n k i, p k i = 0 → c n k i = 0)
    (converges : ∀ k i, Tendsto (fun n : ℕ => (c n k i:ℝ) / n) atTop (𝓝 (p k i))) :
    ∀ᶠ n in atTop, maximizers I (c n) ⊆ signature I p := by
  sorry

theorem table_enclosure {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (l z u : Point v)
    (hl : l ∈ unitCube v) (hu : u ∈ unitCube v) (lo : l ≤ z) (hi : z ≤ u) :
    0 ≤ imageBound shape common rows l u ∧
    imageBound shape common rows l u ≤ coupled shape common rows z ∧
    coupled shape common rows z ≤ imageBound shape common rows u l := by
  sorry

theorem score_enclosure {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q) (l z u : Point v)
    (hl : l ∈ unitCube v) (hu : u ∈ unitCube v) (lo : l ≤ z) (hi : z ≤ u) :
    scoreBound shape common rows c l u ≤ score c (coupled shape common rows z) ∧
    score c (coupled shape common rows z) ≤ scoreBound shape common rows c u l := by
  sorry

theorem convergence {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l u : Point v, l ∈ unitCube v → u ∈ unitCube v →
      (∀ j, |u j - l j| < δ) →
      |scoreBound shape common rows c u l - scoreBound shape common rows c l u| < ε := by
  sorry

theorem search_certificate {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q)
    (D : Set (Point v)) (hc : IsCompact D) (hne : D.Nonempty)
    (boxes : Set (Point v × Point v)) (cover : contains D boxes)
    (safe : ∀ m ∈ boxes, m.1 ∈ unitCube v ∧ m.2 ∈ unitCube v)
    (lower upper : ℝ)
    (witness : ∃ z ∈ D, lower ≤ score c (coupled shape common rows z))
    (bound : ∀ m ∈ boxes, scoreBound shape common rows c m.2 m.1 ≤ upper) :
    lower ≤ profile (coupled shape common rows '' D) c ∧
      profile (coupled shape common rows '' D) c ≤ upper := by
  sorry

end CoupledQuartetsChallenge
