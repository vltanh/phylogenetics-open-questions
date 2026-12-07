module

public import EnsembleCoverage.Defs


@[expose] public section

/-!
# Literal alignment counterexamples to uncalibrated stopping

The two input strings are both `A^L`.  A column is identified by its residue
positions, not by its displayed letters.  The family has exactly one matched
pair `(i,j)` and otherwise singleton columns.  Actual strictly ordered row
embeddings below realize every member, without assuming alignment validity.

Source-reviewed draft; no compilation or kernel verification has been run.
-/

namespace EnsembleCoverage

open scoped BigOperators Classical

noncomputable section

abbrev MatchChoice (L : ℕ) := Fin L × Fin L
abbrev TwoColumn (L : ℕ) := Fin L ⊕ (Fin L ⊕ MatchChoice L)

def leftColumn {L : ℕ} (i : Fin L) : TwoColumn L := Sum.inl i
def rightColumn {L : ℕ} (j : Fin L) : TwoColumn L := Sum.inr (Sum.inl j)
def matchColumn {L : ℕ} (p : MatchChoice L) : TwoColumn L := Sum.inr (Sum.inr p)

/-- A literal alignment is specified by its row-to-column injections, strict
row order, and absence of all-gap columns.  Every residue has the letter A. -/
structure TwoRowAlignment (L : ℕ) where
  width : ℕ
  left : Fin L → Fin width
  right : Fin L → Fin width
  left_strict : StrictMono left
  right_strict : StrictMono right
  covered : ∀ c, (∃ i, left i = c) ∨ (∃ j, right j = c)

def leftPosition {L : ℕ} (p : MatchChoice L) (a : Fin L) : ℕ :=
  if a.val < p.1.val then a.val else p.2.val + a.val

def rightPosition {L : ℕ} (p : MatchChoice L) (b : Fin L) : ℕ :=
  if b.val ≤ p.2.val then p.1.val + b.val else L + b.val - 1

theorem leftPosition_lt {L : ℕ} (p : MatchChoice L) (a : Fin L) :
    leftPosition p a < 2 * L - 1 := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have ha := a.is_lt
  unfold leftPosition
  split_ifs <;> omega

theorem rightPosition_lt {L : ℕ} (p : MatchChoice L) (b : Fin L) :
    rightPosition p b < 2 * L - 1 := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have hb := b.is_lt
  unfold rightPosition
  split_ifs <;> omega

theorem leftPosition_strict {L : ℕ} (p : MatchChoice L) :
    StrictMono (leftPosition p) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  unfold leftPosition
  split_ifs <;> omega

theorem rightPosition_strict {L : ℕ} (p : MatchChoice L) :
    StrictMono (rightPosition p) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  have hi := p.1.is_lt
  have ha := a.is_lt
  have hb := b.is_lt
  unfold rightPosition
  split_ifs <;> omega

/-- The occupied intervals are H^i, V^j, D, H^(L-i-1), V^(L-j-1). -/
theorem positions_cover {L : ℕ} (p : MatchChoice L) (c : ℕ)
    (hc : c < 2 * L - 1) :
    (∃ a, leftPosition p a = c) ∨ (∃ b, rightPosition p b = c) := by
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  by_cases h₁ : c < p.1.val
  · left
    refine ⟨⟨c, by omega⟩, ?_⟩
    simp [leftPosition, h₁]
  · by_cases h₂ : c < p.1.val + p.2.val
    · right
      refine ⟨⟨c - p.1.val, by omega⟩, ?_⟩
      have h : c - p.1.val ≤ p.2.val := by omega
      simp only [rightPosition, h, if_true]
      omega
    · by_cases h₃ : c < L + p.2.val
      · left
        refine ⟨⟨c - p.2.val, by omega⟩, ?_⟩
        have h : ¬ c - p.2.val < p.1.val := by omega
        simp only [leftPosition, h, if_false]
        omega
      · right
        refine ⟨⟨c - L + 1, by omega⟩, ?_⟩
        have h : ¬ c - L + 1 ≤ p.2.val := by omega
        simp only [rightPosition, h, if_false]
        omega

def oneMatchAlignment {L : ℕ} (p : MatchChoice L) : TwoRowAlignment L where
  width := 2 * L - 1
  left a := ⟨leftPosition p a, leftPosition_lt p a⟩
  right b := ⟨rightPosition p b, rightPosition_lt p b⟩
  left_strict := by intro a b h; exact leftPosition_strict p h
  right_strict := by intro a b h; exact rightPosition_strict p h
  covered := by
    intro c
    rcases positions_cover p c.val c.is_lt with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a, Fin.ext ha⟩
    · exact Or.inr ⟨b, Fin.ext hb⟩

theorem oneMatch_width {L : ℕ} (p : MatchChoice L) :
    (oneMatchAlignment p).width = 2 * L - 1 := rfl

theorem oneMatch_collision {L : ℕ} (p : MatchChoice L) (a b : Fin L) :
    (oneMatchAlignment p).left a = (oneMatchAlignment p).right b ↔
      a = p.1 ∧ b = p.2 := by
  change (⟨leftPosition p a, leftPosition_lt p a⟩ : Fin (2 * L - 1)) =
    ⟨rightPosition p b, rightPosition_lt p b⟩ ↔ _
  rw [Fin.mk.injEq]
  have hi := p.1.is_lt
  have hj := p.2.is_lt
  have ha := a.is_lt
  have hb := b.is_lt
  have heqa : a = p.1 ↔ a.val = p.1.val := Fin.ext_iff
  have heqb : b = p.2 ↔ b.val = p.2.val := Fin.ext_iff
  rw [heqa, heqb]
  unfold leftPosition rightPosition
  split_ifs <;> omega

def columnOccurs {L : ℕ} (A : TwoRowAlignment L) : TwoColumn L → Prop
  | Sum.inl i => ∀ j, A.left i ≠ A.right j
  | Sum.inr (Sum.inl j) => ∀ i, A.left i ≠ A.right j
  | Sum.inr (Sum.inr p) => A.left p.1 = A.right p.2

def alignmentColumns {L : ℕ} (A : TwoRowAlignment L) : Finset (TwoColumn L) :=
  Finset.univ.filter (columnOccurs A)

def oneMatchColumns {L : ℕ} (p : MatchChoice L) : Finset (TwoColumn L) :=
  insert (matchColumn p)
    (((Finset.univ.erase p.1).image leftColumn) ∪
      ((Finset.univ.erase p.2).image rightColumn))

@[simp] theorem left_mem_oneMatch {L : ℕ} (p : MatchChoice L) (i : Fin L) :
    leftColumn i ∈ oneMatchColumns p ↔ i ≠ p.1 := by
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

@[simp] theorem right_mem_oneMatch {L : ℕ} (p : MatchChoice L) (j : Fin L) :
    rightColumn j ∈ oneMatchColumns p ↔ j ≠ p.2 := by
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

@[simp] theorem match_mem_oneMatch {L : ℕ} (p q : MatchChoice L) :
    matchColumn q ∈ oneMatchColumns p ↔ q = p := by
  simp [oneMatchColumns, leftColumn, rightColumn, matchColumn]

/-- The family column set is exactly that of the actual ordered alignment. -/
theorem oneMatch_realized {L : ℕ} (p : MatchChoice L) :
    alignmentColumns (oneMatchAlignment p) = oneMatchColumns p := by
  ext c
  rcases c with i | (j | q)
  · change (leftColumn i ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change leftColumn i ∈ alignmentColumns (oneMatchAlignment p) ↔ leftColumn i ∈ oneMatchColumns p
    rw [left_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, leftColumn, ne_eq, oneMatch_collision]
    constructor
    · intro h hi
      exact h p.2 ⟨hi, rfl⟩
    · intro hi j h
      exact hi h.1
  · change (rightColumn j ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change rightColumn j ∈ alignmentColumns (oneMatchAlignment p) ↔ rightColumn j ∈ oneMatchColumns p
    rw [right_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, rightColumn, ne_eq, oneMatch_collision]
    constructor
    · intro h hj
      exact h p.1 ⟨rfl, hj⟩
    · intro hj i h
      exact hj h.2
  · change (matchColumn q ∈ alignmentColumns (oneMatchAlignment p)) ↔ _
    change matchColumn q ∈ alignmentColumns (oneMatchAlignment p) ↔ matchColumn q ∈ oneMatchColumns p
    rw [match_mem_oneMatch]
    simp only [alignmentColumns, Finset.mem_filter, Finset.mem_univ, true_and,
      columnOccurs, matchColumn, oneMatch_collision, Prod.ext_iff]

theorem oneMatch_card {L : ℕ} (p : MatchChoice L) :
    (oneMatchColumns p).card = 2 * L - 1 := by
  have hd : Disjoint ((Finset.univ.erase p.1).image leftColumn)
      ((Finset.univ.erase p.2).image rightColumn) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hc'
    simp [leftColumn, rightColumn] at h
  have hn : matchColumn p ∉ ((Finset.univ.erase p.1).image leftColumn) ∪
      ((Finset.univ.erase p.2).image rightColumn) := by
    simp [leftColumn, rightColumn, matchColumn]
  have ha : Function.Injective (@leftColumn L) := by
    intro i j h
    simpa [leftColumn] using h
  have hb : Function.Injective (@rightColumn L) := by
    intro i j h
    simpa [rightColumn] using h
  rw [oneMatchColumns, Finset.card_insert_of_notMem hn,
    Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ hb]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hp := p.1.is_lt
  omega

/-- A member can lose only the other member's two excluded singleton columns
and its own matched column when the second member is substituted. -/
theorem oneMatch_difference_subset {L : ℕ} (p q : MatchChoice L) :
    oneMatchColumns p \ oneMatchColumns q ⊆
      {leftColumn q.1, rightColumn q.2, matchColumn p} := by
  intro c hc
  rcases Finset.mem_sdiff.mp hc with ⟨hp, hq⟩
  rcases c with i | (j | r)
  · change leftColumn i ∈ _
    have hi : i = q.1 := by
      change leftColumn i ∉ oneMatchColumns q at hq
      simpa only [left_mem_oneMatch, not_not] using hq
    subst i
    simp
  · change rightColumn j ∈ _
    have hj : j = q.2 := by
      change rightColumn j ∉ oneMatchColumns q at hq
      simpa only [right_mem_oneMatch, not_not] using hq
    subst j
    simp
  · change matchColumn r ∈ _
    have hr : r = p := (match_mem_oneMatch p r).mp hp
    subst r
    simp

theorem oneMatch_difference_card {L : ℕ} (p q : MatchChoice L) :
    (oneMatchColumns p \ oneMatchColumns q).card ≤ 3 := by
  calc
    _ ≤ ({leftColumn q.1, rightColumn q.2, matchColumn p} :
      Finset (TwoColumn L)).card := Finset.card_le_card (oneMatch_difference_subset p q)
    _ = 3 := by simp [leftColumn, rightColumn, matchColumn]

def singletonCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p \ oneMatchColumns q).card +
    (oneMatchColumns q \ oneMatchColumns p).card

def reproducedCountTwo {L : ℕ} (p q : MatchChoice L) : ℕ :=
  (oneMatchColumns p ∩ oneMatchColumns q).card

theorem singleton_count_le_six {L : ℕ} (p q : MatchChoice L) :
    singletonCountTwo p q ≤ 6 := by
  have hp := oneMatch_difference_card p q
  have hq := oneMatch_difference_card q p
  unfold singletonCountTwo
  omega

theorem reproduced_count_lower {L : ℕ} (p q : MatchChoice L) :
    2 * L - 4 ≤ reproducedCountTwo p q := by
  have hc := Finset.card_sdiff_add_card_inter (oneMatchColumns p) (oneMatchColumns q)
  rw [oneMatch_card] at hc
  have hd := oneMatch_difference_card p q
  unfold reproducedCountTwo
  omega

/-- The source's n2 > n1 suggestion fires after any two sampled alignments,
even though the missing-column probability below can be arbitrarily near one. -/
theorem singleton_rule_always_fires {L : ℕ} (hL : 6 ≤ L)
    (p q : MatchChoice L) : singletonCountTwo p q < reproducedCountTwo p q := by
  have hs := singleton_count_le_six p q
  have hr := reproduced_count_lower p q
  omega

def seenOneMatchColumns {L : ℕ} (D : Finset (MatchChoice L)) : Finset (TwoColumn L) :=
  D.biUnion oneMatchColumns

@[simp] theorem match_mem_seen {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : matchColumn p ∈ seenOneMatchColumns D ↔ p ∈ D := by
  simp [seenOneMatchColumns]

theorem oneMatch_seen_iff {L : ℕ} (D : Finset (MatchChoice L))
    (p : MatchChoice L) : oneMatchColumns p ⊆ seenOneMatchColumns D ↔ p ∈ D := by
  constructor
  · intro h
    exact (match_mem_seen D p).mp (h ((match_mem_oneMatch p p).mpr rfl))
  · intro hp c hc
    exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩

theorem oneMatch_columns_injective (L : ℕ) :
    Function.Injective (@oneMatchColumns L) := by
  intro p q h
  apply (match_mem_oneMatch q p).mp
  rw [← h]
  exact (match_mem_oneMatch p p).mpr rfl

theorem matchChoice_card (L : ℕ) : Fintype.card (MatchChoice L) = L ^ 2 := by
  simp [MatchChoice, pow_two]

def oneMatchRisk {L : ℕ} (D : Finset (MatchChoice L)) : ℚ :=
  probability (fun p : MatchChoice L => ¬ oneMatchColumns p ⊆ seenOneMatchColumns D)

/-- This is the same missing-column risk used by the stopping theorem, with
one uniform seed per literal pair choice. -/
theorem oneMatch_risk_is_stratum {L : ℕ} (D : Finset (MatchChoice L))
    (h : Fin 4) :
    risk (fun (_ : Fin 4) p => oneMatchColumns p) (seenOneMatchColumns D) h =
      oneMatchRisk D := rfl

/-- The next seed is uniform on the L^2 literal match choices.  Every unseen
choice introduces its distinctive matched column, and no seen choice is novel. -/
theorem oneMatch_risk_exact {L : ℕ} (hL : 0 < L) (D : Finset (MatchChoice L)) :
    oneMatchRisk D = 1 - (D.card : ℚ) / ((L : ℚ) ^ 2) := by
  classical
  have hprob : oneMatchRisk D = ((Dᶜ).card : ℚ) / Fintype.card (MatchChoice L) := by
    rw [oneMatchRisk, probability_eq_card]
    apply congrArg (fun n : ℕ => (n : ℚ) / Fintype.card (MatchChoice L))
    apply congrArg Finset.card
    ext p
    simp [oneMatch_seen_iff]
  have hc : D.card ≤ L * L := by
    simpa [MatchChoice, Fintype.card_prod] using Finset.card_le_univ D
  have hq : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  rw [hprob, Finset.card_compl]
  simp only [MatchChoice, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.cast_sub hc]
  push_cast
  field_simp [hq]

def observedChoices {L t : ℕ} (samples : Fin t → MatchChoice L) :
    Finset (MatchChoice L) := Finset.univ.image samples

theorem observedChoices_card {L t : ℕ} (samples : Fin t → MatchChoice L) :
    (observedChoices samples).card ≤ t := by
  simpa [observedChoices] using Finset.card_image_le (s := Finset.univ) (f := samples)

theorem sample_risk_lower {L t : ℕ} (hL : 0 < L)
    (samples : Fin t → MatchChoice L) :
    1 - (t : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk (observedChoices samples) := by
  rw [oneMatch_risk_exact hL]
  have hc : ((observedChoices samples).card : ℚ) ≤ (t : ℚ) := by
    exact_mod_cast observedChoices_card samples
  have hd := div_le_div_of_nonneg_right hc (sq_nonneg (L : ℚ))
  linarith

theorem two_sample_risk_lower {L : ℕ} (hL : 0 < L) (p q : MatchChoice L) :
    1 - (2 : ℚ) / ((L : ℚ) ^ 2) ≤ oneMatchRisk ({p, q} : Finset (MatchChoice L)) := by
  rw [oneMatch_risk_exact hL]
  have hc : ({p, q} : Finset (MatchChoice L)).card ≤ 2 := by
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hcq : (({p, q} : Finset (MatchChoice L)).card : ℚ) ≤ 2 := by exact_mod_cast hc
  have hd := div_le_div_of_nonneg_right hcq (sq_nonneg (L : ℚ))
  linarith

/-- Every replicate has exactly 2L-1 columns, so this is precisely the proposed
median-column cap, for every possible history and not merely in expectation. -/
theorem median_cap_risk_lower {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) ≤
      oneMatchRisk (observedChoices samples) := by
  have hb := sample_risk_lower hL samples
  have hn : 1 ≤ 2 * L := by omega
  have hq : (L : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have he : (1 : ℚ) - ((2 * L - 1 : ℕ) : ℚ) / ((L : ℚ) ^ 2) =
      ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) := by
    rw [Nat.cast_sub hn]
    push_cast
    field_simp [hq]
    ring
  rwa [he] at hb

theorem median_cap_risk_simple {L : ℕ} (hL : 0 < L)
    (samples : Fin (2 * L - 1) → MatchChoice L) :
    1 - 2 / (L : ℚ) ≤ oneMatchRisk (observedChoices samples) := by
  have hb := median_cap_risk_lower hL samples
  have hq : (0 : ℚ) < L := by exact_mod_cast hL
  have he : ((L : ℚ) - 1) ^ 2 / ((L : ℚ) ^ 2) =
      1 - 2 / (L : ℚ) + 1 / ((L : ℚ) ^ 2) := by
    field_simp [ne_of_gt hq]
    ring
  rw [he] at hb
  have hp : (0 : ℚ) ≤ 1 / ((L : ℚ) ^ 2) := by positivity
  linarith

/-- There is no distribution-free diversity guarantee for the median cap,
even within actual two-row alignments of nonempty equal-letter strings. -/
theorem median_cap_arbitrarily_bad (ε : ℚ) (hε : 0 < ε) :
    ∃ L : ℕ, 6 ≤ L ∧ ∀ samples : Fin (2 * L - 1) → MatchChoice L,
      1 - ε < oneMatchRisk (observedChoices samples) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℚ) / ε)
  let L := max 6 n
  have hL : 6 ≤ L := le_max_left _ _
  have hnL : (n : ℚ) ≤ (L : ℚ) := by exact_mod_cast (le_max_right 6 n)
  have hLq : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlarge : (2 : ℚ) / ε < L := lt_of_lt_of_le hn hnL
  have hprod : (2 : ℚ) < (L : ℚ) * ε := (div_lt_iff₀ hε).mp hlarge
  have hsmall : (2 : ℚ) / L < ε := (div_lt_iff₀ hLq).mpr (by nlinarith)
  refine ⟨L, hL, ?_⟩
  intro samples
  have hb := median_cap_risk_simple (show 0 < L by omega) samples
  linarith

end

end EnsembleCoverage
