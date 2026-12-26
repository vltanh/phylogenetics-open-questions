module

public import QuartetCorrection.Defs

public section

open QuartetCorrection
namespace QuartetCorrectionChallenge

theorem five_completion (N M : ReducedFive) (anchor : Fin 5)
    (hagree : ∀ omitted, omitted ≠ anchor → fiveCall N omitted = fiveCall M omitted) :
    fiveCall N anchor = fiveCall M anchor := by sorry

theorem pentagon_cyclic (order : Fin 5 ≃ Fin 5) (omitted : Fin 5) :
    (fiveCall (.pentagon order) omitted).cyclic = decide (omitted ≠ order 0) := by sorry

theorem good_vote_lower {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad erased : Finset Q)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hclean : ∀ i, Disjoint (inputs i) (bad ∪ erased) → vote i = some truth) :
    Fintype.card V ≤ (votesFor vote truth).card + bad.card + erased.card := by sorry

theorem false_vote_upper {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad : Finset Q)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hwrong : ∀ i l, vote i = some l → l ≠ truth → ∃ q, q ∈ inputs i ∧ q ∈ bad) :
    (wrongFor vote truth).card ≤ bad.card := by sorry

theorem panel_plurality {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad erased : Finset Q)
    (t e : ℕ) (hsize : 2 * t + e + 1 ≤ Fintype.card V)
    (ht : bad.card ≤ t) (he : erased.card ≤ e)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hclean : ∀ i, Disjoint (inputs i) (bad ∪ erased) → vote i = some truth)
    (hwrong : ∀ i l, vote i = some l → l ≠ truth → ∃ q, q ∈ inputs i ∧ q ∈ bad) :
    ∀ l, l ≠ truth → (votesFor vote l).card < (votesFor vote truth).card := by sorry

theorem witness_distance {Q V L : Type*} [DecidableEq Q] [Fintype Q] [Fintype V] [DecidableEq L]
    (a b : Q → L) (q : Q) (witness : V → Q) (hdiff : a q ≠ b q)
    (haway : ∀ v, witness v ≠ q) (hinj : Function.Injective witness)
    (hdiff_witness : ∀ v, a (witness v) ≠ b (witness v)) :
    Fintype.card V + 1 ≤ hamming a b := by sorry

theorem midpoint_observation {Q L : Type*} [DecidableEq Q] [Fintype Q] [DecidableEq L]
    (a b : Q → L) (t e : ℕ) (h : hamming a b ≤ 2 * t + e) :
    ∃ observed, matchesBudget a observed t e ∧ matchesBudget b observed t e := by sorry

theorem fifth_port_witness {A P : Type*} [DecidableEq A] [DecidableEq P]
    (port : A → P) (hybrid : P) (q : Finset A) (hsize : q.card = 4)
    (hdistinct : (q.image port).card = 4) (habsent : hybrid ∉ q.image port)
    (leaf : A) (hleaf : port leaf = hybrid) :
    (insert leaf q).card = 5 ∧ ((insert leaf q).image port).card = 5 ∧
      hybrid ∈ (insert leaf q).image port := by sorry

theorem hybrid_intersection {P : Type*} [DecidableEq P]
    (ports : Finset P) (hybrid : P) (hhybrid : hybrid ∈ ports) (hsize : 5 ≤ ports.card) :
    ∀ x : P, (∀ q : Finset P, q ⊆ ports → q.card = 4 → hybrid ∈ q → x ∈ q) ↔
      x = hybrid := by sorry

end QuartetCorrectionChallenge
