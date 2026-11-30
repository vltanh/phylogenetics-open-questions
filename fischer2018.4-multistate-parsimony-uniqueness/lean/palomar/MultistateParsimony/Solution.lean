import Mathlib

namespace MultistateParsimonyChallenge

/-!
Oriented split systems: A and its complement represent the two orientations of
one unrooted split.  The erasure deck retains the identity of the deleted taxon.
The parsimony application in the paper uses the standard split and Fitch facts
through an explicit score interface; those facts are not hidden Lean axioms.
-/
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev SplitSystem (α : Type*) := Finset (Finset α)

def complement (A : Finset α) : Finset α := univ \ A

def Compatible (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ

def PairwiseCompatible (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, Compatible A B

def Internal (A : Finset α) : Prop :=
  2 ≤ A.card ∧ 2 ≤ (complement A).card

def toggle (A : Finset α) (x : α) : Finset α :=
  if x ∈ A then A.erase x else insert x A

def repairs (S : SplitSystem α) (A : Finset α) : Finset α :=
  univ.filter (fun x => toggle A x ∈ S)

def deck (S : SplitSystem α) : Finset (α × Finset α) :=
  (univ.product S).image (fun p => (p.1, p.2.erase p.1))

def missing (S U : SplitSystem α) : SplitSystem α := U \ S

def witnesses (S U : SplitSystem α) : Finset (α × Finset α) :=
  deck U \ deck S

/-- The score interface states the *local* bounds used in the application.
`B` indexes oriented binary characters of score two on the source tree.
`C` indexes unordered three-block partitions of score two on the source tree.
The map from singleton witnesses to positive ternary partitions has fibers at most two.
Its validity and that of `binaryScore`/`ternaryScore` are classical parsimony
representation facts, explicitly listed in the paper and README.
-/
structure ScoreInterface (S U : SplitSystem α) (γ : Type*) [DecidableEq γ] where
  B : Finset (Finset α)
  C : Finset γ
  binaryScore : Finset α → ℕ
  ternaryScore : γ → ℕ
  binary_ge_one : ∀ A ∈ B, 1 ≤ binaryScore A
  binary_one_split : ∀ A ∈ B, binaryScore A = 1 → A ∈ missing S U
  ternary_ge_two : ∀ P ∈ C, 2 ≤ ternaryScore P
  witnessMap : α × Finset α → γ
  witness_mem : ∀ w ∈ witnesses U S, witnessMap w ∈ C
  witness_gain : ∀ w ∈ witnesses U S, 3 ≤ ternaryScore (witnessMap w)
  witness_fiber : ∀ P ∈ C,
    ((witnesses U S).filter (fun w => witnessMap w = P)).card ≤ 2

def binaryDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ A ∈ p.B, ((p.binaryScore A : ℤ) - 2)

def ternaryDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ P ∈ p.C, ((p.ternaryScore P : ℤ) - 2)

/-- Difference for the alignment containing every labelled r-state score-two
character once. The binary sum uses both orientations, the ternary sum uses
unordered partitions; hence the explicit factor 2 before the ternary term. -/
def labelledDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    (binaryDifference p + 2 * ((r : ℤ) - 2) * ternaryDifference p)

def ValidWitness (w : α × Finset α) : Prop :=
  w.1 ∉ w.2 ∧ 2 ≤ w.2.card ∧ 2 ≤ (univ \ insert w.1 w.2).card


def singletonPartition (w : α × Finset α) : Finset (Finset α) :=
  {{w.1}, w.2, univ \ insert w.1 w.2}

/-- Actual score tables, extended by zero on objects that are not characters.
The fields are the precise low-score representation bridge, not global score
inequalities. They are explicit assumptions of the representation theorem. -/
structure LocalScores (S U : SplitSystem α) where
  sourceBinary : Finset α → ℕ
  targetBinary : Finset α → ℕ
  sourceTernary : Finset (Finset α) → ℕ
  targetTernary : Finset (Finset α) → ℕ
  source_binary_one : ∀ A, sourceBinary A = 1 ↔ A ∈ S
  target_binary_one : ∀ A, targetBinary A = 1 ↔ A ∈ U
  binary_nonconstant : ∀ A, sourceBinary A = 2 → 1 ≤ targetBinary A
  ternary_lower : ∀ P, sourceTernary P = 2 → 2 ≤ targetTernary P
  valid_witness : ∀ w ∈ witnesses U S, ValidWitness w
  source_singleton : ∀ w, ValidWitness w →
    (sourceTernary (singletonPartition w) = 2 ↔ w ∈ deck S)
  target_singleton : ∀ w, ValidWitness w →
    (targetTernary (singletonPartition w) = 2 ↔ w ∈ deck U)

def sourceBinaryColumns {S U : SplitSystem α} (s : LocalScores S U) :
    Finset (Finset α) := univ.filter (fun A => s.sourceBinary A = 2)

def sourceTernaryColumns {S U : SplitSystem α} (s : LocalScores S U) :
    Finset (Finset (Finset α)) := univ.filter (fun P => s.sourceTernary P = 2)

def localLabelledDifference {S U : SplitSystem α} (s : LocalScores S U)
    (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    ((∑ A ∈ sourceBinaryColumns s, ((s.targetBinary A : ℤ) - 2)) +
      2 * ((r : ℤ) - 2) *
        (∑ P ∈ sourceTernaryColumns s, ((s.targetTernary P : ℤ) - 2)))

def weightedExtensionDifference {β : Type*} [DecidableEq β]
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ) : ℝ :=
  ∑ i ∈ L, weight i * ((target i : ℝ) - (source i : ℝ))


def fiveCherries : Finset (Finset (Finset (Fin 5))) :=
  (((univ : Finset (Fin 5)).powersetCard 2).powersetCard 2).filter
    (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)


def fiveSystem (P : Finset (Finset (Fin 5))) : SplitSystem (Fin 5) :=
  let terminals := (univ : Finset (Fin 5)).image (fun x => ({x} : Finset (Fin 5)))
  terminals ∪ terminals.image complement ∪ P ∪ P.image complement


def mergeFitch (a b : Finset (Fin 3) × ℕ) : Finset (Fin 3) × ℕ :=
  if (a.1 ∩ b.1).Nonempty then (a.1 ∩ b.1,a.2+b.2)
  else (a.1 ∪ b.1,a.2+b.2+1)


def quartetScore (q : Fin 3) (f : Fin 4 → Fin 3) : ℕ :=
  let leaf := fun i : Fin 4 => (({f i} : Finset (Fin 3)),0)
  if q = 0 then
    (mergeFitch (mergeFitch (leaf 0) (leaf 1)) (mergeFitch (leaf 2) (leaf 3))).2
  else if q = 1 then
    (mergeFitch (mergeFitch (leaf 0) (leaf 2)) (mergeFitch (leaf 1) (leaf 3))).2
  else
    (mergeFitch (mergeFitch (leaf 0) (leaf 3)) (mergeFitch (leaf 1) (leaf 2))).2


def quartetBinary : Finset (Fin 4 → Fin 3) :=
  {![0,1,0,1], ![0,1,1,0]}


def quartetTernary : Finset (Fin 4 → Fin 3) :=
  {![0,0,1,2], ![0,1,0,2], ![0,1,2,0],
   ![0,1,1,2], ![0,1,2,1], ![0,1,2,2]}


def quartetGap (r : ℕ) (q : Fin 3) : ℤ :=
  (r.choose 2 : ℤ) * 2 *
      (∑ f ∈ quartetBinary, ((quartetScore q f : ℤ) - quartetScore 0 f)) +
  (r : ℤ) * ((r : ℤ)-1) * ((r : ℤ)-2) *
      (∑ f ∈ quartetTernary, ((quartetScore q f : ℤ) - quartetScore 0 f))

def quartetSourceSplit : Fin 4 → Fin 3 := ![0,0,1,1]

def quartetAtMostTwoGap (r : ℕ) (q : Fin 3) : ℤ :=
  quartetGap r q + 2 * (r.choose 2 : ℤ) *
    ((quartetScore q quartetSourceSplit : ℤ) - quartetScore 0 quartetSourceSplit)

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem erase_toggle (A : Finset α) (x : α) :
    (toggle A x).erase x = A.erase x := by
  by_cases hx : x ∈ A <;> simp [toggle, hx]

/-- An erasure fiber consists of a set without x and the same set with x. -/
theorem erase_fiber (A : Finset α) (x : α) :
    A = A.erase x ∨ A = insert x (A.erase x) := by
  by_cases hx : x ∈ A
  · exact Or.inr (Finset.insert_erase hx).symm
  · exact Or.inl (Finset.erase_eq_of_not_mem hx).symm

theorem erase_eq_cases {A B : Finset α} {x : α}
    (h : A.erase x = B.erase x) : B = A ∨ B = toggle A x := by
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
  · left
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x (A.erase x) := by rw [h]
      _ = A := insert_erase hx
  · right
    simpa [toggle, hx, erase_eq_of_not_mem hy] using h.symm
  · right
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x A := by rw [← h, erase_eq_of_not_mem hx]
      _ = toggle A x := by simp [toggle, hx]
  · left
    simpa [erase_eq_of_not_mem hx, erase_eq_of_not_mem hy] using h.symm

theorem mem_deck_iff (S : SplitSystem α) (x : α) (A : Finset α) :
    (x,A) ∈ deck S ↔ ∃ B ∈ S, B.erase x = A := by
  constructor
  · intro h
    obtain ⟨⟨y,B⟩,hmem,heq⟩ := mem_image.mp h
    have hy : y = x := congrArg Prod.fst heq
    subst y
    exact ⟨B,(mem_product.mp hmem).2,congrArg Prod.snd heq⟩
  · rintro ⟨B,hB,h⟩
    apply mem_image.mpr
    exact ⟨(x,B),mem_product.mpr ⟨mem_univ _,hB⟩,Prod.ext rfl h⟩

/-- A missing oriented split can reappear after deleting x only by toggling x. -/
theorem repaired_iff {S : SplitSystem α} {A : Finset α} (hA : A ∉ S) (x : α) :
    (x,A.erase x) ∈ deck S ↔ toggle A x ∈ S := by
  rw [mem_deck_iff]
  constructor
  · rintro ⟨B,hB,h⟩
    rcases erase_eq_cases h.symm with hBA | hBA
    · exact False.elim (hA (hBA ▸ hB))
    · exact hBA ▸ hB
  · intro h
    exact ⟨toggle A x,h,erase_toggle A x⟩

private theorem third_point {A : Finset α} (hA : 3 ≤ A.card)
    (x y : α) : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  have h1 : A.card ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · have hh := card_erase_add_one hx
      omega
    · rw [erase_eq_of_not_mem hx]
      omega
  have h2 : (A.erase x).card ≤ ((A.erase x).erase y).card + 1 := by
    by_cases hy : y ∈ A.erase x
    · have hh := card_erase_add_one hy
      omega
    · rw [erase_eq_of_not_mem hy]
      omega
  have hpos : 0 < ((A.erase x).erase y).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  exact ⟨z,mem_of_mem_erase (mem_of_mem_erase hz),
    (mem_erase.mp (mem_of_mem_erase hz)).1,(mem_erase.mp hz).1⟩

/-- Erasing different members from a side of size at least three gives
incompatible splits.  This is the entire repair-count mechanism. -/
theorem incompatible_erases {A : Finset α} (hA : 3 ≤ A.card)
    (hproper : A ≠ univ) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : ¬Compatible (A.erase x) (A.erase y) := by
  obtain ⟨z,hz,hzx,hzy⟩ := third_point hA x y
  intro h
  rcases h with h | h | h | h
  · have hyx : y ∈ A.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
    have := h hyx
    simpa using this
  · have hxy' : x ∈ A.erase y := mem_erase.mpr ⟨hxy,hx⟩
    have := h hxy'
    simpa using this
  · exact (Finset.disjoint_left.mp h)
      (mem_erase.mpr ⟨hzx,hz⟩) (mem_erase.mpr ⟨hzy,hz⟩)
  · apply hproper
    apply Finset.eq_univ_iff_forall.mpr
    intro w
    have hw : w ∈ A.erase x ∪ A.erase y := by rw [h]; simp
    rcases mem_union.mp hw with hw | hw
    · exact mem_of_mem_erase hw
    · exact mem_of_mem_erase hw

/-- Inserting different members of a complementary side of size at least
three also gives incompatible splits. -/
theorem incompatible_inserts {A : Finset α} (hA : A.Nonempty)
    (hC : 3 ≤ (complement A).card) {x y : α}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    ¬Compatible (insert x A) (insert y A) := by
  obtain ⟨z,hz,hzx,hzy⟩ := third_point hC x y
  have hzA : z ∉ A := (mem_sdiff.mp hz).2
  obtain ⟨a,ha⟩ := hA
  intro h
  rcases h with h | h | h | h
  · have hh := h (mem_insert_self x A)
    exact (mem_insert.mp hh).elim hxy hx
  · have hh := h (mem_insert_self y A)
    exact (mem_insert.mp hh).elim (Ne.symm hxy) hy
  · exact (Finset.disjoint_left.mp h) (mem_insert_of_mem ha) (mem_insert_of_mem ha)
  · have hh : z ∈ insert x A ∪ insert y A := by rw [h]; simp
    simp only [mem_union,mem_insert] at hh
    exact hh.elim (fun hh => hh.elim hzx hzA) (fun hh => hh.elim hzy hzA)

theorem inside_repairs_le_one (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : 3 ≤ A.card) (hproper : A ≠ univ) :
    ((repairs S A).filter (fun x => x ∈ A)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxA := (mem_filter.mp hx).2
  have hyA := (mem_filter.mp hy).2
  have hxS : A.erase x ∈ S := by
    simpa [repairs,toggle,hxA] using (mem_filter.mp hx).1
  have hyS : A.erase y ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp hy).1
  by_contra hxy
  exact incompatible_erases hA hproper hxA hyA hxy (hS _ hxS _ hyS)

theorem outside_repairs_le_one (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : A.Nonempty) (hC : 3 ≤ (complement A).card) :
    ((repairs S A).filter (fun x => x ∉ A)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hxA := (mem_filter.mp hx).2
  have hyA := (mem_filter.mp hy).2
  have hxS : insert x A ∈ S := by
    simpa [repairs,toggle,hxA] using (mem_filter.mp hx).1
  have hyS : insert y A ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp hy).1
  by_contra hxy
  exact incompatible_inserts hA hC hxA hyA hxy (hS _ hxS _ hyS)

/-- At least five taxa is sharp: a missing quartet split has four repairs. -/
theorem at_most_three_repairs (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : Internal A) (hn : 5 ≤ Fintype.card α) :
    (repairs S A).card ≤ 3 := by
  have hsum : A.card + (complement A).card = Fintype.card α := by
    rw [complement, Finset.card_sdiff (Finset.subset_univ A), Finset.card_univ]
    have ha := Finset.card_le_univ A
    omega
  have hproper : A ≠ univ := by
    intro h
    simpa [h,complement] using hA.2
  have hnon : A.Nonempty := card_pos.mp (by omega)
  have split : ((repairs S A).filter (fun x => x ∈ A)).card +
      ((repairs S A).filter (fun x => x ∉ A)).card = (repairs S A).card := by
    simpa using Finset.card_filter_add_card_filter_not (s := repairs S A)
      (p := fun x => x ∈ A)
  have inbd : ((repairs S A).filter (fun x => x ∈ A)).card ≤ A.card :=
    card_le_card (fun x hx => (mem_filter.mp hx).2)
  have outbd : ((repairs S A).filter (fun x => x ∉ A)).card ≤ (complement A).card :=
    card_le_card (fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
  by_cases ha3 : 3 ≤ A.card
  · have hi := inside_repairs_le_one S hS A ha3 hproper
    by_cases hc3 : 3 ≤ (complement A).card
    · have ho := outside_repairs_le_one S hS A hnon hc3
      omega
    · omega
  · have hc3 : 3 ≤ (complement A).card := by omega
    have ho := outside_repairs_le_one S hS A hnon hc3
    omega

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every oriented split has at most two preimages over an erasure witness. -/
theorem erasure_fiber_card_le_two (M : SplitSystem α) (w : α × Finset α) :
    (M.filter (fun A => A.erase w.1 = w.2)).card ≤ 2 := by
  have sub : M.filter (fun A => A.erase w.1 = w.2) ⊆
      {w.2,insert w.1 w.2} := by
    intro A hA
    have h := (mem_filter.mp hA).2
    rcases erase_fiber A w.1 with hA | hA <;> simp [hA,h]
  have hh := card_le_card sub
  have hc : ({w.2,insert w.1 w.2} : Finset (Finset α)).card ≤ 2 := by
    by_cases h : w.2 = insert w.1 w.2 <;> simp [h]
  omega

/-- There are at least n−3 distinct erased witnesses above each missing split. -/
theorem witnesses_above (S U : SplitSystem α) (hS : PairwiseCompatible S)
    (hn : 5 ≤ Fintype.card α) {A : Finset α}
    (hA : A ∈ missing S U) (hi : Internal A) :
    Fintype.card α - 3 ≤
      ((witnesses S U).filter (fun w => A.erase w.1 = w.2)).card := by
  have hAU : A ∈ U := (mem_sdiff.mp hA).1
  have hAS : A ∉ S := (mem_sdiff.mp hA).2
  let good : Finset α := univ \ repairs S A
  have hgood : Fintype.card α - 3 ≤ good.card := by
    have hr := at_most_three_repairs S hS A hi hn
    dsimp [good]
    rw [card_sdiff (subset_univ _),card_univ]
    omega
  have maps : ∀ x ∈ good,
      (x,A.erase x) ∈ (witnesses S U).filter (fun w => A.erase w.1 = w.2) := by
    intro x hx
    have hxr : toggle A x ∉ S := by
      have h := (mem_sdiff.mp hx).2
      simpa [repairs] using h
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
    · exact (mem_deck_iff U x (A.erase x)).mpr ⟨A,hAU,rfl⟩
    · intro hh
      exact hxr ((repaired_iff hAS x).mp hh)
  have hc := Finset.card_le_card_of_injOn
    (s := good)
    (t := (witnesses S U).filter (fun w => A.erase w.1 = w.2))
    (fun x => (x,A.erase x)) maps
    (by intro x hx y hy h; exact congrArg Prod.fst h)
  omega

/-- Uniform oriented split-deck bound. No tree, score, or reconstruction
hypothesis is assumed: compatibility and internality suffice. -/
theorem split_deck_lower_bound (S U : SplitSystem α)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A) :
    (missing S U).card * (Fintype.card α - 3) ≤ 2 * (witnesses S U).card := by
  have h := Finset.card_mul_le_card_mul
    (s := missing S U) (t := witnesses S U)
    (m := Fintype.card α - 3) (n := 2)
    (fun A w => A.erase w.1 = w.2)
    (fun A hA => by
      simpa only [Finset.bipartiteAbove] using witnesses_above S U hS hn hA (hi A hA))
    (fun w hw => by
      simpa only [Finset.bipartiteBelow] using erasure_fiber_card_le_two (missing S U) w)
  simpa [Nat.mul_comm] using h

/-- Equal-size decks have equally many witnesses in either direction. -/
theorem witness_card_symmetry (S U : SplitSystem α)
    (h : (deck S).card = (deck U).card) :
    (witnesses S U).card = (witnesses U S).card := by
  have a := Finset.card_sdiff_add_card_inter (deck U) (deck S)
  have b := Finset.card_sdiff_add_card_inter (deck S) (deck U)
  rw [Finset.inter_comm (deck U) (deck S)] at a
  dsimp [witnesses]
  omega

/-- For six or more taxa, source-only singleton witnesses outnumber all
competitor-only splits, even before the alphabet factor is used. -/
theorem witnesses_strictly_more (S U : SplitSystem α)
    (hS : PairwiseCompatible S) (hn : 6 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    (missing S U).card < (witnesses U S).card := by
  have h := split_deck_lower_bound S U hS (by omega) hi
  rw [witness_card_symmetry S U hdeck] at h
  have hfac : 3 ≤ Fintype.card α - 3 := by omega
  have hm := Nat.mul_le_mul_left (missing S U).card hfac
  omega

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Erasure witnesses used in the tree application have exactly one singleton;
the two other blocks each contain at least two taxa. -/


/-- Distinct singleton labels cannot give the same valid ternary partition. -/
theorem singleton_label_unique {w v : α × Finset α}
    (hv : ValidWitness v) (h : singletonPartition w = singletonPartition v) :
    w.1 = v.1 := by
  have hm : ({w.1} : Finset α) ∈ singletonPartition v := by
    rw [← h]
    simp [singletonPartition]
  simp only [singletonPartition,mem_insert,mem_singleton] at hm
  rcases hm with hm | hm | hm
  · simpa using hm
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hv.2.1
    omega
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hv.2.2
    omega

theorem singleton_side_cases {w v : α × Finset α}
    (hw : ValidWitness w) (h : singletonPartition w = singletonPartition v) :
    w.2 = v.2 ∨ w.2 = univ \ insert v.1 v.2 := by
  have hm : w.2 ∈ singletonPartition v := by
    rw [← h]
    simp [singletonPartition]
  simp only [singletonPartition,mem_insert,mem_singleton] at hm
  rcases hm with hm | hm | hm
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hw.2.1
    omega
  · exact Or.inl hm
  · exact Or.inr hm

/-- The second factor two is *not* another loss in the split-deck bound:
this fiber translates oriented deck witnesses to unordered partitions,
while oriented binary split losses have the same factor two. -/
theorem singleton_partition_fiber_le_two
    (W : Finset (α × Finset α)) (valid : ∀ w ∈ W, ValidWitness w)
    (P : Finset (Finset α)) :
    (W.filter (fun w => singletonPartition w = P)).card ≤ 2 := by
  let F := W.filter (fun w => singletonPartition w = P)
  by_cases hf : F.Nonempty
  · obtain ⟨v,hv⟩ := hf
    have hvW := (mem_filter.mp hv).1
    have hvP := (mem_filter.mp hv).2
    have maps : ∀ w ∈ F, w.2 ∈ {v.2, univ \ insert v.1 v.2} := by
      intro w hw
      have hwW := (mem_filter.mp hw).1
      have hwP := (mem_filter.mp hw).2
      have h := singleton_side_cases (valid w hwW) (hwP.trans hvP.symm)
      simpa using h
    have inj : (F : Set (α × Finset α)).InjOn Prod.snd := by
      intro w hw z hz hside
      have hwP := (mem_filter.mp hw).2
      have hzP := (mem_filter.mp hz).2
      have hlabel := singleton_label_unique (valid z (mem_filter.mp hz).1)
        (hwP.trans hzP.symm)
      exact Prod.ext hlabel hside
    have hc := Finset.card_le_card_of_injOn
      (s := F) (t := {v.2,univ \ insert v.1 v.2}) Prod.snd maps inj
    have ht : ({v.2,univ \ insert v.1 v.2} : Finset (Finset α)).card ≤ 2 := by
      by_cases h : v.2 = univ \ insert v.1 v.2 <;> simp [h]
    exact le_trans hc ht
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    change F.card ≤ 2
    rw [he]
    simp

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite sum version of the elementary fact that only a newly displayed
split can save one step on a binary score-two character. -/
theorem binary_loss_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    -((missing S U).card : ℤ) ≤ binaryDifference p := by
  have hpoint : ∀ A ∈ p.B,
      -(if A ∈ missing S U then (1 : ℤ) else 0) ≤ (p.binaryScore A : ℤ) - 2 := by
    intro A hA
    have hge := p.binary_ge_one A hA
    by_cases hm : A ∈ missing S U
    · simp only [if_pos hm]
      omega
    · have hne : p.binaryScore A ≠ 1 := by
        intro h
        exact hm (p.binary_one_split A hA h)
      simp only [if_neg hm]
      omega
  have hs := Finset.sum_le_sum hpoint
  have hc : (p.B.filter (fun A => A ∈ missing S U)).card ≤ (missing S U).card :=
    card_le_card (fun A hA => (mem_filter.mp hA).2)
  have hsum : (∑ A ∈ p.B, -(if A ∈ missing S U then (1 : ℤ) else 0)) =
      -((p.B.filter (fun A => A ∈ missing S U)).card : ℤ) := by
    rw [Finset.sum_neg_distrib]
    simp
  rw [hsum] at hs
  dsimp [binaryDifference]
  omega

/-- At least half as many positive ternary partitions as oriented singleton
witnesses. The fiber hypothesis is the unique-singleton/orientation bridge. -/
theorem ternary_gain_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    ((witnesses U S).card : ℤ) ≤ 2 * ternaryDifference p := by
  let positive := p.C.filter (fun P => 3 ≤ p.ternaryScore P)
  have hcard : (witnesses U S).card ≤ 2 * positive.card := by
    have h := Finset.card_mul_le_card_mul
      (s := witnesses U S) (t := positive) (m := 1) (n := 2)
      (fun w P => p.witnessMap w = P)
      (fun w hw => by
        apply Finset.card_pos.mpr
        refine ⟨p.witnessMap w, mem_filter.mpr ⟨?_,rfl⟩⟩
        exact mem_filter.mpr ⟨p.witness_mem w hw,p.witness_gain w hw⟩)
      (fun P hP => by
        simpa only [Finset.bipartiteBelow] using p.witness_fiber P (mem_filter.mp hP).1)
    simpa [Nat.mul_comm] using h
  have hpoint : ∀ P ∈ p.C,
      (if 3 ≤ p.ternaryScore P then (1 : ℤ) else 0) ≤ (p.ternaryScore P : ℤ) - 2 := by
    intro P hP
    have hge := p.ternary_ge_two P hP
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hpoint
  have he : (∑ P ∈ p.C, if 3 ≤ p.ternaryScore P then (1 : ℤ) else 0) =
      (positive.card : ℤ) := by simp [positive]
  rw [he] at hs
  dsimp [ternaryDifference]
  omega

theorem ternary_difference_nonnegative {S U : SplitSystem α} {γ : Type*}
    [DecidableEq γ] (p : ScoreInterface S U γ) : 0 ≤ ternaryDifference p := by
  apply Finset.sum_nonneg
  intro P hP
  have h := p.ternary_ge_two P hP
  omega

/-- Explicit quantitative result, in oriented counts. No optimized tree score
or global score inequality is supplied as a premise. -/
theorem score_gap_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r) :
    (r.choose 2 : ℤ) *
      (((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card) ≤
      labelledDifference p r := by
  have hb := binary_loss_bound p
  have ht := ternary_gain_bound p
  have hc : 0 ≤ (r.choose 2 : ℤ) := by positivity
  have hm : 0 ≤ (r : ℤ) - 2 := by omega
  unfold labelledDifference
  apply mul_le_mul_of_nonneg_left _ hc
  have ht' := mul_le_mul_of_nonneg_left ht hm
  nlinarith

/-- The complete parsimony score-interface consequence in the unrestricted
n>=6 range. The interface is explicit and uses only classical local facts. -/
theorem multistate_unique_six {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 6 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  have hw := witnesses_strictly_more S U hS hn hi hd hdeck
  have hb := score_gap_bound p r hr
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hwz : ((missing S U).card : ℤ) < (witnesses U S).card := by exact_mod_cast hw
  have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have hnz : 0 ≤ ((witnesses U S).card : ℤ) := by positivity
  have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card := by
    have hh := mul_le_mul_of_nonneg_right hrz (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hinside) hb

/-- DNA and every alphabet of at least four states need only n>=5; this is
already forced by the general incidence count, with no finite base case. -/
theorem multistate_unique_four_states {S U : SplitSystem α} {γ : Type*}
    [DecidableEq γ] (p : ScoreInterface S U γ) (r : ℕ) (hr : 4 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  have hw := split_deck_lower_bound S U hS hn hi
  rw [witness_card_symmetry S U hdeck] at hw
  have hfac : 2 ≤ Fintype.card α - 3 := by omega
  have hh := Nat.mul_le_mul_left (missing S U).card hfac
  have hdw : (missing S U).card ≤ (witnesses U S).card := by omega
  have hb := score_gap_bound p r (by omega)
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hrz : (2 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have hdwz : ((missing S U).card : ℤ) ≤ (witnesses U S).card := by exact_mod_cast hdw
  have hdz : (0 : ℤ) < (missing S U).card := by exact_mod_cast hd
  have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card := by
    have hh := mul_le_mul_of_nonneg_right hrz (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hinside) hb

open Finset

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- A binary five-taxon tree consists of two disjoint cherries and the
remaining leaf. This is the complete finite primitive split representation. -/


/-- All fifteen five-taxon trees are retained, not just one tree shape. -/
theorem five_tree_count : fiveCherries.card = 15 := by decide

/-- The finite strengthening is in oriented counts, exactly like the general
incidence theorem. It contains all 225 ordered pairs, including equal trees. -/
theorem five_witness_certificate :
    ∀ P ∈ fiveCherries, ∀ Q ∈ fiveCherries,
      2 * (missing (fiveSystem P) (fiveSystem Q)).card ≤
        (witnesses (fiveSystem Q) (fiveSystem P)).card := by decide

theorem five_split_and_deck_counts :
    ∀ P ∈ fiveCherries,
      (fiveSystem P).card = 14 ∧ (deck (fiveSystem P)).card = 60 := by decide

/-- The last ternary base case, with every interface premise explicit. -/
theorem multistate_unique_five {γ : Type*} [DecidableEq γ]
    (P Q : Finset (Finset (Fin 5))) (hP : P ∈ fiveCherries) (hQ : Q ∈ fiveCherries)
    (p : ScoreInterface (fiveSystem P) (fiveSystem Q) γ)
    (hd : 0 < (missing (fiveSystem P) (fiveSystem Q)).card)
    (r : ℕ) (hr : 3 ≤ r) : 0 < labelledDifference p r := by
  have hw := five_witness_certificate P hP Q hQ
  have hb := score_gap_bound p r hr
  have hc : 0 < (r.choose 2 : ℤ) := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
  have hwz : 2 * ((missing (fiveSystem P) (fiveSystem Q)).card : ℤ) ≤
      (witnesses (fiveSystem Q) (fiveSystem P)).card := by exact_mod_cast hw
  have hdz : (0 : ℤ) < (missing (fiveSystem P) (fiveSystem Q)).card := by exact_mod_cast hd
  have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
  have wn : (0 : ℤ) ≤ (witnesses (fiveSystem Q) (fiveSystem P)).card := by positivity
  have hp : 0 < ((r : ℤ) - 2) *
      (witnesses (fiveSystem Q) (fiveSystem P)).card -
      (missing (fiveSystem P) (fiveSystem Q)).card := by
    have hh := mul_le_mul_of_nonneg_right hrz wn
    nlinarith
  exact lt_of_lt_of_le (mul_pos hc hp) hb

/- The four-taxon obstruction is evaluated by the concrete Fitch recursion,
   not supplied as a score interface. -/





theorem quartet_pattern_certificate :
    (∀ f ∈ quartetBinary, quartetScore 0 f = 2) ∧
    (∀ q : Fin 3, ∀ f ∈ quartetTernary, quartetScore q f = 2) ∧
    (∀ q : Fin 3, q ≠ 0 →
      (∑ f ∈ quartetBinary, ((quartetScore q f : ℤ) - quartetScore 0 f)) = -1) := by
  decide

theorem quartet_exact_gap (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q = -2 * (r.choose 2 : ℤ) := by
  have hb := quartet_pattern_certificate.2.2 q hq
  have ht : (∑ f ∈ quartetTernary,
      ((quartetScore q f : ℤ) - quartetScore 0 f)) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [quartet_pattern_certificate.2.1 q f hf,
      quartet_pattern_certificate.2.1 0 f hf]
    norm_num
  simp only [quartetGap,hb,ht]
  ring

theorem quartet_strict_failure (r : ℕ) (hr : 2 ≤ r) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q < 0 := by
  rw [quartet_exact_gap r q hq]
  have hc : 0 < (r.choose 2 : ℤ) := by exact_mod_cast Nat.choose_pos hr
  nlinarith

theorem quartet_low_score_certificate :
    quartetScore 0 quartetSourceSplit = 1 ∧
    ∀ q : Fin 3, q ≠ 0 → quartetScore q quartetSourceSplit = 2 := by decide

/-- Constants and terminal splits have zero score difference; this adds the
one internal source split and proves the complete at-most-two quartet tie. -/
theorem quartet_at_most_two_tie (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetAtMostTwoGap r q = 0 := by
  unfold quartetAtMostTwoGap
  rw [quartet_exact_gap r q hq,quartet_low_score_certificate.1,
    quartet_low_score_certificate.2 q hq]
  norm_num <;> ring

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The interface uses the actual source-score-two filters and the literal
singleton partition map. Its fiber bound is proved, not a model premise. -/
theorem canonical_interface_exists {S U : SplitSystem α} (s : LocalScores S U) :
    ∃ p : ScoreInterface S U (Finset (Finset α)),
      p.B = sourceBinaryColumns s ∧ p.C = sourceTernaryColumns s ∧
      p.binaryScore = s.targetBinary ∧ p.ternaryScore = s.targetTernary ∧
      p.witnessMap = singletonPartition := by
  refine ⟨{
    B := sourceBinaryColumns s
    C := sourceTernaryColumns s
    binaryScore := s.targetBinary
    ternaryScore := s.targetTernary
    binary_ge_one := ?_
    binary_one_split := ?_
    ternary_ge_two := ?_
    witnessMap := singletonPartition
    witness_mem := ?_
    witness_gain := ?_
    witness_fiber := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · intro A hA
    exact s.binary_nonconstant A (mem_filter.mp hA).2
  · intro A hA hscore
    refine mem_sdiff.mpr ⟨(s.target_binary_one A).mp hscore, ?_⟩
    intro hAS
    have hs := (s.source_binary_one A).mpr hAS
    have ht := (mem_filter.mp hA).2
    omega
  · intro P hP
    exact s.ternary_lower P (mem_filter.mp hP).2
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact (s.source_singleton w (s.valid_witness w hw)).mpr (mem_sdiff.mp hw).1
  · intro w hw
    have hv := s.valid_witness w hw
    have hs := (s.source_singleton w hv).mpr (mem_sdiff.mp hw).1
    have hge := s.ternary_lower (singletonPartition w) hs
    have hne : s.targetTernary (singletonPartition w) ≠ 2 := by
      intro hh
      exact (mem_sdiff.mp hw).2 ((s.target_singleton w hv).mp hh)
    omega
  · intro P hP
    exact singleton_partition_fiber_le_two (witnesses U S) s.valid_witness P

/-- Unified n≥5 representation theorem. The five-taxon premise is the literal
finite certificate after relabelling; all other hypotheses are general. -/
theorem multistate_unique_all {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < labelledDifference p r := by
  by_cases h6 : 6 ≤ Fintype.card α
  · exact multistate_unique_six p r hr hS h6 hi hd hdeck
  · have hw := hfive (by omega)
    have hb := score_gap_bound p r hr
    have hc : 0 < (r.choose 2 : ℤ) := by
      exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ r))
    have hwz : 2 * ((missing S U).card : ℤ) ≤ (witnesses U S).card := by
      exact_mod_cast hw
    have hdz : (0 : ℤ) < (missing S U).card := by exact_mod_cast hd
    have hrz : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
    have hinside : 0 < ((r : ℤ) - 2) * (witnesses U S).card -
        (missing S U).card := by
      have hh := mul_le_mul_of_nonneg_right hrz
        (show (0 : ℤ) ≤ (witnesses U S).card by positivity)
      nlinarith
    exact lt_of_lt_of_le (mul_pos hc hinside) hb

/-- The main finite representation theorem, on the actual score-table filters
and canonical singleton map. Every local representation premise is in s. -/
theorem multistate_recovery_local {S U : SplitSystem α}
    (s : LocalScores S U) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < localLabelledDifference s r := by
  obtain ⟨p,hB,hC,hb,hc,hw⟩ := canonical_interface_exists s
  have hp := multistate_unique_all p r hr hS hn hi hd hdeck hfive
  simpa only [labelledDifference,binaryDifference,ternaryDifference,hB,hC,hb,hc,
    localLabelledDifference] using hp

/-- A constant or source-score-one column, with any nonnegative real weight,
cannot lower the competitor-source score difference. -/
theorem low_score_additions_nonnegative {β : Type*} [DecidableEq β]
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 ≤ weightedExtensionDifference L weight source target := by
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hw i hi)
  have hle : source i ≤ target i := by
    have hsi := hs i hi
    by_cases hzero : source i = 0
    · omega
    · have hone : source i = 1 := by omega
      have hti := ht i hi hone
      omega
  exact sub_nonneg.mpr (by exact_mod_cast hle)

/-- The unified recovery theorem survives any weighted low-score additions.
The assumptions on the added columns are exactly their elementary score facts. -/
theorem multistate_unique_with_additions {S U : SplitSystem α} {γ β : Type*}
    [DecidableEq γ] [DecidableEq β]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card)
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 < (labelledDifference p r : ℝ) +
      weightedExtensionDifference L weight source target := by
  have hp := multistate_unique_all p r hr hS hn hi hd hdeck hfive
  have hp' : (0 : ℝ) < (labelledDifference p r : ℝ) := by exact_mod_cast hp
  have ha := low_score_additions_nonnegative L weight source target hw hs ht
  linarith

end MultistateParsimonyChallenge
