import Mathlib

namespace MultistateParsimonyChallenge

universe u v w

/-!
Oriented split systems: A and its complement represent the two orientations of
one unrooted split.  The erasure deck retains the identity of the deleted taxon.
The score interface supports the finite counting argument. The Multicut modules
construct it from an unrestricted minimum over finite sets of displayed cuts;
the low-score facts are proved rather than assumed in the concrete theorem.
-/

open Finset

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

abbrev SplitSystem (α : Type u) := Finset (Finset α)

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
structure ScoreInterface (S U : SplitSystem α) (γ : Type w) [DecidableEq γ] where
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

def binaryDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ A ∈ p.B, ((p.binaryScore A : ℤ) - 2)

def ternaryDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ P ∈ p.C, ((p.ternaryScore P : ℤ) - 2)

/-- Difference for the alignment containing every labelled r-state score-two
character once. The binary sum uses both orientations, the ternary sum uses
unordered partitions; hence the explicit factor 2 before the ternary term. -/
def labelledDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    (binaryDifference p + 2 * ((r : ℤ) - 2) * ternaryDifference p)

def ValidWitness (w : α × Finset α) : Prop :=
  w.1 ∉ w.2 ∧ 2 ≤ w.2.card ∧ 2 ≤ (univ \ insert w.1 w.2).card


def singletonPartition (w : α × Finset α) : Finset (Finset α) :=
  {{w.1}, w.2, univ \ insert w.1 w.2}

/-- Local score tables, extended by zero on objects that are not characters.
The generic representation theorem takes these low-score fields as premises.
`multicut_local_scores` constructs every field for the exact minimum-cut score. -/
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

def weightedExtensionDifference {β : Type v} [DecidableEq β]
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

/-- Structural conditions on the full oriented edge-split representation. -/
def TerminalComplete (S : SplitSystem α) : Prop :=
  ∀ x : α, ({x} : Finset α) ∈ S ∧ complement {x} ∈ S

def ComplementClosed (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, complement A ∈ S

def ProperSplits (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, A.Nonempty ∧ (complement A).Nonempty

/-- Two taxa are separated by at least one of the selected edge splits. -/
def CutSeparates (C : SplitSystem α) (x y : α) : Prop :=
  ∃ D ∈ C, ¬ (x ∈ D ↔ y ∈ D)

/-- The selected edge splits separate every pair of distinct state blocks. -/
def CutCovers (C : SplitSystem α) (P : Finset (Finset α)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∀ x ∈ A, ∀ y ∈ B, CutSeparates C x y

def IsStatePartition (P : Finset (Finset α)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ x : α, ∃ A ∈ P, x ∈ A)

def ThreeStatePartition (P : Finset (Finset α)) : Prop :=
  IsStatePartition P ∧ P.card = 3

def binaryPartition (A : Finset α) : Finset (Finset α) :=
  {A, complement A}

def FeasibleCutSize (S : SplitSystem α) (P : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ C : SplitSystem α, C ⊆ S ∧ CutCovers C P ∧ C.card = k

/-- Exact minimum edge-multicut score. The default zero is unreachable for
valid state partitions on terminal-complete systems. No score is capped. -/
noncomputable def multicutScore (S : SplitSystem α) (P : Finset (Finset α)) : ℕ := by
  classical
  exact if h : ∃ k, FeasibleCutSize S P k then Nat.find h else 0

noncomputable def binaryMulticutScore (S : SplitSystem α) (A : Finset α) : ℕ :=
  multicutScore S (binaryPartition A)

/-- Invalid ternary partitions receive zero, as in the paper's score table. -/
noncomputable def ternaryMulticutScore (S : SplitSystem α)
    (P : Finset (Finset α)) : ℕ := by
  classical
  exact if ThreeStatePartition P then multicutScore S P else 0

def cutPattern (D E : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ D), decide (x ∈ E))

/-- The complete score-two labelled difference, using exact minimum cuts for
both generating and competing split systems. -/
noncomputable def multicutLabelledDifference (S U : SplitSystem α) (r : ℕ) : ℤ := by
  classical
  exact (r.choose 2 : ℤ) *
    ((∑ A ∈ (univ : Finset (Finset α)).filter (fun A => binaryMulticutScore S A = 2),
        ((binaryMulticutScore U A : ℤ) - 2)) +
      2 * ((r : ℤ) - 2) *
        (∑ P ∈ (univ : Finset (Finset (Finset α))).filter
          (fun P => ternaryMulticutScore S P = 2),
          ((ternaryMulticutScore U P : ℤ) - 2)))

open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

@[simp] theorem erase_toggle (A : Finset α) (x : α) :
    (toggle A x).erase x = A.erase x := by
  by_cases hx : x ∈ A <;> simp [toggle, hx]

/-- An erasure fiber consists of a set without x and the same set with x. -/
theorem erase_fiber (A : Finset α) (x : α) :
    A = A.erase x ∨ A = insert x (A.erase x) := by
  by_cases hx : x ∈ A
  · exact Or.inr (Finset.insert_erase hx).symm
  · exact Or.inl (Finset.erase_eq_of_notMem hx).symm

theorem erase_eq_cases {A B : Finset α} {x : α}
    (h : A.erase x = B.erase x) : B = A ∨ B = toggle A x := by
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
  · left
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x (A.erase x) := by rw [h]
      _ = A := insert_erase hx
  · right
    simpa [toggle, hx, erase_eq_of_notMem hy] using h.symm
  · right
    calc B = insert x (B.erase x) := (insert_erase hy).symm
      _ = insert x A := by rw [← h, erase_eq_of_notMem hx]
      _ = toggle A x := by simp [toggle, hx]
  · left
    simpa [erase_eq_of_notMem hx, erase_eq_of_notMem hy] using h.symm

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
    · rw [erase_eq_of_notMem hx]
      omega
  have h2 : (A.erase x).card ≤ ((A.erase x).erase y).card + 1 := by
    by_cases hy : y ∈ A.erase x
    · have hh := card_erase_add_one hy
      omega
    · rw [erase_eq_of_notMem hy]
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
    simpa [repairs,toggle,hxA] using (mem_filter.mp (mem_filter.mp hx).1).2
  have hyS : A.erase y ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp (mem_filter.mp hy).1).2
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
    simpa [repairs,toggle,hxA] using (mem_filter.mp (mem_filter.mp hx).1).2
  have hyS : insert y A ∈ S := by
    simpa [repairs,toggle,hyA] using (mem_filter.mp (mem_filter.mp hy).1).2
  by_contra hxy
  exact incompatible_inserts hA hC hxA hyA hxy (hS _ hxS _ hyS)

/-- At least five taxa is sharp: a missing quartet split has four repairs. -/
theorem at_most_three_repairs (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : Internal A) (hn : 5 ≤ Fintype.card α) :
    (repairs S A).card ≤ 3 := by
  have hsum : A.card + (complement A).card = Fintype.card α := by
    rw [complement, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have ha := Finset.card_le_univ A
    omega
  have hproper : A ≠ univ := by
    intro h
    simpa [h,complement] using hA.2
  have ha := hA.1
  have hc := hA.2
  have hnon : A.Nonempty := card_pos.mp (by omega)
  have split : ((repairs S A).filter (fun x => x ∈ A)).card +
      ((repairs S A).filter (fun x => x ∉ A)).card = (repairs S A).card := by
    simpa using Finset.card_filter_add_card_filter_not (s := repairs S A)
      (fun x => x ∈ A)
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
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Every oriented split has at most two preimages over an erasure witness. -/
theorem erasure_fiber_card_le_two (M : SplitSystem α) (w : α × Finset α) :
    (M.filter (fun A => A.erase w.1 = w.2)).card ≤ 2 := by
  have sub : M.filter (fun A => A.erase w.1 = w.2) ⊆
      {w.2,insert w.1 w.2} := by
    intro A hA
    have h := (mem_filter.mp hA).2
    rcases erase_fiber A w.1 with hA | hA
    · exact mem_insert.mpr (Or.inl (hA.trans h))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hA.trans (congrArg (insert w.1) h))))
  have hh := card_le_card sub
  have hc : ({w.2,insert w.1 w.2} : Finset (Finset α)).card ≤ 2 := by
    exact card_le_two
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
    rw [card_sdiff, inter_univ, card_univ]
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
    (t := (witnesses S U).filter (fun w : α × Finset α => A.erase w.1 = w.2))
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
variable {α : Type u} [Fintype α] [DecidableEq α]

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
    have maps : ∀ w ∈ F, w.2 ∈ ({v.2, univ \ insert v.1 v.2} : Finset (Finset α)) := by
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
      exact card_le_two
    exact le_trans hc ht
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    change F.card ≤ 2
    rw [he]
    simp

open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- A finite sum version of the elementary fact that only a newly displayed
split can save one step on a binary score-two character. -/
theorem binary_loss_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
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
    simp [Finset.filter_mem_eq_inter]
  rw [hsum] at hs
  dsimp [binaryDifference]
  omega

/-- At least half as many positive ternary partitions as oriented singleton
witnesses. The fiber hypothesis is the unique-singleton/orientation bridge. -/
theorem ternary_gain_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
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

theorem ternary_difference_nonnegative {S U : SplitSystem α} {γ : Type w}
    [DecidableEq γ] (p : ScoreInterface S U γ) : 0 ≤ ternaryDifference p := by
  apply Finset.sum_nonneg
  intro P hP
  have h := p.ternary_ge_two P hP
  omega

/-- Explicit quantitative result, in oriented counts. No optimized tree score
or global score inequality is supplied as a premise. -/
theorem score_gap_bound {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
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
theorem multistate_unique_six {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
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
theorem multistate_unique_four_states {S U : SplitSystem α} {γ : Type w}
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

/-- All fifteen five-taxon trees are retained, not just one tree shape. -/
theorem five_tree_count : fiveCherries.card = 15 := by decide

/-- The finite strengthening is in oriented counts, exactly like the general
incidence theorem. It contains all 225 ordered pairs, including equal trees. -/
theorem five_witness_certificate :
    ∀ P ∈ fiveCherries, ∀ Q ∈ fiveCherries,
      2 * (missing (fiveSystem P) (fiveSystem Q)).card ≤
        (witnesses (fiveSystem Q) (fiveSystem P)).card := by
  intro P hP Q hQ
  fin_cases hP <;> fin_cases hQ <;> decide +kernel

theorem five_split_and_deck_counts :
    ∀ P ∈ fiveCherries,
      (fiveSystem P).card = 14 ∧ (deck (fiveSystem P)).card = 60 := by
  intro P hP
  fin_cases hP <;> decide +kernel

/-- The last ternary base case, with every interface premise explicit. -/
theorem multistate_unique_five {γ : Type w} [DecidableEq γ]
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
variable {α : Type u} [Fintype α] [DecidableEq α]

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
theorem multistate_unique_all {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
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
theorem low_score_additions_nonnegative {β : Type v} [DecidableEq β]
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

/-- Any positive integer score gap survives the stated weighted low-score
additions. This is the exact abstract statement of the paper's Corollary 5.2. -/
theorem positive_gap_with_additions {β : Type v} [DecidableEq β]
    (D : ℤ) (hD : 0 < D)
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 < (D : ℝ) + weightedExtensionDifference L weight source target := by
  have hp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have ha := low_score_additions_nonnegative L weight source target hw hs ht
  linarith

/-- The unified recovery theorem survives any weighted low-score additions.
The assumptions on the added columns are exactly their elementary score facts. -/
theorem multistate_unique_with_additions {S U : SplitSystem α} {γ : Type w} {β : Type v}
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

open Finset

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Complementation on the fixed taxon universe is an involution. -/
theorem complement_involutive (A : Finset α) :
    complement (complement A) = A := by
  ext x
  simp [complement]

/-- The complement inside the universe with one taxon deleted is also an involution. -/
theorem relative_complement_involutive (x : α) (A : Finset α) (hx : x ∉ A) :
    univ \ insert x (univ \ insert x A) = A := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [hx]
  · simp [hy]

/-- Empty and singleton sides, and their relative complements, occur in the
deletion deck of every system containing all oriented terminal splits. -/
theorem terminal_small_deck (U : SplitSystem α)
    (hU : ∀ x : α, ({x} : Finset α) ∈ U ∧ complement {x} ∈ U)
    (x : α) (A : Finset α) (hx : x ∉ A) (hcard : A.card ≤ 1) :
    (x,A) ∈ deck U ∧ (x,univ \ insert x A) ∈ deck U := by
  by_cases hzero : A.card = 0
  · have hA : A = ∅ := card_eq_zero.mp hzero
    subst A
    constructor
    · apply (mem_deck_iff U x ∅).mpr
      exact ⟨{x},(hU x).1,by simp⟩
    · apply (mem_deck_iff U x (univ \ insert x ∅)).mpr
      refine ⟨complement {x},(hU x).2,?_⟩
      ext y
      simp [complement]
  · obtain ⟨y,hA⟩ := card_eq_one.mp (by omega : A.card = 1)
    subst A
    have hxy : x ≠ y := by simpa using hx
    constructor
    · apply (mem_deck_iff U x {y}).mpr
      exact ⟨{y},(hU y).1,by simp [hxy]⟩
    · apply (mem_deck_iff U x (univ \ insert x {y})).mpr
      refine ⟨complement {y},(hU y).2,?_⟩
      ext z
      simp [complement] <;> tauto

/-- No missing deletion key is empty, full, terminal, or coterminal.  This
discharges the validity premise used by the singleton-partition construction. -/
theorem missing_deck_valid (S U : SplitSystem α)
    (hU : ∀ x : α, ({x} : Finset α) ∈ U ∧ complement {x} ∈ U) :
    ∀ w ∈ witnesses U S, ValidWitness w := by
  rintro ⟨x,A⟩ hw
  have hs : (x,A) ∈ deck S := (mem_sdiff.mp hw).1
  have hu : (x,A) ∉ deck U := (mem_sdiff.mp hw).2
  obtain ⟨B,hB,hBA⟩ := (mem_deck_iff S x A).mp hs
  have hx : x ∉ A := by rw [← hBA]; simp
  refine ⟨hx,?_,?_⟩
  · change 2 ≤ A.card
    by_contra hn
    have hc : A.card ≤ 1 := by omega
    exact hu (terminal_small_deck U hU x A hx hc).1
  · change 2 ≤ (univ \ insert x A).card
    by_contra hn
    have hc : (univ \ insert x A).card ≤ 1 := by omega
    have hx' : x ∉ (univ \ insert x A : Finset α) := by simp
    have hm := (terminal_small_deck U hU x (univ \ insert x A) hx' hc).2
    rw [relative_complement_involutive x A hx] at hm
    exact hu hm

/-- With all terminal splits present, every proper nonempty missing side is
internal. No tree-specific rank or compatibility premise is needed. -/
theorem missing_internal_of_terminals (S U : SplitSystem α)
    (hS : ∀ x : α, ({x} : Finset α) ∈ S ∧ complement {x} ∈ S)
    (hU : ∀ A ∈ U, A.Nonempty ∧ A ≠ univ) :
    ∀ A ∈ missing S U, Internal A := by
  intro A hA
  have hAU : A ∈ U := (mem_sdiff.mp hA).1
  have hAS : A ∉ S := (mem_sdiff.mp hA).2
  obtain ⟨hne,hproper⟩ := hU A hAU
  constructor
  · by_contra hn
    have hp : 0 < A.card := card_pos.mpr hne
    obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : A.card = 1)
    exact hAS (hx.symm ▸ (hS x).1)
  · by_contra hn
    have hp : 0 < (complement A).card := by
      apply card_pos.mpr
      by_contra hempty
      have hc : complement A = ∅ := not_nonempty_iff_eq_empty.mp hempty
      apply hproper
      ext x
      have hxc : x ∉ complement A := by rw [hc]; simp
      simpa [complement] using hxc
    obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : (complement A).card = 1)
    have hback : A = complement {x} := by
      rw [← hx,complement_involutive]
    exact hAS (hback.symm ▸ (hS x).2)

/-- Distinct equal-rank split systems have a genuinely missing side. -/
theorem missing_positive_of_equal_rank (S U : SplitSystem α)
    (hrank : S.card = U.card) (hne : S ≠ U) :
    0 < (missing S U).card := by
  by_contra hp
  have hz : missing S U = ∅ := card_eq_zero.mp (by omega)
  have hsub : U ⊆ S := by
    intro A hA
    by_contra hAS
    have hm : A ∈ missing S U := mem_sdiff.mpr ⟨hA,hAS⟩
    rw [hz] at hm
    simp at hm
  have heq : U = S := eq_of_subset_of_card_le hsub (by omega)
  exact hne heq.symm

open Finset

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Relabelling commutes with deletion of a named taxon. -/
theorem relabel_side_erase (e : α ≃ β) (A : Finset α) (x : α) :
    Equiv.finsetCongr e (A.erase x) =
      (Equiv.finsetCongr e A).erase (e x) := by
  exact Finset.map_erase e.toEmbedding A x

/-- Membership in the labelled deletion deck is invariant under bijective
taxon relabelling. The deleted taxon's identity is transported as well. -/
theorem relabel_deck_member (e : α ≃ β) (S : SplitSystem α)
    (x : α) (A : Finset α) :
    (e x, Equiv.finsetCongr e A) ∈
        deck (Equiv.finsetCongr (Equiv.finsetCongr e) S) ↔
      (x,A) ∈ deck S := by
  rw [mem_deck_iff,mem_deck_iff]
  constructor
  · rintro ⟨B,hB,hBA⟩
    refine ⟨(Equiv.finsetCongr e).symm B,?_,?_⟩
    · simpa only [Equiv.finsetCongr_apply,Finset.mem_map_equiv] using hB
    · apply (Equiv.finsetCongr e).injective
      simpa only [relabel_side_erase,Equiv.apply_symm_apply] using hBA
  · rintro ⟨B,hB,hBA⟩
    refine ⟨Equiv.finsetCongr e B,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨B, hB, rfl⟩
    · rw [← relabel_side_erase,hBA]

/-- The entire deletion deck is carried by the product of the taxon and
side-set equivalences; this is an equality of finite sets, not just counts. -/
theorem relabel_deck (e : α ≃ β) (S : SplitSystem α) :
    deck (Equiv.finsetCongr (Equiv.finsetCongr e) S) =
      (deck S).map (Equiv.prodCongr e (Equiv.finsetCongr e)).toEmbedding := by
  ext w
  rcases w with ⟨y,B⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
  rw [relabel_deck_member]
  change (x,A) ∈ deck S ↔
    (Equiv.prodCongr e (Equiv.finsetCongr e)) (x,A) ∈
      (deck S).map (Equiv.prodCongr e (Equiv.finsetCongr e)).toEmbedding
  exact (Finset.mem_map' _).symm

/-- Missing oriented split counts are unchanged by taxon relabelling. -/
theorem relabel_missing_card (e : α ≃ β) (S U : SplitSystem α) :
    (missing (Equiv.finsetCongr (Equiv.finsetCongr e) S)
      (Equiv.finsetCongr (Equiv.finsetCongr e) U)).card =
        (missing S U).card := by
  simp only [missing,Equiv.finsetCongr_apply,← Finset.map_sdiff,Finset.card_map]

/-- Missing deletion-key counts are unchanged by taxon relabelling. -/
theorem relabel_witness_card (e : α ≃ β) (S U : SplitSystem α) :
    (witnesses (Equiv.finsetCongr (Equiv.finsetCongr e) S)
      (Equiv.finsetCongr (Equiv.finsetCongr e) U)).card =
        (witnesses S U).card := by
  rw [witnesses,relabel_deck,relabel_deck,← Finset.map_sdiff,Finset.card_map]
  rfl

/-- The complete five-taxon certificate applies to any taxon type with a
chosen bijection to `Fin 5`. The representation equalities are explicit. -/
theorem five_witness_certificate_relabel (e : α ≃ Fin 5)
    (S U : SplitSystem α) (P Q : Finset (Finset (Fin 5)))
    (hP : P ∈ fiveCherries) (hQ : Q ∈ fiveCherries)
    (hS : Equiv.finsetCongr (Equiv.finsetCongr e) S = fiveSystem P)
    (hU : Equiv.finsetCongr (Equiv.finsetCongr e) U = fiveSystem Q) :
    2 * (missing S U).card ≤ (witnesses U S).card := by
  have h := five_witness_certificate P hP Q hQ
  rw [← hS,← hU,relabel_missing_card,relabel_witness_card] at h
  exact h

open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem cut_separates_symm {C : SplitSystem α} {x y : α}
    (h : CutSeparates C x y) : CutSeparates C y x := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,fun he => hd he.symm⟩

theorem cut_separates_ne {C : SplitSystem α} {x y : α}
    (h : CutSeparates C x y) : x ≠ y := by
  intro he
  subst y
  obtain ⟨D,hD,hd⟩ := h
  exact hd Iff.rfl

theorem cut_separates_mono {C D : SplitSystem α} (hCD : C ⊆ D) {x y : α}
    (h : CutSeparates C x y) : CutSeparates D x y := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hCD hA,ha⟩

theorem binary_cut_covers_iff (C : SplitSystem α) (A : Finset α) :
    CutCovers C (binaryPartition A) ↔
      ∀ x ∈ A, ∀ y ∉ A, CutSeparates C x y := by
  constructor
  · intro h x hx y hy
    have hne : A ≠ complement A := by
      intro he
      have hc : x ∈ complement A := he ▸ hx
      exact (mem_sdiff.mp hc).2 hx
    exact h A (by simp [binaryPartition]) (complement A)
      (by simp [binaryPartition]) hne x hx y (by simp [complement,hy])
  · intro h B hB D hD hBD x hx y hy
    simp only [binaryPartition,mem_insert,mem_singleton] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl
    · exact False.elim (hBD rfl)
    · exact h x hx y (mem_sdiff.mp hy).2
    · exact cut_separates_symm (h y hy x (mem_sdiff.mp hx).2)
    · exact False.elim (hBD rfl)

theorem binary_cut_feasible (S : SplitSystem α) (hS : TerminalComplete S)
    (A : Finset α) : ∃ k, FeasibleCutSize S (binaryPartition A) k := by
  refine ⟨S.card,S,subset_rfl,?_,rfl⟩
  apply (binary_cut_covers_iff S A).mpr
  intro x hx y hy
  have hxy : x ≠ y := by intro he; subst y; exact hy hx
  exact ⟨{x},(hS x).1,by simp [hxy,Ne.symm hxy]⟩

theorem partition_cut_feasible (S : SplitSystem α) (hS : TerminalComplete S)
    (P : Finset (Finset α)) (hP : IsStatePartition P) :
    ∃ k, FeasibleCutSize S P k := by
  refine ⟨S.card,S,subset_rfl,?_,rfl⟩
  intro A hA B hB hAB x hx y hy
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (Finset.disjoint_left.mp (hP.2.1 A hA B hB hAB)) hx hy
  exact ⟨{x},(hS x).1,by simp [hxy,Ne.symm hxy]⟩

/-- The minimum is attained by a literal finite set of displayed splits. -/
theorem multicut_minimizer (S : SplitSystem α) (P : Finset (Finset α))
    (h : ∃ k, FeasibleCutSize S P k) :
    ∃ C : SplitSystem α, C ⊆ S ∧ CutCovers C P ∧ C.card = multicutScore S P := by
  classical
  simpa only [multicutScore,dif_pos h] using (show ∃ C ⊆ S, CutCovers C P ∧ C.card = Nat.find h from Nat.find_spec h)

theorem multicut_le_card {S C : SplitSystem α} {P : Finset (Finset α)}
    (hCS : C ⊆ S) (hC : CutCovers C P) : multicutScore S P ≤ C.card := by
  classical
  have h : ∃ k, FeasibleCutSize S P k := ⟨C.card,C,hCS,hC,rfl⟩
  unfold multicutScore
  rw [dif_pos h]
  exact Nat.find_min' h ⟨C,hCS,hC,rfl⟩

theorem multicut_eq_zero_of_empty_cover {S : SplitSystem α}
    {P : Finset (Finset α)} (h : CutCovers ∅ P) : multicutScore S P = 0 := by
  have hh := multicut_le_card (S := S) (C := ∅) (empty_subset S) h
  simpa using hh

theorem binary_multicut_empty (S : SplitSystem α) : binaryMulticutScore S ∅ = 0 := by
  apply multicut_eq_zero_of_empty_cover
  apply (binary_cut_covers_iff ∅ ∅).mpr
  simp

theorem binary_multicut_univ (S : SplitSystem α) : binaryMulticutScore S univ = 0 := by
  apply multicut_eq_zero_of_empty_cover
  apply (binary_cut_covers_iff ∅ univ).mpr
  simp

theorem binary_multicut_proper {S : SplitSystem α} {A : Finset α}
    (h : binaryMulticutScore S A ≠ 0) :
    A.Nonempty ∧ (complement A).Nonempty := by
  constructor
  · by_contra hn
    have he : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst A
    exact h (binary_multicut_empty S)
  · by_contra hn
    have he : complement A = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hA : A = univ := by
      ext x
      constructor
      · intro hx; exact mem_univ x
      · intro hx
        by_contra hxa
        have hxc : x ∈ complement A := by simp [complement,hxa]
        rw [he] at hxc
        simp at hxc
    subst A
    exact h (binary_multicut_univ S)

theorem binary_multicut_positive (S : SplitSystem α) (hS : TerminalComplete S)
    (A : Finset α) (hA : A.Nonempty) (hAc : (complement A).Nonempty) :
    0 < binaryMulticutScore S A := by
  by_contra hn
  have hz : binaryMulticutScore S A = 0 := by omega
  obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S (binaryPartition A)
    (binary_cut_feasible S hS A)
  have he : C = ∅ := card_eq_zero.mp (hcard.trans hz)
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hAc
  have hxy := (binary_cut_covers_iff C A).mp hC x hx y (mem_sdiff.mp hy).2
  simp [he,CutSeparates] at hxy

/-- A single displayed cut separates a nonconstant binary character exactly
when its side is the character side or its complement. -/
theorem one_cut_binary {A D : Finset α} (hA : A.Nonempty)
    (hAc : (complement A).Nonempty)
    (h : CutCovers {D} (binaryPartition A)) : A = D ∨ A = complement D := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hAc
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hcover := (binary_cut_covers_iff {D} A).mp h
  have hab := hcover a ha b hbA
  simp only [CutSeparates,mem_singleton,exists_eq_left] at hab
  by_cases haD : a ∈ D
  · have hbD : b ∉ D := by simpa [haD] using hab
    left
    ext y
    constructor
    · intro hyA
      have hyb := hcover y hyA b hbA
      simpa [CutSeparates,hbD] using hyb
    · intro hyD
      by_contra hyA
      have hay := hcover a ha y hyA
      simpa [CutSeparates,haD,hyD] using hay
  · have hbD : b ∈ D := by simpa [haD] using hab
    right
    ext y
    simp only [complement,mem_sdiff,mem_univ,true_and]
    constructor
    · intro hyA
      have hyb := hcover y hyA b hbA
      simpa [CutSeparates,hbD] using hyb
    · intro hyD
      by_contra hyA
      have hay := hcover a ha y hyA
      simpa [CutSeparates,haD,hyD] using hay

/-- The classical binary score-one split criterion is derived from the exact
minimum, rather than imposed on a score table. -/
theorem binary_multicut_one_iff (S : SplitSystem α)
    (hS : TerminalComplete S) (hc : ComplementClosed S) (hp : ProperSplits S)
    (A : Finset α) : binaryMulticutScore S A = 1 ↔ A ∈ S := by
  constructor
  · intro h1
    have hproper := binary_multicut_proper (S := S) (A := A) (by omega)
    obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S (binaryPartition A)
      (binary_cut_feasible S hS A)
    obtain ⟨D,hD⟩ := card_eq_one.mp (hcard.trans h1)
    subst C
    have hDS : D ∈ S := hCS (by simp)
    rcases one_cut_binary hproper.1 hproper.2 hC with he | he
    · exact he.symm ▸ hDS
    · exact he.symm ▸ hc D hDS
  · intro hAS
    have hpos := binary_multicut_positive S hS A (hp A hAS).1 (hp A hAS).2
    have hcover : CutCovers {A} (binaryPartition A) := by
      apply (binary_cut_covers_iff {A} A).mpr
      intro x hx y hy
      exact ⟨A,by simp,by simp [hx,hy]⟩
    have hle := multicut_le_card (S := S)
      (C := {A}) (singleton_subset_iff.mpr hAS) hcover
    change multicutScore S (binaryPartition A) = 1
    change 0 < multicutScore S (binaryPartition A) at hpos
    simp only [card_singleton] at hle
    omega

/-- A source score-two binary column cannot be constant on any competitor. -/
theorem binary_multicut_lower_transfer (S U : SplitSystem α)
    (hU : TerminalComplete U) (A : Finset α)
    (hA : binaryMulticutScore S A = 2) : 1 ≤ binaryMulticutScore U A := by
  have hp := binary_multicut_proper (S := S) (A := A) (by omega)
  exact binary_multicut_positive U hU A hp.1 hp.2

/-- Three nonempty disjoint state classes cannot be separated by zero or one
binary cut. This does not require compatibility of the available split set. -/
theorem three_blocks_need_two_cuts (P : Finset (Finset α))
    (hP : ThreeStatePartition P) (C : SplitSystem α) (hC : CutCovers C P) :
    2 ≤ C.card := by
  obtain ⟨A,B,D,hAB,hAD,hBD,hset⟩ := card_eq_three.mp hP.2
  have hA : A ∈ P := by rw [hset]; simp
  have hB : B ∈ P := by rw [hset]; simp
  have hD : D ∈ P := by rw [hset]; simp
  obtain ⟨a,ha⟩ := hP.1.1 A hA
  obtain ⟨b,hb⟩ := hP.1.1 B hB
  obtain ⟨d,hd⟩ := hP.1.1 D hD
  have hab := hC A hA B hB hAB a ha b hb
  have had := hC A hA D hD hAD a ha d hd
  have hbd := hC B hB D hD hBD b hb d hd
  by_contra hn
  by_cases hz : C.card = 0
  · have he : C = ∅ := card_eq_zero.mp hz
    simp [he,CutSeparates] at hab
  · obtain ⟨E,hE⟩ := card_eq_one.mp (by omega : C.card = 1)
    simp [hE,CutSeparates] at hab had hbd
    tauto

theorem ternary_multicut_lower (S : SplitSystem α) (hS : TerminalComplete S)
    (P : Finset (Finset α)) (hP : ThreeStatePartition P) :
    2 ≤ multicutScore S P := by
  obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S P
    (partition_cut_feasible S hS P hP.1)
  rw [← hcard]
  exact three_blocks_need_two_cuts P hP C hC

theorem ternary_multicut_lower_transfer (S U : SplitSystem α)
    (hU : TerminalComplete U) (P : Finset (Finset α))
    (hP : ternaryMulticutScore S P = 2) : 2 ≤ ternaryMulticutScore U P := by
  classical
  by_cases ht : ThreeStatePartition P
  · simpa only [ternaryMulticutScore,if_pos ht] using ternary_multicut_lower U hU P ht
  · simp [ternaryMulticutScore,ht] at hP

open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem singleton_blocks_distinct (w : α × Finset α) (hw : ValidWitness w) :
    ({w.1} : Finset α) ≠ w.2 ∧
      ({w.1} : Finset α) ≠ univ \ insert w.1 w.2 ∧
      w.2 ≠ univ \ insert w.1 w.2 := by
  refine ⟨?_,?_,?_⟩
  · intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton] at hc
    have hsize := hw.2.1
    omega
  · intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton] at hc
    have hsize := hw.2.2
    omega
  · intro he
    have hpos : 0 < w.2.card := by have hh := hw.2.1; omega
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    have hb : a ∈ univ \ insert w.1 w.2 := he ▸ ha
    exact (mem_sdiff.mp hb).2 (mem_insert_of_mem ha)

theorem singleton_three_partition (w : α × Finset α) (hw : ValidWitness w) :
    ThreeStatePartition (singletonPartition w) := by
  have hd := singleton_blocks_distinct w hw
  have hA : w.2.Nonempty := card_pos.mp (by have hh := hw.2.1; omega)
  have hB : (univ \ insert w.1 w.2 : Finset α).Nonempty :=
    card_pos.mp (by have hh := hw.2.2; omega)
  have hSA : Disjoint ({w.1} : Finset α) w.2 := by
    apply disjoint_left.mpr
    intro x hx hxA
    have he : x = w.1 := mem_singleton.mp hx
    subst x
    exact hw.1 hxA
  have hSB : Disjoint ({w.1} : Finset α) (univ \ insert w.1 w.2) := by
    apply disjoint_left.mpr
    intro x hx hxB
    have he : x = w.1 := mem_singleton.mp hx
    subst x
    exact (mem_sdiff.mp hxB).2 (mem_insert_self _ _)
  have hAB : Disjoint w.2 (univ \ insert w.1 w.2) := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact (mem_sdiff.mp hxB).2 (mem_insert_of_mem hxA)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro A hmem
    simp only [singletonPartition,mem_insert,mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact singleton_nonempty _
    · exact hA
    · exact hB
  · intro A hmemA B hmemB hne
    simp only [singletonPartition,mem_insert,mem_singleton] at hmemA hmemB
    rcases hmemA with rfl | rfl | rfl <;>
      rcases hmemB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact hSA
    · exact hSB
    · exact hSA.symm
    · exact False.elim (hne rfl)
    · exact hAB
    · exact hSB.symm
    · exact hAB.symm
    · exact False.elim (hne rfl)
  · intro x
    by_cases he : x = w.1
    · exact ⟨{w.1},by simp [singletonPartition],by simp [he]⟩
    · by_cases hx : x ∈ w.2
      · exact ⟨w.2,by simp [singletonPartition],hx⟩
      · exact ⟨univ \ insert w.1 w.2,by simp [singletonPartition],by simp [he,hx]⟩
  · simp [singletonPartition,hd.1,hd.2.1,hd.2.2]

theorem singleton_cut_cover (C : SplitSystem α) (w : α × Finset α)
    (hA : ∀ a ∈ w.2, CutSeparates C w.1 a)
    (hB : ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C w.1 b)
    (hAB : ∀ a ∈ w.2, ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C a b) :
    CutCovers C (singletonPartition w) := by
  intro A hmemA B hmemB hne a ha b hb
  simp only [singletonPartition,mem_insert,mem_singleton] at hmemA hmemB
  rcases hmemA with rfl | rfl | rfl <;>
    rcases hmemB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have he : a = w.1 := mem_singleton.mp ha
    subst a
    exact hA b hb
  · have he : a = w.1 := mem_singleton.mp ha
    subst a
    exact hB b hb
  · have he : b = w.1 := mem_singleton.mp hb
    subst b
    exact cut_separates_symm (hA a ha)
  · exact False.elim (hne rfl)
  · exact hAB a ha b hb
  · have he : b = w.1 := mem_singleton.mp hb
    subst b
    exact cut_separates_symm (hB a ha)
  · exact cut_separates_symm (hAB b hb a ha)
  · exact False.elim (hne rfl)

theorem singleton_cover_relations {C : SplitSystem α} {w : α × Finset α}
    (hw : ValidWitness w) (h : CutCovers C (singletonPartition w)) :
    (∀ a ∈ w.2, CutSeparates C w.1 a) ∧
    (∀ b ∈ univ \ insert w.1 w.2, CutSeparates C w.1 b) ∧
    (∀ a ∈ w.2, ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C a b) := by
  have hd := singleton_blocks_distinct w hw
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact h {w.1} (by simp [singletonPartition]) w.2
      (by simp [singletonPartition]) hd.1 w.1 (by simp) a ha
  · intro b hb
    exact h {w.1} (by simp [singletonPartition]) (univ \ insert w.1 w.2)
      (by simp [singletonPartition]) hd.2.1 w.1 (by simp) b hb
  · intro a ha b hb
    exact h w.2 (by simp [singletonPartition]) (univ \ insert w.1 w.2)
      (by simp [singletonPartition]) hd.2.2 a ha b hb

theorem cut_separates_pair_iff (D E : Finset α) (x y : α) :
    CutSeparates {D,E} x y ↔ cutPattern D E x ≠ cutPattern D E y := by
  have h : CutSeparates {D,E} x y ↔
      ¬ (x ∈ D ↔ y ∈ D) ∨ ¬ (x ∈ E ↔ y ∈ E) := by simp [CutSeparates]
  rw [h]
  simp only [cutPattern, ne_eq, Prod.mk.injEq, decide_eq_decide]
  tauto

/-- Compatible cuts leave at least one of their four Boolean cells empty. -/
theorem compatible_pattern_missing (D E : Finset α) (h : Compatible D E) :
    ∃ m : Bool × Bool, ∀ x : α, cutPattern D E x ≠ m := by
  rcases h with h | h | h | h
  · refine ⟨(true,false),?_⟩
    intro x he
    have hxD : x ∈ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∉ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact hxE (h hxD)
  · refine ⟨(false,true),?_⟩
    intro x he
    have hxD : x ∉ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∈ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact hxD (h hxE)
  · refine ⟨(true,true),?_⟩
    intro x he
    have hxD : x ∈ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∈ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact (disjoint_left.mp h) hxD hxE
  · refine ⟨(false,false),?_⟩
    intro x he
    have hxD : x ∉ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∉ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    have hx : x ∈ D ∪ E := h.symm ▸ mem_univ x
    rcases mem_union.mp hx with hx | hx
    · exact hxD hx
    · exact hxE hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A finite four-cell fact. Three distinct occupied cells determine every
further cell that avoids two of them and the absent cell. -/
private theorem four_pattern_unique :
    ∀ p q r s m : Bool × Bool,
      p ≠ q → p ≠ r → q ≠ r → s ≠ p → s ≠ r →
      p ≠ m → q ≠ m → r ≠ m → s ≠ m → s = q := by
  intro p q r s m hpq hpr hqr hsp hsr hpm hqm hrm hsm
  let cells : Finset (Bool × Bool) := {p, q, r, m}
  have hc : cells.card = 4 := by
    dsimp [cells]
    rw [card_insert_of_notMem (by simp [hpq, hpr, hpm]),
      card_insert_of_notMem (by simp [hqr, hqm]),
      card_insert_of_notMem (by simp [hrm])]
    rfl
  have hfull : cells = univ := Finset.eq_of_subset_of_card_le (subset_univ _) (by
    rw [hc, card_univ]
    norm_num [Fintype.card_prod])
  have hs : s ∈ cells := hfull.symm ▸ mem_univ s
  simpa [cells, hsp, hsr, hsm] using hs

/-- With exactly two compatible selected cuts and three observed states,
every state class occupies one Boolean cell. This is the low-score convexity
step; it is proved from literal cut coverage, not assumed. -/
theorem singleton_pattern_constant (D E : Finset α) (hc : Compatible D E)
    (w : α × Finset α) (hw : ValidWitness w)
    (hcover : CutCovers {D,E} (singletonPartition w))
    (a : α) (ha : a ∈ w.2) (b : α) (hb : b ∈ univ \ insert w.1 w.2) :
    (∀ y ∈ w.2, cutPattern D E y = cutPattern D E a) ∧
    (∀ y ∈ univ \ insert w.1 w.2, cutPattern D E y = cutPattern D E b) := by
  have hs := singleton_cover_relations hw hcover
  obtain ⟨m,hm⟩ := compatible_pattern_missing D E hc
  have hxa := (cut_separates_pair_iff D E w.1 a).mp (hs.1 a ha)
  have hxb := (cut_separates_pair_iff D E w.1 b).mp (hs.2.1 b hb)
  have hab := (cut_separates_pair_iff D E a b).mp (hs.2.2 a ha b hb)
  constructor
  · intro y hy
    have hyx := (cut_separates_pair_iff D E y w.1).mp
      (cut_separates_symm (hs.1 y hy))
    have hyb := (cut_separates_pair_iff D E y b).mp (hs.2.2 y hy b hb)
    exact four_pattern_unique _ _ _ _ m hxa hxb hab hyx hyb
      (hm w.1) (hm a) (hm b) (hm y)
  · intro y hy
    have hyx := (cut_separates_pair_iff D E y w.1).mp
      (cut_separates_symm (hs.2.1 y hy))
    have hya := (cut_separates_pair_iff D E y a).mp
      (cut_separates_symm (hs.2.2 a ha y hy))
    exact four_pattern_unique _ _ _ _ m hxb hxa (Ne.symm hab) hyx hya
      (hm w.1) (hm b) (hm a) (hm y)

theorem erased_split_from_patterns (D : Finset α) (w : α × Finset α)
    (hw : ValidWitness w) (a b : α)
    (hab : ¬ (a ∈ D ↔ b ∈ D))
    (hA : ∀ y ∈ w.2, y ∈ D ↔ a ∈ D)
    (hB : ∀ y ∈ univ \ insert w.1 w.2, y ∈ D ↔ b ∈ D) :
    D.erase w.1 = w.2 ∨ (complement D).erase w.1 = w.2 := by
  by_cases haD : a ∈ D
  · have hbD : b ∉ D := by simpa [haD] using hab
    left
    ext y
    simp only [mem_erase]
    constructor
    · rintro ⟨hyx,hyD⟩
      by_contra hyA
      have hyB : y ∈ univ \ insert w.1 w.2 := by simp [hyx,hyA]
      exact hbD ((hB y hyB).mp hyD)
    · intro hyA
      have hyx : y ≠ w.1 := by intro he; subst y; exact hw.1 hyA
      exact ⟨hyx,(hA y hyA).mpr haD⟩
  · have hbD : b ∈ D := by simpa [haD] using hab
    right
    ext y
    simp only [mem_erase,complement,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨hyx,hyD⟩
      by_contra hyA
      have hyB : y ∈ univ \ insert w.1 w.2 := by simp [hyx,hyA]
      exact hyD ((hB y hyB).mpr hbD)
    · intro hyA
      have hyx : y ≠ w.1 := by intro he; subst y; exact hw.1 hyA
      refine ⟨hyx,?_⟩
      intro hyD
      exact haD ((hA y hyA).mp hyD)

theorem cut_pattern_left {D E : Finset α} {x y : α}
    (h : cutPattern D E x = cutPattern D E y) : (x ∈ D ↔ y ∈ D) := by
  have hh := congrArg Prod.fst h
  exact decide_eq_decide.mp hh

theorem cut_pattern_right {D E : Finset α} {x y : α}
    (h : cutPattern D E x = cutPattern D E y) : (x ∈ E ↔ y ∈ E) := by
  have hh := congrArg Prod.snd h
  exact decide_eq_decide.mp hh

/-- Two compatible cuts can support at most three observed states. -/
theorem two_cut_partition_bound (D E : Finset α) (hc : Compatible D E)
    (P : Finset (Finset α)) (hP : ∀ A ∈ P, A.Nonempty)
    (hcover : CutCovers {D,E} P) : P.card ≤ 3 := by
  classical
  obtain ⟨m,hm⟩ := compatible_pattern_missing D E hc
  let f : Finset α → Bool × Bool := fun A =>
    if h : A.Nonempty then cutPattern D E (Classical.choose h) else (false,false)
  have maps : ∀ A ∈ P, f A ∈ (univ : Finset (Bool × Bool)).erase m := by
    intro A hA
    have hne := hP A hA
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    simpa only [f,dif_pos hne] using hm (Classical.choose hne)
  have inj : (P : Set (Finset α)).InjOn f := by
    intro A hA B hB he
    by_contra hAB
    have hneA := hP A hA
    have hneB := hP B hB
    have hsep := hcover A hA B hB hAB
      (Classical.choose hneA) (Classical.choose_spec hneA)
      (Classical.choose hneB) (Classical.choose_spec hneB)
    have hd := (cut_separates_pair_iff D E _ _).mp hsep
    apply hd
    simpa only [f,dif_pos hneA,dif_pos hneB] using he
  have hcard := Finset.card_le_card_of_injOn
    (s := P) (t := (univ : Finset (Bool × Bool)).erase m) f maps inj
  have ht : ((univ : Finset (Bool × Bool)).erase m).card = 3 := by
    rw [card_erase_of_mem (mem_univ m)]
    norm_num
  simpa only [ht] using hcard

/-- A score-two character uses exactly two or three states. This proves the
low-score partition reduction from the exact minimum and compatibility. -/
theorem multicut_two_partition_size (S : SplitSystem α)
    (ht : TerminalComplete S) (hS : PairwiseCompatible S)
    (P : Finset (Finset α)) (hP : IsStatePartition P)
    (hscore : multicutScore S P = 2) : P.card = 2 ∨ P.card = 3 := by
  obtain ⟨C,hCS,hcover,hcard⟩ := multicut_minimizer S P
    (partition_cut_feasible S ht P hP)
  obtain ⟨D,E,hDE,hC⟩ := card_eq_two.mp (hcard.trans hscore)
  subst C
  have hDS : D ∈ S := hCS (by simp)
  have hES : E ∈ S := hCS (by simp)
  have hu := two_cut_partition_bound D E (hS D hDS E hES) P hP.1 hcover
  have hl : 2 ≤ P.card := by
    by_contra hn
    have hsmall : P.card ≤ 1 := by omega
    have hempty : CutCovers ∅ P := by
      intro A hA B hB hAB x hx y hy
      exact False.elim (hAB ((card_le_one.mp hsmall) A hA B hB))
    have hz := multicut_eq_zero_of_empty_cover (S := S) hempty
    omega
  omega

theorem singleton_multicut_two_implies_deck (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : PairwiseCompatible S) (w : α × Finset α) (hw : ValidWitness w)
    (hscore : multicutScore S (singletonPartition w) = 2) : w ∈ deck S := by
  have hpart := singleton_three_partition w hw
  obtain ⟨C,hCS,hcover,hcard⟩ := multicut_minimizer S (singletonPartition w)
    (partition_cut_feasible S ht _ hpart.1)
  obtain ⟨D,E,hDE,hC⟩ := card_eq_two.mp (hcard.trans hscore)
  subst C
  have hDS : D ∈ S := hCS (by simp)
  have hES : E ∈ S := hCS (by simp)
  have hcomp : Compatible D E := hp D hDS E hES
  obtain ⟨a,ha⟩ := card_pos.mp (by have hh := hw.2.1; omega : 0 < w.2.card)
  obtain ⟨b,hb⟩ := card_pos.mp
    (by have hh := hw.2.2; omega : 0 < (univ \ insert w.1 w.2 : Finset α).card)
  obtain ⟨hA,hB⟩ := singleton_pattern_constant D E hcomp w hw hcover a ha b hb
  have hsep := (singleton_cover_relations hw hcover).2.2 a ha b hb
  obtain ⟨F,hF,hcross⟩ := hsep
  simp only [mem_insert,mem_singleton] at hF
  apply (mem_deck_iff S w.1 w.2).mpr
  rcases hF with hFD | hFE
  · subst F
    have he := erased_split_from_patterns D w hw a b hcross
      (fun y hy => cut_pattern_left (hA y hy))
      (fun y hy => cut_pattern_left (hB y hy))
    rcases he with he | he
    · exact ⟨D,hDS,he⟩
    · exact ⟨complement D,hc D hDS,he⟩
  · subst F
    have he := erased_split_from_patterns E w hw a b hcross
      (fun y hy => cut_pattern_right (hA y hy))
      (fun y hy => cut_pattern_right (hB y hy))
    rcases he with he | he
    · exact ⟨E,hES,he⟩
    · exact ⟨complement E,hc E hES,he⟩

theorem singleton_multicut_deck_implies_two (S : SplitSystem α)
    (ht : TerminalComplete S) (w : α × Finset α) (hw : ValidWitness w)
    (hdeck : w ∈ deck S) : multicutScore S (singletonPartition w) = 2 := by
  obtain ⟨D,hDS,hDA⟩ := (mem_deck_iff S w.1 w.2).mp hdeck
  have hsub : ({D,{w.1}} : SplitSystem α) ⊆ S := by
    intro F hF
    simp only [mem_insert,mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact hDS
    · exact (ht w.1).1
  have hcover : CutCovers {D,{w.1}} (singletonPartition w) := by
    apply singleton_cut_cover
    · intro a ha
      have hax : a ≠ w.1 := by intro he; subst a; exact hw.1 ha
      exact ⟨{w.1},by simp,by simp [hax,Ne.symm hax]⟩
    · intro b hb
      have hbx : b ≠ w.1 := by
        intro he
        subst b
        exact (mem_sdiff.mp hb).2 (mem_insert_self _ _)
      exact ⟨{w.1},by simp,by simp [hbx,Ne.symm hbx]⟩
    · intro a ha b hb
      have haE : a ∈ D.erase w.1 := by rw [hDA]; exact ha
      have haD : a ∈ D := mem_of_mem_erase haE
      have hbD : b ∉ D := by
        intro hbD
        have hbx : b ≠ w.1 := by
          intro he
          subst b
          exact (mem_sdiff.mp hb).2 (mem_insert_self _ _)
        have hbE : b ∈ D.erase w.1 := mem_erase.mpr ⟨hbx,hbD⟩
        rw [hDA] at hbE
        exact (mem_sdiff.mp hb).2 (mem_insert_of_mem hbE)
      exact ⟨D,by simp,by simp [haD,hbD]⟩
  have hle := multicut_le_card hsub hcover
  have hcard : ({D,{w.1}} : SplitSystem α).card ≤ 2 := by
    by_cases h : D = {w.1} <;> simp [h]
  have hge := ternary_multicut_lower S ht (singletonPartition w)
    (singleton_three_partition w hw)
  omega

/-- The singleton-ternary/deletion equivalence for the genuine minimum cut
score. Compatibility supplies the forward implication; a displayed erasure
and the pendant singleton cut supply the converse. -/
theorem singleton_ternary_multicut_two_iff (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : PairwiseCompatible S) (w : α × Finset α) (hw : ValidWitness w) :
    ternaryMulticutScore S (singletonPartition w) = 2 ↔ w ∈ deck S := by
  classical
  have hpart := singleton_three_partition w hw
  simp only [ternaryMulticutScore,if_pos hpart]
  exact ⟨singleton_multicut_two_implies_deck S ht hc hp w hw,
    singleton_multicut_deck_implies_two S ht w hw⟩

/-- All local score premises are now constructed from an exact minimum and
structural split-system properties. No low-score oracle remains. -/
theorem multicut_local_scores (S U : SplitSystem α)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U) :
    ∃ s : LocalScores S U,
      s.sourceBinary = binaryMulticutScore S ∧ s.targetBinary = binaryMulticutScore U ∧
      s.sourceTernary = ternaryMulticutScore S ∧ s.targetTernary = ternaryMulticutScore U := by
  refine ⟨{
    sourceBinary := binaryMulticutScore S
    targetBinary := binaryMulticutScore U
    sourceTernary := ternaryMulticutScore S
    targetTernary := ternaryMulticutScore U
    source_binary_one := binary_multicut_one_iff S htS hcS hpS
    target_binary_one := binary_multicut_one_iff U htU hcU hpU
    binary_nonconstant := binary_multicut_lower_transfer S U htU
    ternary_lower := ternary_multicut_lower_transfer S U htU
    valid_witness := missing_deck_valid S U htU
    source_singleton := singleton_ternary_multicut_two_iff S htS hcS hS
    target_singleton := singleton_ternary_multicut_two_iff U htU hcU hU
  },rfl,rfl,rfl,rfl⟩

open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Nonempty complementary sides exclude the full side. -/
theorem proper_splits_nontrivial (S : SplitSystem α) (hp : ProperSplits S) :
    ∀ A ∈ S, A.Nonempty ∧ A ≠ univ := by
  intro A hA
  refine ⟨(hp A hA).1,?_⟩
  intro he
  obtain ⟨x,hx⟩ := (hp A hA).2
  simp [complement,he] at hx

/-- Distinct alphabet labels assigned to the actual blocks of a partition.
This counts injections, so unused alphabet states are allowed. -/
theorem partition_labelling_count (P : Finset (Finset α)) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r.descFactorial P.card := by
  simp only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

theorem binary_partition_labelling_count (P : Finset (Finset α))
    (hP : P.card = 2) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r * (r - 1) := by
  rw [partition_labelling_count,hP]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  ring

theorem ternary_partition_labelling_count (P : Finset (Finset α))
    (hP : P.card = 3) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r * (r - 1) * (r - 2) := by
  rw [partition_labelling_count,hP]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  ring

/-- Recovery for the exact minimum edge-multicut objective. Every score is
defined by an unrestricted minimum over displayed cuts. The hypotheses concern
only the split systems, their ranks, and the five-taxon finite endpoint. -/
theorem multicut_recovery (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 5 ≤ Fintype.card α) (hrank : S.card = U.card) (hne : S ≠ U)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < multicutLabelledDifference S U r := by
  classical
  obtain ⟨s,hsb,htb,hst,htt⟩ :=
    multicut_local_scores S U htS htU hcS hcU hpS hpU hS hU
  have hi := missing_internal_of_terminals S U htS (proper_splits_nontrivial U hpU)
  have hd := missing_positive_of_equal_rank S U hrank hne
  have h := multistate_recovery_local s r hr hS hn hi hd hdeck hfive
  simpa only [localLabelledDifference,sourceBinaryColumns,sourceTernaryColumns,
    hsb,htb,hst,htt,multicutLabelledDifference] using h

/-- For six or more taxa the generic counting inequality suffices, so no
five-taxon representation or certificate is needed. -/
theorem multicut_recovery_six (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 6 ≤ Fintype.card α) (hrank : S.card = U.card) (hne : S ≠ U)
    (hdeck : (deck S).card = (deck U).card) :
    0 < multicutLabelledDifference S U r := by
  apply multicut_recovery S U r hr htS htU hcS hcU hpS hpU hS hU
    (by omega) hrank hne hdeck
  intro hfive
  omega

open Finset

/- These finite checks range over 32 sides, 100 pairs of two-element sides,
and 1024 subsets of the ten two-element sides. They do not enumerate the
2^32 arbitrary split systems on five taxa. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_proper_side_cases :
    ∀ A : Finset (Fin 5), A.Nonempty → (complement A).Nonempty →
      (∃ x, A = {x}) ∨ (∃ x, A = complement {x}) ∨
        A.card = 2 ∨ (complement A).card = 2 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_compatible_twos_disjoint :
    ∀ A ∈ (univ : Finset (Fin 5)).powersetCard 2,
      ∀ B ∈ (univ : Finset (Fin 5)).powersetCard 2,
        A ≠ B → Compatible A B → Disjoint A B := by
  intro A hA B hB hne hcomp
  have ha := (mem_powersetCard.mp hA).2
  have hb := (mem_powersetCard.mp hB).2
  rcases hcomp with h | h | h | h
  · exact (hne (eq_of_subset_of_card_le h (by omega))).elim
  · exact (hne (eq_of_subset_of_card_le h (by omega)).symm).elim
  · exact h
  · have hh := card_union_le A B
    rw [h, card_univ, Fintype.card_fin, ha, hb] at hh
    omega

theorem five_system_rank_from_twos :
    ∀ P ∈ ((univ : Finset (Fin 5)).powersetCard 2).powerset,
      (fiveSystem P).card = 10 + 2 * P.card := by
  intro P hP
  let T := (univ : Finset (Fin 5)).image (fun x => ({x} : Finset (Fin 5)))
  let U := T.image complement
  let Q := P.image complement
  have comp_size (A : Finset (Fin 5)) : (complement A).card = 5 - A.card := by
    simp [complement, card_sdiff]
  have tSize : ∀ A ∈ T, A.card = 1 := by
    intro A hA
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    exact card_singleton a
  have uSize : ∀ A ∈ U, A.card = 4 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    rw [comp_size, tSize a ha]
  have pSize : ∀ A ∈ P, A.card = 2 := by
    intro A hA
    exact (mem_powersetCard.mp (mem_powerset.mp hP hA)).2
  have qSize : ∀ A ∈ Q, A.card = 3 := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
    rw [comp_size, pSize a ha]
  have disjoint_of_sizes {S R : SplitSystem (Fin 5)} {i j : ℕ} (hij : i ≠ j)
      (hS : ∀ A ∈ S, A.card = i) (hR : ∀ A ∈ R, A.card = j) : Disjoint S R :=
    disjoint_left.mpr fun _ h₁ h₂ => hij ((hS _ h₁).symm.trans (hR _ h₂))
  have hTU := disjoint_of_sizes (by decide : 1 ≠ 4) tSize uSize
  have hP' : Disjoint (T ∪ U) P := disjoint_union_left.mpr
    ⟨disjoint_of_sizes (by decide : 1 ≠ 2) tSize pSize,
     disjoint_of_sizes (by decide : 4 ≠ 2) uSize pSize⟩
  have hQ' : Disjoint (T ∪ U ∪ P) Q := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr
      ⟨disjoint_of_sizes (by decide : 1 ≠ 3) tSize qSize,
       disjoint_of_sizes (by decide : 4 ≠ 3) uSize qSize⟩,
     disjoint_of_sizes (by decide : 2 ≠ 3) pSize qSize⟩
  have hT : T.card = 5 := by
    dsimp [T]
    rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
  have comp_inj : Function.Injective (@complement (Fin 5) _ _) :=
    Function.Involutive.injective (fun A => complement_involutive A)
  have hU : U.card = 5 := (card_image_of_injective T comp_inj).trans hT
  have hQ : Q.card = P.card := card_image_of_injective P comp_inj
  change (T ∪ U ∪ P ∪ Q).card = _
  rw [card_union_of_disjoint hQ', card_union_of_disjoint hP', card_union_of_disjoint hTU, hT, hU, hQ]
  omega

/-- Every full, complement-closed proper compatible system of binary rank
on five taxa is one of the fifteen literal two-cherry systems. -/
theorem five_system_classification (S : SplitSystem (Fin 5))
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : ProperSplits S) (hcompat : PairwiseCompatible S)
    (hrank : S.card = 14) :
    ∃ P ∈ fiveCherries, S = fiveSystem P := by
  let P := S.filter (fun A => A.card = 2)
  have hP : P ⊆ (univ : Finset (Fin 5)).powersetCard 2 := by
    intro A hA
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hA).2⟩
  have heq : S = fiveSystem P := by
    ext A
    constructor
    · intro hA
      have hcases := five_proper_side_cases A (hp A hA).1 (hp A hA).2
      simp only [fiveSystem,mem_union]
      rcases hcases with ⟨x,rfl⟩ | ⟨x,rfl⟩ | hcard | hcard
      · exact Or.inl (Or.inl (Or.inl (mem_image.mpr ⟨x,mem_univ _,rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (mem_image.mpr
          ⟨{x},mem_image.mpr ⟨x,mem_univ _,rfl⟩,rfl⟩)))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hA,hcard⟩))
      · exact Or.inr (mem_image.mpr
          ⟨complement A,mem_filter.mpr ⟨hc A hA,hcard⟩,complement_involutive A⟩)
    · intro hA
      simp only [fiveSystem,mem_union] at hA
      rcases hA with ((hA | hA) | hA) | hA
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
        exact (ht x).1
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
        exact (ht x).2
      · exact (mem_filter.mp hA).1
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
        exact hc B (mem_filter.mp hB).1
  have hcount := five_system_rank_from_twos P (mem_powerset.mpr hP)
  have hcard : P.card = 2 := by
    rw [← heq] at hcount
    omega
  refine ⟨P,?_,heq⟩
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨hP,hcard⟩,?_⟩
  intro A hA B hB hAB
  exact five_compatible_twos_disjoint A (hP hA) B (hP hB) hAB
    (hcompat A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

theorem relabel_complement (e : α ≃ β) (A : Finset α) :
    Equiv.finsetCongr e (complement A) = complement (Equiv.finsetCongr e A) := by
  simp only [complement,Equiv.finsetCongr_apply,Finset.map_sdiff,Finset.map_univ_equiv]

/-- Structural split hypotheses are invariant under a bijection of taxa. -/
theorem relabel_structural (e : α ≃ β) (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : ProperSplits S) (hcompat : PairwiseCompatible S) :
    TerminalComplete (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    ComplementClosed (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    ProperSplits (Equiv.finsetCongr (Equiv.finsetCongr e) S) ∧
    PairwiseCompatible (Equiv.finsetCongr (Equiv.finsetCongr e) S) := by
  have hm : ∀ A : Finset α,
      Equiv.finsetCongr e A ∈ Equiv.finsetCongr (Equiv.finsetCongr e) S ↔ A ∈ S := by
    intro A
    exact Finset.mem_map' _
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    constructor
    · simpa only [Equiv.finsetCongr_apply, Finset.map_singleton, Equiv.toEmbedding_apply] using (hm {x}).mpr (ht x).1
    · have hx := (hm (complement {x})).mpr (ht x).2
      rw [relabel_complement] at hx
      simpa only [Equiv.finsetCongr_apply, Finset.map_singleton, Equiv.toEmbedding_apply] using hx
  · intro B hB
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    rw [← relabel_complement]
    exact (hm (complement A)).mpr (hc A ((hm A).mp hB))
  · intro B hB
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    have hA := hp A ((hm A).mp hB)
    constructor
    · exact Finset.map_nonempty.mpr hA.1
    · rw [← relabel_complement]
      exact Finset.map_nonempty.mpr hA.2
  · intro B hB D hD
    obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
    obtain ⟨C,rfl⟩ := (Equiv.finsetCongr e).surjective D
    rcases hcompat A ((hm A).mp hB) C ((hm C).mp hD) with h | h | h | h
    · exact Or.inl (Finset.map_subset_map.mpr h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.mpr h))
    · exact Or.inr (Or.inr (Or.inl ((Finset.disjoint_map _).mpr h)))
    · apply Or.inr
      apply Or.inr
      apply Or.inr
      have he := congrArg (Equiv.finsetCongr e) h
      simpa only [Equiv.finsetCongr_apply,Finset.map_union,Finset.map_univ_equiv] using he

/-- The five-taxon bound now follows from structural conditions and the
binary split rank, without a cherry representation supplied by the caller. -/
theorem five_witness_structural (S U : SplitSystem α)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : Fintype.card α = 5) (hs : S.card = 14) (hu : U.card = 14) :
    2 * (missing S U).card ≤ (witnesses U S).card := by
  classical
  let e : α ≃ Fin 5 := Fintype.equivFinOfCardEq hn
  have hS' := relabel_structural e S htS hcS hpS hS
  have hU' := relabel_structural e U htU hcU hpU hU
  obtain ⟨P,hP,heS⟩ := five_system_classification
    (Equiv.finsetCongr (Equiv.finsetCongr e) S)
    hS'.1 hS'.2.1 hS'.2.2.1 hS'.2.2.2
    (by simpa only [Equiv.finsetCongr_apply,Finset.card_map] using hs)
  obtain ⟨Q,hQ,heU⟩ := five_system_classification
    (Equiv.finsetCongr (Equiv.finsetCongr e) U)
    hU'.1 hU'.2.1 hU'.2.2.1 hU'.2.2.2
    (by simpa only [Equiv.finsetCongr_apply,Finset.card_map] using hu)
  exact five_witness_certificate_relabel e S U P Q hP hQ heS heU

/-- The complete n≥5 recovery theorem for exact minimum cuts. All local-score
and five-taxon premises have been discharged. The graph/split representation,
its ranks, and the reindexing of labelled character sums are separate bridges. -/
theorem multicut_recovery_binary_rank (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 5 ≤ Fintype.card α)
    (hs : S.card = 4 * Fintype.card α - 6)
    (hu : U.card = 4 * Fintype.card α - 6)
    (hne : S ≠ U) (hdeck : (deck S).card = (deck U).card) :
    0 < multicutLabelledDifference S U r := by
  apply multicut_recovery S U r hr htS htU hcS hcU hpS hpU hS hU hn
    (hs.trans hu.symm) hne hdeck
  intro hfive
  apply five_witness_structural S U htS htU hcS hcU hpS hpU hS hU hfive
  · simpa only [hfive] using hs
  · simpa only [hfive] using hu

end MultistateParsimonyChallenge
