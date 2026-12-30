module

public import LocusQuartets.RootExpansion

@[expose] public noncomputable section

namespace LocusQuartets.Root

/-- In the distinct-daughter pattern the first daughter occupies bits 1
and 8 and its mothers occupy bits 0 and 6. The second daughter occupies
bits 3 and 9 and its mothers occupy bits 2 and 7. Absent bits are ignored. -/
def doublesParalog (a b : ℕ) :=
  ((a.testBit 1 || a.testBit 8) && (b.testBit 0 || b.testBit 6)) ||
  ((a.testBit 3 || a.testBit 9) && (b.testBit 2 || b.testBit 7))

def doublesPhysical : Pattern := {doubles with hidden := doublesParalog}

/-- In the common-daughter pattern the daughter occupies bits 0, 6 and 7
and its mothers occupy bits 1, 2 and 5. -/
def centralParalog (a b : ℕ) :=
  (a.testBit 0 || a.testBit 6 || a.testBit 7) &&
  (b.testBit 1 || b.testBit 2 || b.testBit 5)

def centralPhysical : Pattern := {Kingman.centralCopies with hidden := centralParalog}

variable {a b : ℕ}

private theorem singleton_clear (h : Disjoint (lineages a) (lineages b)) (i : ℕ) :
    Disjoint (lineages a) {i} ∨ Disjoint (lineages b) {i} := by
  rw [Finset.disjoint_singleton_right, Finset.disjoint_singleton_right]
  exact or_iff_not_imp_left.mpr fun hi => Finset.disjoint_left.mp h (not_not.mp hi)

private theorem pair_clear (h : Disjoint (lineages a) (lineages b)) (i j : ℕ)
    (ha : i ∈ lineages a → j ∉ lineages b) (hb : i ∈ lineages b → j ∉ lineages a) :
    Disjoint (lineages a) {i,j} ∨ Disjoint (lineages b) {i,j} := by
  have hi : i ∈ lineages a → i ∉ lineages b := fun x => Finset.disjoint_left.mp h x
  have hj : j ∈ lineages a → j ∉ lineages b := fun x => Finset.disjoint_left.mp h x
  simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  tauto

theorem doubles_clear :
    doublesParalog a b = false ↔
      ((1 ∈ lineages a ∨ 8 ∈ lineages a) → 0 ∉ lineages b ∧ 6 ∉ lineages b) ∧
      ((3 ∈ lineages a ∨ 9 ∈ lineages a) → 2 ∉ lineages b ∧ 7 ∉ lineages b) := by
  simp only [doublesParalog,← mem_lineages,Bool.eq_false_iff,Ne,Bool.or_eq_true,
    Bool.and_eq_true,not_or,not_and]

theorem central_clear :
    centralParalog a b = false ↔
      (0 ∈ lineages a ∨ 6 ∈ lineages a ∨ 7 ∈ lineages a) →
        1 ∉ lineages b ∧ 2 ∉ lineages b ∧ 5 ∉ lineages b := by
  simp only [centralParalog,← mem_lineages,Bool.eq_false_iff,Ne,Bool.or_eq_true,
    Bool.and_eq_true,not_or,not_and,or_assoc]

theorem spec_doublesPhysical (h : Disjoint (lineages a) (lineages b)) :
    spec doublesPhysical a b = true ↔ doublesParalog a b = false ∧ doublesParalog b a = false := by
  simp only [spec_iff,doublesPhysical,doubles,show lineages 3 = {1,0} by decide +kernel,
    show lineages 12 = {3,2} by decide +kernel,show lineages 16 = {4} by decide +kernel,
    show lineages 32 = {5} by decide +kernel,singleton_clear h,true_and,doubles_clear]
  exact ⟨fun h => h.2.2, fun ⟨x,y⟩ =>
    ⟨pair_clear h _ _ (fun z => (x.1 (.inl z)).1) (fun z => (y.1 (.inl z)).1),
     pair_clear h _ _ (fun z => (x.2 (.inl z)).1) (fun z => (y.2 (.inl z)).1),x,y⟩⟩

theorem spec_centralPhysical (h : Disjoint (lineages a) (lineages b)) :
    spec centralPhysical a b = true ↔ centralParalog a b = false ∧ centralParalog b a = false := by
  simp only [spec_iff,centralPhysical,Kingman.centralCopies,
    show lineages 3 = {0,1} by decide +kernel,show lineages 68 = {6,2} by decide +kernel,
    show lineages 8 = {3} by decide +kernel,show lineages 16 = {4} by decide +kernel,
    singleton_clear h,true_and,central_clear]
  exact ⟨fun h => h.2.2,fun ⟨x,y⟩ =>
    ⟨pair_clear h _ _ (fun z => (x (.inl z)).1) (fun z => (y (.inl z)).1),
     pair_clear h _ _ (fun z => (x (.inr (.inl z))).2.1) (fun z => (y (.inr (.inl z))).2.1),x,y⟩⟩

end LocusQuartets.Root
