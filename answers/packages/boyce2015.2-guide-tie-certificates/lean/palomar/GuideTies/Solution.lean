import Mathlib

/-! Independent proof replay. -/

/-! Literal UPGMA on finite blocks of labelled leaves.  No theorem is assumed
about a clustering implementation: cluster distances are original-data means. -/
namespace GuideTiesChallenge

open scoped BigOperators

abbrev Block := Finset ℕ
abbrev Partition := Finset Block
abbrev Event := Block × Block

structure Matrix where
  entry : ℕ → ℕ → ℚ
  symmetric : ∀ i j, entry i j = entry j i

/-- A finite family of nonempty, pairwise-disjoint clusters. -/
def WellFormed (P : Partition) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)

/-- The arithmetic mean over original cross-cluster distances. -/
def average (d : Matrix) (A B : Block) : ℚ :=
  (∑ i ∈ A, ∑ j ∈ B, d.entry i j) / ((A.card : ℚ) * (B.card : ℚ))

def join (P : Partition) (A B : Block) : Partition :=
  insert (A ∪ B) ((P.erase A).erase B)

/-- The exact global-minimum rule, with all equal-distance choices allowed. -/
def Minimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧
    ∀ C ∈ P, ∀ D ∈ P, C ≠ D → average d A B ≤ average d C D

/-- Only incident ties matter to this particular proposed merge. -/
def Isolated (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  ∀ C ∈ P, C ≠ A → C ≠ B →
    average d A B < average d A C ∧ average d A B < average d B C

def StrictMinimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  Minimum d P A B ∧ Isolated d P A B

/-- An actual complete sequence of global-minimum pair merges. -/
inductive Run (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : Run d P []
  | cons {P A B tail} (first : Minimum d P A B)
      (rest : Run d (join P A B) tail) : Run d P ((A, B) :: tail)

/-- The same run, with the two incident distance rows audited at every step. -/
inductive StrictRun (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : StrictRun d P []
  | cons {P A B tail} (first : StrictMinimum d P A B)
      (rest : StrictRun d (join P A B) tail) : StrictRun d P ((A, B) :: tail)

/-- Newly created clades; initial blocks may be added to every output equally. -/
def clades : List Event → Finset Block
  | [] => ∅
  | (A, B) :: tail => insert (A ∪ B) (clades tail)

/-- Unranked binary guide-hierarchy uniqueness, not equality of merge times. -/
def UniqueOutput (d : Matrix) (P : Partition) (H : Finset Block) : Prop :=
  ∀ trace, Run d P trace → clades trace = H

/-- An occupied cell records its row and the index of its residue.
An absent row in a column is a gap. -/
abbrev Column := Finset (ℕ × ℕ)
abbrev Profile := List Column
abbrev Profiles := Block → Profile
abbrev MergeRule := Block → Block → Profile → Profile → Profile → Prop

def keepRows (A : Block) (c : Column) : Column :=
  c.filter fun x => x.1 ∈ A

/-- Restriction discards columns that become empty. -/
def projectRows (A : Block) : Profile → Profile
  | [] => []
  | c :: cs =>
    if keepRows A c = ∅ then projectRows A cs
    else keepRows A c :: projectRows A cs

def Supported (P : Partition) (f : Profiles) : Prop :=
  ∀ C ∈ P, projectRows C (f C) = f C

/-- A rule may admit several outputs. Every merge preserves both child profiles. -/
structure Progressive (M : MergeRule) : Prop where
  total : ∀ A B x y, Disjoint A B → projectRows A x = x → projectRows B y = y →
    ∃ z, M A B x y z
  preserve : ∀ A B x y z, M A B x y z →
    projectRows A z = x ∧ projectRows B z = y ∧ projectRows (A ∪ B) z = z

def storeProfile (f : Profiles) (U : Block) (z : Profile) : Profiles :=
  fun C => if C = U then z else f C

/-- Reachability depends on distances alone. -/
inductive Reach (d : Matrix) : Partition → Partition → Prop
  | refl {P} : Reach d P P
  | step {P Q A B} (hm : Minimum d P A B)
      (rest : Reach d (join P A B) Q) : Reach d P Q

inductive Aligned (d : Matrix) (M : MergeRule) : Partition → Profiles → List Event → Profile → Prop
  | done {A f} : Aligned d M {A} f [] (f A)
  | step {P f A B z y tail} (hm : Minimum d P A B) (hz : M A B (f A) (f B) z)
      (rest : Aligned d M (join P A B) (storeProfile f (A ∪ B) z) tail y) :
      Aligned d M P f ((A,B)::tail) y

def LocalAgreement (d : Matrix) (M : MergeRule) (P : Partition) (y : Profile) : Prop :=
  ∀ Q, Reach d P Q → ∀ A B, Minimum d Q A B →
    ∀ z, M A B (projectRows A y) (projectRows B y) z → z = projectRows (A ∪ B) y

def StableAlignment (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles)
    (y : Profile) : Prop :=
  ∀ t z, Aligned d M P f t z → z = y

def DifferentGuides (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles) : Prop :=
  ∃ s t x y, Aligned d M P f s x ∧ Aligned d M P f t y ∧ clades s ≠ clades t ∧ x ≠ y

end GuideTiesChallenge

namespace GuideTiesChallenge

open scoped BigOperators

lemma average_symm (d : Matrix) (A B : Block) :
    average d A B = average d B A := by
  have hs : (∑ i ∈ A, ∑ j ∈ B, d.entry i j) =
      ∑ j ∈ B, ∑ i ∈ A, d.entry j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact d.symmetric i j
  simp only [average, hs, mul_comm]

/-- The literal original-data mean satisfies the UPGMA weighted update. -/
theorem average_union_left (d : Matrix) (A B C : Block)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) :
    average d (A ∪ B) C =
      ((A.card : ℚ) * average d A C + (B.card : ℚ) * average d B C) /
        ((A.card : ℚ) + (B.card : ℚ)) := by
  have a : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have c : (0 : ℚ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  have ab : (0 : ℚ) < (A.card : ℚ) + B.card := add_pos a b
  simp only [average, Finset.sum_union hAB,
    Finset.card_union_of_disjoint hAB, Nat.cast_add]
  field_simp [ne_of_gt a, ne_of_gt b, ne_of_gt c, ne_of_gt ab]
  <;> ring

lemma average_union_right (d : Matrix) (A B C : Block)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : Disjoint B C) :
    average d A (B ∪ C) =
      ((B.card : ℚ) * average d A B + (C.card : ℚ) * average d A C) /
        ((B.card : ℚ) + (C.card : ℚ)) := by
  rw [average_symm d A (B ∪ C), average_union_left d B C A hB hC hA hBC,
    average_symm d B A, average_symm d C A]

lemma lower_union_left (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B)
    (ha : m ≤ average d A C) (hb : m ≤ average d B C) :
    m ≤ average d (A ∪ B) C := by
  have a : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  rw [average_union_left d A B C hA hB hC hAB]
  apply (le_div_iff₀ (add_pos a b)).2
  have ha' := mul_le_mul_of_nonneg_left ha (le_of_lt a)
  have hb' := mul_le_mul_of_nonneg_left hb (le_of_lt b)
  nlinarith

lemma strict_union_right (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : Disjoint B C)
    (hb : m < average d A B) (hc : m < average d A C) :
    m < average d A (B ∪ C) := by
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have c : (0 : ℚ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  rw [average_union_right d A B C hA hB hC hBC]
  apply (lt_div_iff₀ (add_pos b c)).2
  have hb' := mul_lt_mul_of_pos_left hb b
  have hc' := mul_lt_mul_of_pos_left hc c
  nlinarith

end GuideTiesChallenge

namespace GuideTiesChallenge

@[simp] lemma mem_join (P : Partition) (A B X : Block) :
    X ∈ join P A B ↔ X = A ∪ B ∨ X ∈ P ∧ X ≠ A ∧ X ≠ B := by
  simp only [join, Finset.mem_insert, Finset.mem_erase]
  tauto

lemma joined_mem (P : Partition) (A B : Block) : A ∪ B ∈ join P A B := by
  simp

lemma retained_mem (P : Partition) (A B C : Block)
    (hC : C ∈ P) (hCA : C ≠ A) (hCB : C ≠ B) : C ∈ join P A B := by
  exact (mem_join _ _ _ _).2 (Or.inr ⟨hC, hCA, hCB⟩)

lemma equal_of_overlap {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P)
    {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.mp (hP.2 A hA B hB h) hxA hxB

lemma union_not_mem {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : A ∪ B ∉ P := by
  intro hU
  obtain ⟨a, ha⟩ := hP.1 A hA
  obtain ⟨b, hb⟩ := hP.1 B hB
  have hUA : A ∪ B = A := equal_of_overlap hP hU hA (Finset.mem_union_left B ha) ha
  have hUB : A ∪ B = B := equal_of_overlap hP hU hB (Finset.mem_union_right A hb) hb
  exact hAB (hUA.symm.trans hUB)

lemma join_wellFormed {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    WellFormed (join P A B) := by
  constructor
  · intro X hX
    rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, _, _⟩
    · exact (hP.1 A hA).mono Finset.subset_union_left
    · exact hP.1 X hX
  · intro X hX Y hY hXY
    rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, hXA, hXB⟩
    · rcases (mem_join _ _ _ _).1 hY with hYU | ⟨hY, hYA, hYB⟩
      · exact False.elim (hXY hYU.symm)
      · exact Finset.disjoint_union_left.mpr
          ⟨hP.2 A hA Y hY hYA.symm, hP.2 B hB Y hY hYB.symm⟩
    · rcases (mem_join _ _ _ _).1 hY with rfl | ⟨hY, _, _⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨hP.2 X hX A hA hXA, hP.2 X hX B hB hXB⟩
      · exact hP.2 X hX Y hY hXY

lemma join_card {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    (join P A B).card + 1 = P.card := by
  have hB' : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have hU : A ∪ B ∉ (P.erase A).erase B := by
    intro hu
    exact union_not_mem hP hA hB hAB
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  have h1 := Finset.card_erase_add_one hA
  have h2 := Finset.card_erase_add_one hB'
  rw [join, Finset.card_insert_of_notMem hU]
  omega

lemma join_swap (P : Partition) (A B : Block) : join P A B = join P B A := by
  ext X
  simp only [mem_join, Finset.union_comm]
  tauto

/-- Raw merge expressions commute.  Legality of the residual events is proved
separately in `strict_diamond`; it requires disjoint operands. -/
theorem join_commute {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hA : A ∈ P) (hB : B ∈ P)
    (hC : C ∈ P) (hD : D ∈ P) (hAB : A ≠ B) (hCD : C ≠ D) :
    join (join P A B) C D = join (join P C D) A B := by
  have hU : A ∪ B ∉ P := union_not_mem hP hA hB hAB
  have hV : C ∪ D ∉ P := union_not_mem hP hC hD hCD
  have hUC : A ∪ B ≠ C := fun h => hU (h.symm ▸ hC)
  have hUD : A ∪ B ≠ D := fun h => hU (h.symm ▸ hD)
  have hVA : C ∪ D ≠ A := fun h => hV (h.symm ▸ hA)
  have hVB : C ∪ D ≠ B := fun h => hV (h.symm ▸ hB)
  ext X
  simp only [mem_join]
  aesop

/-- Two overlapping two-block unions are permanently incompatible. -/
lemma union_collision {P : Partition} (hP : WellFormed P)
    {A B C : Block} (hA : A ∈ P) (hB : B ∈ P) (hC : C ∈ P)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ¬ A ∪ C ⊆ A ∪ B ∧ ¬ Disjoint (A ∪ C) (A ∪ B) := by
  constructor
  · intro hs
    obtain ⟨c, hc⟩ := hP.1 C hC
    have hc' : c ∈ A ∪ B := hs (Finset.mem_union_right A hc)
    rcases Finset.mem_union.mp hc' with hca | hcb
    · exact Finset.disjoint_left.mp (hP.2 C hC A hA hAC.symm) hc hca
    · exact Finset.disjoint_left.mp (hP.2 C hC B hB hBC.symm) hc hcb
  · intro hd
    obtain ⟨a, ha⟩ := hP.1 A hA
    exact Finset.disjoint_left.mp hd
      (Finset.mem_union_left C ha) (Finset.mem_union_left B ha)

end GuideTiesChallenge

namespace GuideTiesChallenge

lemma minimum_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : Minimum d P A B) : Minimum d P B A := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  intro C hC D hD hCD
  rw [average_symm d B A]
  exact h.2.2.2 C hC D hD hCD

lemma isolated_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : Isolated d P A B) : Isolated d P B A := by
  intro C hC hCB hCA
  obtain ⟨ha, hb⟩ := h C hC hCA hCB
  rw [average_symm d B A]
  exact ⟨hb, ha⟩

lemma minimum_card {d : Matrix} {P : Partition} {A B : Block}
    (h : Minimum d P A B) : 1 < P.card := by
  exact Finset.one_lt_card.mpr ⟨A, h.1, B, h.2.1, h.2.2.1⟩

lemma minimum_exists (d : Matrix) (P : Partition) (hP : 1 < P.card) :
    ∃ A B, Minimum d P A B := by
  classical
  let E := (P.product P).filter (fun e : Event => e.1 ≠ e.2)
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hP
  have hE : E.Nonempty := ⟨(A, B), by simp [E, hA, hB, hAB]⟩
  obtain ⟨e, he, hmin⟩ := E.exists_min_image (fun e => average d e.1 e.2) hE
  have he' : e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2 := by
    simpa [E, and_assoc] using he
  refine ⟨e.1, e.2, he'.1, he'.2.1, he'.2.2, ?_⟩
  intro C hC D hD hCD
  exact hmin (C, D) (by simp [E, hC, hD, hCD])

/-- A global minimum survives a disjoint merge, by convexity of the actual mean. -/
lemma minimum_after {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B)
    (hCD : Minimum d P C D)
    (hCA : C ≠ A) (hCB : C ≠ B) (hDA : D ≠ A) (hDB : D ≠ B) :
    Minimum d (join P A B) C D := by
  refine ⟨retained_mem _ _ _ _ hCD.1 hCA hCB,
    retained_mem _ _ _ _ hCD.2.1 hDA hDB, hCD.2.2.1, ?_⟩
  intro X hX Y hY hXY
  rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, hXA, hXB⟩
  · rcases (mem_join _ _ _ _).1 hY with hYU | ⟨hY, hYA, hYB⟩
    · exact False.elim (hXY hYU.symm)
    · exact lower_union_left d A B Y (average d C D)
        (hP.1 A hA) (hP.1 B hB) (hP.1 Y hY)
        (hP.2 A hA B hB hAB)
        (hCD.2.2.2 A hA Y hY hYA.symm)
        (hCD.2.2.2 B hB Y hY hYB.symm)
  · rcases (mem_join _ _ _ _).1 hY with rfl | ⟨hY, _, _⟩
    · rw [average_symm d X (A ∪ B)]
      exact lower_union_left d A B X (average d C D)
        (hP.1 A hA) (hP.1 B hB) (hP.1 X hX)
        (hP.2 A hA B hB hAB)
        (hCD.2.2.2 A hA X hX hXA.symm)
        (hCD.2.2.2 B hB X hX hXB.symm)
    · exact hCD.2.2.2 X hX Y hY hXY

/-- A strict reciprocal minimum stays strict after any disjoint merge. -/
lemma isolated_after {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hAB : Minimum d P A B) (hs : Isolated d P A B)
    (hC : C ∈ P) (hD : D ∈ P) (hCD : C ≠ D)
    (hCA : C ≠ A) (hCB : C ≠ B) (hDA : D ≠ A) (hDB : D ≠ B) :
    Isolated d (join P C D) A B := by
  intro X hX hXA hXB
  rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, _, _⟩
  · obtain ⟨haC, hbC⟩ := hs C hC hCA hCB
    obtain ⟨haD, hbD⟩ := hs D hD hDA hDB
    exact ⟨strict_union_right d A C D (average d A B)
        (hP.1 A hAB.1) (hP.1 C hC) (hP.1 D hD)
        (hP.2 C hC D hD hCD) haC haD,
      strict_union_right d B C D (average d A B)
        (hP.1 B hAB.2.1) (hP.1 C hC) (hP.1 D hD)
        (hP.2 C hC D hD hCD) hbC hbD⟩
  · exact hs X hX hXA hXB

lemma strict_partner {d : Matrix} {P : Partition} {A B C : Block}
    (hs : StrictMinimum d P A B) (hm : Minimum d P A C) : C = B := by
  by_contra hCB
  have hx := (hs.2 C hm.2.1 hm.2.2.1.symm hCB).1
  have hy := hm.2.2.2 A hs.1.1 B hs.1.2.1 hs.1.2.2.1
  exact (not_lt_of_ge hy) hx

lemma strict_minimum_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : StrictMinimum d P A B) : StrictMinimum d P B A :=
  ⟨minimum_swap h.1, isolated_swap h.2⟩

/-- A competing legal merge either is the same unordered pair or is disjoint. -/
lemma same_or_disjoint {d : Matrix} {P : Partition} {A B C D : Block}
    (hs : StrictMinimum d P A B) (hm : Minimum d P C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) ∨
      (A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D) := by
  by_cases hAC : A = C
  · subst C
    exact Or.inl ⟨rfl, (strict_partner hs hm).symm⟩
  by_cases hAD : A = D
  · subst D
    exact Or.inr (Or.inl ⟨rfl, (strict_partner hs (minimum_swap hm)).symm⟩)
  by_cases hBC : B = C
  · subst C
    have hDA := strict_partner (strict_minimum_swap hs) hm
    exact False.elim (hAD hDA.symm)
  by_cases hBD : B = D
  · subst D
    have hCA := strict_partner (strict_minimum_swap hs) (minimum_swap hm)
    exact False.elim (hAC hCA.symm)
  exact Or.inr (Or.inr ⟨hAC, hAD, hBC, hBD⟩)

/-- Literal UPGMA diamond, including the strict residual needed by the strip proof. -/
theorem strict_diamond {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hs : StrictMinimum d P A B) (hm : Minimum d P C D)
    (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) :
    Minimum d (join P A B) C D ∧
    StrictMinimum d (join P C D) A B ∧
    join (join P A B) C D = join (join P C D) A B := by
  refine ⟨minimum_after hP hs.1.1 hs.1.2.1 hs.1.2.2.1 hm
      hAC.symm hBC.symm hAD.symm hBD.symm, ?_, ?_⟩
  · exact ⟨minimum_after hP hm.1 hm.2.1 hm.2.2.1 hs.1 hAC hAD hBC hBD,
      isolated_after hP hs.1 hs.2 hm.1 hm.2.1 hm.2.2.1
        hAC.symm hBC.symm hAD.symm hBD.symm⟩
  · exact join_commute hP hs.1.1 hs.1.2.1 hm.1 hm.2.1 hs.1.2.2.1 hm.2.2.1

end GuideTiesChallenge

namespace GuideTiesChallenge

lemma strictRun_is_run {d : Matrix} {P : Partition} {trace : List Event}
    (h : StrictRun d P trace) : Run d P trace := by
  induction h with
  | done hs => exact Run.done hs
  | cons hm _ ih => exact Run.cons hm.1 ih

/-- Every finite valid state has a complete legal continuation. -/
theorem exists_run (d : Matrix) (P : Partition) (hP : WellFormed P) :
    ∃ trace, Run d P trace := by
  have aux : ∀ n : ℕ, ∀ Q : Partition, Q.card = n → WellFormed Q →
      ∃ trace, Run d Q trace := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hcard hQ
      by_cases hsmall : Q.card ≤ 1
      · exact ⟨[], Run.done hsmall⟩
      · obtain ⟨A, B, hm⟩ := minimum_exists d Q (by omega)
        have hnew : (join Q A B).card < n := by
          have hc := join_card hQ hm.1 hm.2.1 hm.2.2.1
          omega
        obtain ⟨tail, ht⟩ := ih _ hnew (join Q A B) rfl
          (join_wellFormed hQ hm.1 hm.2.1 hm.2.2.1)
        exact ⟨(A, B) :: tail, Run.cons hm ht⟩
  exact aux P.card P rfl hP

/-- A current cluster is never split by a later clade. -/
theorem output_atomic {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C X : Block} (hC : C ∈ P) (hX : X ∈ clades trace) :
    C ⊆ X ∨ Disjoint C X := by
  induction trace generalizing P C X with
  | nil => simp [clades] at hX
  | cons e tail ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hm ht =>
      have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
      rcases Finset.mem_insert.mp hX with rfl | hx
      · by_cases hCA : C = A
        · subst C
          exact Or.inl Finset.subset_union_left
        by_cases hCB : C = B
        · subst C
          exact Or.inl Finset.subset_union_right
        exact Or.inr (Finset.disjoint_union_right.mpr
          ⟨hP.2 C hC A hm.1 hCA, hP.2 C hC B hm.2.1 hCB⟩)
      · by_cases hCA : C = A
        · subst C
          rcases ih hQ ht (joined_mem P A B) hx with hs | hd
          · exact Or.inl (Finset.Subset.trans Finset.subset_union_left hs)
          · exact Or.inr (Finset.disjoint_left.mpr (by
              intro x hxa hxx
              exact Finset.disjoint_left.mp hd (Finset.mem_union_left B hxa) hxx))
        by_cases hCB : C = B
        · subst C
          rcases ih hQ ht (joined_mem P A B) hx with hs | hd
          · exact Or.inl (Finset.Subset.trans Finset.subset_union_right hs)
          · exact Or.inr (Finset.disjoint_left.mpr (by
              intro x hxb hxx
              exact Finset.disjoint_left.mp hd (Finset.mem_union_right A hxb) hxx))
        exact ih hQ ht (retained_mem P A B C hC hCA hCB) hx

lemma union_cannot_fit_left {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    ¬ (A ∪ B ⊆ A ∨ Disjoint (A ∪ B) A) := by
  intro h
  rcases h with hs | hd
  · obtain ⟨b, hb⟩ := hP.1 B hB
    have hba := hs (Finset.mem_union_right A hb)
    exact Finset.disjoint_left.mp (hP.2 B hB A hA hAB.symm) hb hba
  · obtain ⟨a, ha⟩ := hP.1 A hA
    exact Finset.disjoint_left.mp hd (Finset.mem_union_left B ha) ha

/-- No subsequent merge recreates one of the current roots. -/
lemma output_not_root {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C : Block} (hC : C ∈ P) : C ∉ clades trace := by
  induction trace generalizing P C with
  | nil => simp [clades]
  | cons e tail ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hm ht =>
      have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
      intro hx
      rcases Finset.mem_insert.mp hx with hCU | hx
      · apply union_not_mem hP hm.1 hm.2.1 hm.2.2.1
        exact hCU ▸ hC
      · by_cases hCA : C = A
        · subst C
          exact union_cannot_fit_left hP hm.1 hm.2.1 hm.2.2.1
            (output_atomic hQ ht (joined_mem P A B) hx)
        by_cases hCB : C = B
        · subst C
          have ha := output_atomic hQ ht (joined_mem P A B) hx
          rw [Finset.union_comm A B] at ha
          exact union_cannot_fit_left hP hm.2.1 hm.1 hm.2.2.1.symm ha
        exact ih hQ ht (retained_mem P A B C hC hCA hCB) hx

/-- A legal first merge may be moved to the front of an audited run.  The
remaining run is still audited and has exactly the remaining output clades. -/
theorem strip_run {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace)
    {C D : Block} (hm : Minimum d P C D) :
    ∃ tail, StrictRun d (join P C D) tail ∧
      clades trace = insert (C ∪ D) (clades tail) := by
  induction trace generalizing P C D with
  | nil =>
    cases hr with
    | done hs => have hmcard := minimum_card hm; omega
  | cons e trace ih =>
    rcases e with ⟨A, B⟩
    cases hr with
    | cons hs ht =>
      rcases same_or_disjoint hs hm with ⟨hAC, hBD⟩ | ⟨hAD, hBC⟩ |
          ⟨hAC, hAD, hBC, hBD⟩
      · subst C
        subst D
        exact ⟨trace, ht, rfl⟩
      · subst D
        subst C
        refine ⟨trace, ?_, ?_⟩
        · simpa only [join_swap P B A] using ht
        · simp only [clades, Finset.union_comm]
      · obtain ⟨hm', hs', hdiamond⟩ := strict_diamond hP hs hm hAC hAD hBC hBD
        obtain ⟨tail, htail, hout⟩ := ih
          (join_wellFormed hP hs.1.1 hs.1.2.1 hs.1.2.2.1) ht hm'
        refine ⟨(A, B) :: tail, StrictRun.cons hs' ?_, ?_⟩
        · rw [← hdiamond]
          exact htail
        · simp only [clades, hout, Finset.insert_comm]

/-- One audited run certifies all binary guide hierarchies at once. -/
theorem strict_run_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace) :
    UniqueOutput d P (clades trace) := by
  intro other ho
  induction other generalizing P trace with
  | nil =>
    cases ho with
    | done hsmall =>
      cases hr with
      | done _ => rfl
      | cons hs _ => have hc := minimum_card hs.1; omega
  | cons e other ih =>
    rcases e with ⟨C, D⟩
    cases ho with
    | cons hm ht =>
      obtain ⟨tail, htail, hout⟩ := strip_run hP hr hm
      have heq := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1) htail ht
      simpa only [clades, heq] using hout.symm

/-- A shared minimum produces an alternative complete guide excluding the
reference merge's clade; later merging cannot repair this difference. -/
theorem collision_counterrun {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C : Block} (hAB : Minimum d P A B) (hAC : Minimum d P A C)
    (hBC : B ≠ C) :
    ∃ trace, Run d P trace ∧ A ∪ B ∉ clades trace := by
  have hQ := join_wellFormed hP hAC.1 hAC.2.1 hAC.2.2.1
  obtain ⟨tail, ht⟩ := exists_run d (join P A C) hQ
  have hc := union_collision hP hAB.1 hAB.2.1 hAC.2.1
    hAB.2.2.1 hAC.2.2.1 hBC
  refine ⟨(A, C) :: tail, Run.cons hAC ht, ?_⟩
  intro hm
  rcases Finset.mem_insert.mp hm with heq | hmem
  · apply hc.1
    exact le_of_eq heq.symm
  · rcases output_atomic hQ ht (joined_mem P A C) hmem with hs | hd
    · exact hc.1 hs
    · exact hc.2 hd

lemma nonisolated_counterrun {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B : Block} (hm : Minimum d P A B) (hbad : ¬ Isolated d P A B) :
    ∃ trace, Run d P trace ∧ A ∪ B ∉ clades trace := by
  classical
  unfold Isolated at hbad
  obtain ⟨C, hbad⟩ := not_forall.mp hbad
  rcases not_imp.mp hbad with ⟨hC, hbad⟩
  rcases not_imp.mp hbad with ⟨hCA, hbad⟩
  rcases not_imp.mp hbad with ⟨hCB, hbad⟩
  rcases not_and_or.mp hbad with ha | hb
  · have heq : average d A C = average d A B :=
      le_antisymm (le_of_not_gt ha) (hm.2.2.2 A hm.1 C hC hCA.symm)
    have hAC : Minimum d P A C := by
      refine ⟨hm.1, hC, hCA.symm, ?_⟩
      intro X hX Y hY hXY
      rw [heq]
      exact hm.2.2.2 X hX Y hY hXY
    exact collision_counterrun hP hm hAC hCB.symm
  · have heq : average d B C = average d A B :=
      le_antisymm (le_of_not_gt hb) (hm.2.2.2 B hm.2.1 C hC hCB.symm)
    have hBC : Minimum d P B C := by
      refine ⟨hm.2.1, hC, hCB.symm, ?_⟩
      intro X hX Y hY hXY
      rw [heq]
      exact hm.2.2.2 X hX Y hY hXY
    obtain ⟨trace, ht, hnot⟩ := collision_counterrun hP (minimum_swap hm) hBC hCA.symm
    exact ⟨trace, ht, by simpa only [Finset.union_comm B A] using hnot⟩

/-- Exact one-run characterization, with no quantification over undiscovered
states in the audit condition.  The same literal trace appears on both sides. -/
theorem audit_iff_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) :
    StrictRun d P trace ↔ UniqueOutput d P (clades trace) := by
  constructor
  · exact strict_run_unique hP
  · intro hu
    induction trace generalizing P with
    | nil =>
      cases hr with
      | done hs => exact StrictRun.done hs
    | cons e tail ih =>
      rcases e with ⟨A, B⟩
      cases hr with
      | cons hm ht =>
        have hs : Isolated d P A B := by
          by_contra hbad
          obtain ⟨other, ho, hnot⟩ := nonisolated_counterrun hP hm hbad
          have heq := hu other ho
          apply hnot
          rw [heq]
          exact Finset.mem_insert_self _ _
        have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
        have huQ : UniqueOutput d (join P A B) (clades tail) := by
          intro other ho
          have heq := hu ((A, B) :: other) (Run.cons hm ho)
          have hn1 := output_not_root hQ ho (joined_mem P A B)
          have hn2 := output_not_root hQ ht (joined_mem P A B)
          have herase := congrArg (fun H : Finset Block => H.erase (A ∪ B)) heq
          simpa only [clades, Finset.erase_insert hn1, Finset.erase_insert hn2] using herase
        exact StrictRun.cons ⟨hm, hs⟩ (ih hQ ht huQ)

theorem project_twice {A B : Block} (hab : A ⊆ B) (y : Profile) :
    projectRows A (projectRows B y) = projectRows A y := by
  induction y with
  | nil => rfl
  | cons c cs ih =>
    have hk : keepRows A (keepRows B c) = keepRows A c := by
      ext x
      simp only [keepRows, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hab h.2⟩,h.2⟩⟩
    by_cases he : keepRows B c = ∅
    · have ha : keepRows A c = ∅ := by rw [← hk, he]; simp [keepRows]
      simp [projectRows, he, ha, ih]
    · simp [projectRows, he, hk, ih]

lemma support_step {P : Partition} {A B : Block} {z : Profile} {f : Profiles}
    (h : Supported P f) (hz : projectRows (A ∪ B) z = z) :
    Supported (join P A B) (storeProfile f (A ∪ B) z) := by
  intro X hX
  by_cases he : X = A ∪ B
  · simpa [he,storeProfile] using hz
  · have hx := ((mem_join _ _ _ _).mp hX).resolve_left he
    simpa [storeProfile,he] using h X hx.1

theorem align_trace {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    (hM : Progressive M) (hP : WellFormed P) (hne : P.Nonempty) (hf : Supported P f) :
    ∀ trace, Run d P trace → ∃ y, Aligned d M P f trace y := by
  intro trace ht
  induction ht generalizing f with
  | @done Q small =>
    obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp (show Q.card = 1 by
      have := Finset.card_pos.mpr hne
      omega)
    exact ⟨_, Aligned.done⟩
  | @cons Q A B tail hm _ ih =>
    obtain ⟨z,hz⟩ := hM.total A B (f A) (f B)
      (hP.2 A hm.1 B hm.2.1 hm.2.2.1) (hf _ hm.1) (hf _ hm.2.1)
    have hs := (hM.preserve _ _ _ _ _ hz).2.2
    obtain ⟨y,hy⟩ := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1)
      ⟨_,joined_mem _ _ _⟩ (support_step hf hs)
    exact ⟨y,Aligned.step hm hz hy⟩

lemma align_exists {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    (hM : Progressive M) (hP : WellFormed P) (hne : P.Nonempty) (hf : Supported P f) :
    ∃ t y, Aligned d M P f t y := by
  obtain ⟨t,ht⟩ := exists_run d P hP
  exact ⟨t,align_trace hM hP hne hf t ht⟩

lemma guide_run {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    {t : List Event} (h : Aligned d M P f t y) : Run d P t := by
  induction h with
  | done => exact Run.done (by simp)
  | step hm _ _ ih => exact Run.cons hm ih

theorem recover_profile {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (run : Aligned d M P f t y) : ∀ C ∈ P, projectRows C y = f C := by
  induction run with
  | @done A f =>
    intro C hc
    rw [Finset.mem_singleton.mp hc]
    exact hf A (by simp)
  | @step Q g A B z y t hm hz _ ih =>
    obtain ⟨ha,hb,hs⟩ := hM.preserve _ _ _ _ _ hz
    have h := ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1) (support_step hf hs)
    have hu : projectRows (A ∪ B) y = z := by
      simpa [storeProfile] using h _ (joined_mem _ _ _)
    intro C hc
    by_cases hca : C = A
    · subst C
      rw [← project_twice (Finset.subset_union_left (s₁ := A) (s₂ := B)) y,hu,ha]
    by_cases hcb : C = B
    · subst C
      rw [← project_twice (Finset.subset_union_right (s₁ := A) (s₂ := B)) y,hu,hb]
    have hcu : C ≠ A ∪ B := fun e => union_not_mem hP hm.1 hm.2.1 hm.2.2.1 (e ▸ hc)
    simpa [storeProfile,hcu] using h C (retained_mem Q A B C hc hca hcb)

lemma joined_rows {d : Matrix} {P : Partition} {A B : Block} (hm : Minimum d P A B) :
    (join P A B).biUnion id = P.biUnion id := by
  ext x
  simp only [Finset.mem_biUnion,id_eq,mem_join]
  constructor
  · rintro ⟨C,(rfl | ⟨hC,_,_⟩),hx⟩
    · rcases Finset.mem_union.mp hx with ha|hb
      · exact ⟨A,hm.1,ha⟩
      · exact ⟨B,hm.2.1,hb⟩
    · exact ⟨C,hC,hx⟩
  · rintro ⟨C,hC,hx⟩
    by_cases ha : C = A
    · exact ⟨_, Or.inl rfl, Finset.mem_union_left B (ha ▸ hx)⟩
    by_cases hb : C = B
    · exact ⟨_, Or.inl rfl, Finset.mem_union_right A (hb ▸ hx)⟩
    exact ⟨C,Or.inr ⟨hC,ha,hb⟩,hx⟩

lemma final_rows {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    (hM : Progressive M) (hf : Supported P f) {t : List Event} (run : Aligned d M P f t y) :
    projectRows (P.biUnion id) y = y := by
  induction run with
  | @done A f => simpa using hf A (by simp)
  | step hm hz _ ih =>
    rw [← joined_rows hm]
    exact ih (support_step hf (hM.preserve _ _ _ _ _ hz).2.2)

lemma stable_next {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles} {y : Profile}
    {A B : Block} {z : Profile} (h : StableAlignment d M P f y)
    (hm : Minimum d P A B) (hz : M A B (f A) (f B) z) :
    StableAlignment d M (join P A B) (storeProfile f (A ∪ B) z) y :=
  fun _ w hw => h _ w (Aligned.step hm hz hw)

lemma stable_implies_local {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    (h : StableAlignment d M P f y) : LocalAgreement d M P y := by
  intro Q hq
  induction hq generalizing f with
  | @refl Q =>
    intro A B hm z hz
    obtain ⟨_,w,hw⟩ := align_exists (d := d) hM hP ⟨A,hm.1⟩ hf
    have eq := recover_profile hM hP hf hw
    rw [h _ w hw] at eq
    rw [eq A hm.1,eq B hm.2.1] at hz
    have hQ := join_wellFormed hP hm.1 hm.2.1 hm.2.2.1
    have hF := support_step (A := A) (B := B) hf (hM.preserve _ _ _ _ _ hz).2.2
    obtain ⟨_,v,hv⟩ := align_exists (d := d) hM hQ ⟨_,joined_mem _ _ _⟩ hF
    have hvy := stable_next h hm hz _ v hv
    have hex := recover_profile hM hQ hF hv _ (joined_mem _ _ _)
    simpa [hvy, storeProfile] using hex.symm
  | @step Q S A B hm _ ih =>
    obtain ⟨z,hz⟩ := hM.total A B (f A) (f B)
      (hP.2 A hm.1 B hm.2.1 hm.2.2.1) (hf _ hm.1) (hf _ hm.2.1)
    exact ih (join_wellFormed hP hm.1 hm.2.1 hm.2.2.1)
      (support_step hf (hM.preserve _ _ _ _ _ hz).2.2) (stable_next h hm hz)

lemma local_forces_output {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y z : Profile} (h : LocalAgreement d M P y) (hr : projectRows (P.biUnion id) y = y)
    (he : ∀ C ∈ P, projectRows C y = f C) {t : List Event} (run : Aligned d M P f t z) :
    z = y := by
  induction run with
  | @done A f =>
    have ha := he A (by simp)
    simpa [ha] using hr
  | @step Q g A B v w t hm hv _ ih =>
    have hl : LocalAgreement d M (join Q A B) y :=
      fun S hs => h S (Reach.step hm hs)
    have ha := he A hm.1
    have hb := he B hm.2.1
    have hz := h Q Reach.refl A B hm v (by rw [ha,hb]; exact hv)
    refine ih hl (by rw [joined_rows hm];exact hr) ?_
    intro C hc
    by_cases hu : C = A ∪ B
    · simp [storeProfile,hu,hz]
    · have hx := ((mem_join _ _ _ _).mp hc).resolve_left hu
      simpa [storeProfile,hu] using he C hx.1

/-- One reference output suffices. Only distance-reachable ordered pairs and
the restrictions of that output occur on the right side. -/
theorem alignment_iff_local {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (reference : Aligned d M P f t y) :
    StableAlignment d M P f y ↔ LocalAgreement d M P y := by
  refine ⟨stable_implies_local hM hP hf, ?_⟩
  intro h _ z hz
  exact local_forces_output h (final_rows hM hf reference) (recover_profile hM hP hf reference) hz

/-- Distinct hierarchies can produce unequal labelled alignments exactly
when both tests fail. Profile ties may also cause variation within a hierarchy. -/
theorem guide_and_alignment {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} {t : List Event} (hM : Progressive M) (hP : WellFormed P)
    (hf : Supported P f) (reference : Aligned d M P f t y) :
    DifferentGuides d M P f ↔ ¬ StrictRun d P t ∧ ¬ LocalAgreement d M P y := by
  rw [audit_iff_unique hP (guide_run reference), ← alignment_iff_local hM hP hf reference]
  constructor
  · rintro ⟨s,v,x,w,hx,hw,hs,ha⟩
    exact ⟨fun h => hs ((h s (guide_run hx)).trans (h v (guide_run hw)).symm),
      fun h => ha ((h s x hx).trans (h v w hw).symm)⟩
  · rintro ⟨hg,hv⟩
    unfold UniqueOutput at hg
    unfold StableAlignment at hv
    push Not at hg hv
    obtain ⟨s,hs,hd⟩ := hg
    obtain ⟨v,w,hw,hw'⟩ := hv
    by_cases hst : clades v = clades t
    · have hn : P.Nonempty := by
        cases reference with
        | done => simp
        | step hm _ _ => exact ⟨_,hm.1⟩
      obtain ⟨x,hx⟩ := align_trace hM hP hn hf s hs
      by_cases hxy : x = y
      · exact ⟨s,v,x,w,hx,hw,by rw [hst];exact hd,by rw [hxy];exact Ne.symm hw'⟩
      · exact ⟨s,t,x,y,hx,reference,hd,hxy⟩
    · exact ⟨v,t,w,y,hw,reference,hst,hw'⟩

end GuideTiesChallenge

namespace GuideTiesChallenge

/-- Six different positive input distances, in a strict four-point metric. -/
def emergentEntry (i j : ℕ) : ℚ :=
  match min i j, max i j with
  | 0, 1 => 4
  | 0, 2 => 16
  | 0, 3 => 17
  | 1, 2 => 19
  | 1, 3 => 18
  | 2, 3 => 24
  | _, _ => 0

def emergentMatrix : Matrix where
  entry := emergentEntry
  symmetric := by
    intro i j
    simp only [emergentEntry, min_comm i j, max_comm i j]

def fourLeaves : Partition := {{0}, {1}, {2}, {3}}

def firstGuide : List Event :=
  [({0}, {1}), ({0, 1}, {2}), ({0, 1, 2}, {3})]

def secondGuide : List Event :=
  [({0}, {1}), ({0, 1}, {3}), ({0, 1, 3}, {2})]

theorem fourLeaves_wellFormed : WellFormed fourLeaves := by
  norm_num [WellFormed, fourLeaves, Finset.disjoint_left]

theorem emergent_distances_distinct :
    ([emergentEntry 0 1, emergentEntry 0 2, emergentEntry 0 3,
      emergentEntry 1 2, emergentEntry 1 3, emergentEntry 2 3] : List ℚ).Nodup := by
  decide

theorem emergent_metric_basics :
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), emergentEntry i i = 0) ∧
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      i ≠ j → 0 < emergentEntry i j) := by
  norm_num [emergentEntry]

theorem emergent_strict_triangles :
    ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), i ≠ j → i ≠ k → j ≠ k →
        emergentEntry i j < emergentEntry i k + emergentEntry k j := by
  norm_num [emergentEntry]

/-- Distinct raw distances do not imply a unique guide: averaging creates a fork. -/
theorem emergent_guides :
    Run emergentMatrix fourLeaves firstGuide ∧
    Run emergentMatrix fourLeaves secondGuide ∧
    clades firstGuide ≠ clades secondGuide := by
  refine ⟨?_, ?_, ?_⟩
  · change Run emergentMatrix fourLeaves
      [({0}, {1}), ({0, 1}, {2}), ({0, 1, 2}, {3})]
    refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.done ?_)))
    all_goals first | (unfold Minimum; decide +kernel) | decide +kernel
  · change Run emergentMatrix fourLeaves
      [({0}, {1}), ({0, 1}, {3}), ({0, 1, 3}, {2})]
    refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.done ?_)))
    all_goals first | (unfold Minimum; decide +kernel) | decide +kernel
  · decide

/-- Failure on any selected complete run has a complete counterexample run. -/
theorem failed_audit_witness {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) (hbad : ¬ StrictRun d P trace) :
    ∃ other, Run d P other ∧ clades other ≠ clades trace := by
  classical
  have hnu : ¬ UniqueOutput d P (clades trace) := by
    intro hu
    exact hbad ((audit_iff_unique hP hr).2 hu)
  unfold UniqueOutput at hnu
  obtain ⟨other, hother⟩ := not_forall.mp hnu
  exact ⟨other, (not_imp.mp hother).1, (not_imp.mp hother).2⟩

end GuideTiesChallenge

/-! Literal finite profile-path witnesses.
Every finite certificate below uses `decide`, never native code.
The alphabet, score, legal paths, and complete path enumeration are explicit. -/
namespace GuideTiesChallenge.Witnesses

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

inductive Letter where
  | A | B | gap
  deriving DecidableEq, Repr

inductive Step where
  | diagonal | left | right
  deriving DecidableEq, Repr

open Letter Step
abbrev Path := List Step
abbrev Columns := List (List Letter)

/-- Every move consumes one or both next columns; no double-gap move exists. -/
def legal : Nat → Nat → Path → Bool
  | 0, 0, [] => true
  | m + 1, n + 1, diagonal :: p => legal m n p
  | m + 1, n, left :: p => legal m n p
  | m, n + 1, right :: p => legal m n p
  | _, _, _ => false

/-- Complete enumeration, with terminal gaps allowed and charged normally. -/
def paths : Nat → Nat → List Path
  | 0, 0 => [[]]
  | m + 1, 0 => (paths m 0).map (left :: ·)
  | 0, n + 1 => (paths 0 n).map (right :: ·)
  | m + 1, n + 1 =>
      (paths m n).map (diagonal :: ·) ++
      (paths m (n + 1)).map (left :: ·) ++
      (paths (m + 1) n).map (right :: ·)
termination_by m n => m + n
decreasing_by all_goals omega

/-- The enumerator includes exactly the legitimate complete monotone paths. -/
theorem mem_paths_iff (m n : Nat) (p : Path) :
    p ∈ paths m n ↔ legal m n p = true := by
  induction p generalizing m n with
  | nil => cases m <;> cases n <;> simp [paths, legal, List.mem_map]
  | cons s p ih =>
      cases s <;> cases m <;> cases n <;>
        simp [paths, legal, List.mem_map, ih]

def symbolScore : Letter → Letter → Int
  | gap, gap => 0
  | gap, _ => -1
  | _, gap => -1
  | A, A => 1
  | B, B => 1
  | _, _ => 0

def columnScore (x y : List Letter) : Int :=
  (x.map fun a => (y.map fun b => symbolScore a b).sum).sum

/-- Emit the actual aligned columns, preserving every input column in order.
The fallback branches are irrelevant on legal paths. -/
def emit (a b : Nat) : Columns → Columns → Path → Columns
  | [], [], [] => []
  | x :: xs, y :: ys, diagonal :: p => (x ++ y) :: emit a b xs ys p
  | x :: xs, ys, left :: p => (x ++ List.replicate b gap) :: emit a b xs ys p
  | xs, y :: ys, right :: p => (List.replicate a gap ++ y) :: emit a b xs ys p
  | _, _, _ => []

/-- Uniform, unnormalized sum over all cross-profile row pairs. -/
def score (a b : Nat) (x y : Columns) (p : Path) : Int :=
  ((emit a b x y p).map fun c => columnScore (c.take a) (c.drop a)).sum

/-- A finite certificate of a uniquely maximizing admissible path. -/
def uniqueBest (a b : Nat) (x y : Columns) (w : Path) : Bool :=
  legal x.length y.length w &&
    (paths x.length y.length).all (fun v =>
      decide (score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w)))

/-- The certificate controls every legitimate path, not just a selected subset. -/
theorem uniqueBest_spec (a b : Nat) (x y : Columns) (w : Path)
    (hw : uniqueBest a b x y w = true) :
    legal x.length y.length w = true ∧
    ∀ v, legal x.length y.length v = true →
      score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w) := by
  obtain ⟨hlegal, hall⟩ := Bool.and_eq_true_iff.mp hw
  refine ⟨hlegal, ?_⟩
  intro v hv
  have hm := (mem_paths_iff x.length y.length v).2 hv
  have hc := (List.all_eq_true.mp hall) v hm
  exact of_decide_eq_true hc

def word0 : List Letter := [A, A, B, B, B]
def word1 : List Letter := [A, B, A, B, B]
def wordStable : List Letter := [A, B, B, A, B]
def wordUnstable : List Letter := [B, A, B, B, A]
def straight : Path := [diagonal, diagonal, diagonal, diagonal, diagonal]
def shiftedPair : Path := [left, diagonal, diagonal, diagonal, diagonal, right]
def shiftedFinal : Path := [left, diagonal, diagonal, diagonal, diagonal, diagonal]

def singleton (s : List Letter) : Columns := s.map (fun x => [x])

/-- Convert displayed equal-length rows into columns. -/
def columns (rows : List (List Letter)) : Columns :=
  (List.range (rows.headD []).length).map fun i => rows.map (fun r => r[i]?.getD gap)

/-- Restore the original labels after merging a selected pair first. -/
def reorder (order : List Nat) (cs : Columns) : Columns :=
  cs.map fun c => order.map (fun i => List.getD c i gap)

structure Case where
  first : List Letter
  second : List Letter
  remaining : List Letter
  firstPath : Path
  secondPath : Path
  order : List Nat
  expected : Columns
  deriving DecidableEq, Repr

def intermediate (c : Case) : Columns :=
  emit 1 1 (singleton c.first) (singleton c.second) c.firstPath

def output (c : Case) : Columns :=
  reorder c.order (emit 2 1 (intermediate c) (singleton c.remaining) c.secondPath)

def checked (c : Case) : Bool :=
  uniqueBest 1 1 (singleton c.first) (singleton c.second) c.firstPath &&
  (uniqueBest 2 1 (intermediate c) (singleton c.remaining) c.secondPath &&
   decide (output c = c.expected))

/-- Mathematical optimality over every complete admissible path. -/
def Optimal (a b : Nat) (x y : Columns) (p : Path) : Prop :=
  legal x.length y.length p = true ∧
  ∀ v, legal x.length y.length v = true → score a b x y v ≤ score a b x y p

/-- An arbitrary progressive run for the indicated first-pair guide.
Neither optimal path is prescribed by this predicate. -/
def GuideOutput (c : Case) (o : Columns) : Prop :=
  ∃ p q,
    Optimal 1 1 (singleton c.first) (singleton c.second) p ∧
    Optimal 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
      (singleton c.remaining) q ∧
    o = reorder c.order
      (emit 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
        (singleton c.remaining) q)

theorem checked_output (c : Case) (hc : checked c = true) :
    GuideOutput c (output c) ∧ ∀ o, GuideOutput c o → o = output c := by
  obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h2, _⟩ := Bool.and_eq_true_iff.mp hrest
  have hfirst := uniqueBest_spec 1 1 (singleton c.first) (singleton c.second) c.firstPath h1
  have hsecond := uniqueBest_spec 2 1 (intermediate c) (singleton c.remaining) c.secondPath h2
  constructor
  · refine ⟨c.firstPath, c.secondPath, ?_, ?_, rfl⟩
    · exact ⟨hfirst.1, fun v hv => (hfirst.2 v hv).1⟩
    · exact ⟨hsecond.1, fun v hv => (hsecond.2 v hv).1⟩
  · rintro o ⟨p, q, hp, hq, ho⟩
    have hpEq : p = c.firstPath :=
      (hfirst.2 p hp.1).2 (le_antisymm (hfirst.2 p hp.1).1 (hp.2 _ hfirst.1))
    subst p
    have hqEq : q = c.secondPath :=
      (hsecond.2 q hq.1).2 (le_antisymm (hsecond.2 q hq.1).1 (hq.2 _ hsecond.1))
    subst q
    exact ho

def stableOutput : Columns := columns [word0, word1, wordStable]
def unstableStraight : Columns := columns [word0, word1, wordUnstable]
def unstableShifted : Columns :=
  columns [[gap, A, A, B, B, B], [A, B, A, B, B, gap], [gap, B, A, B, B, A]]

def stableCases : List Case :=
  [⟨word0, word1, wordStable, straight, straight, [0, 1, 2], stableOutput⟩,
   ⟨word0, wordStable, word1, straight, straight, [0, 2, 1], stableOutput⟩,
   ⟨word1, wordStable, word0, straight, straight, [2, 0, 1], stableOutput⟩]

def unstableCases : List Case :=
  [⟨word0, word1, wordUnstable, straight, straight, [0, 1, 2], unstableStraight⟩,
   ⟨word0, wordUnstable, word1, straight, straight, [0, 2, 1], unstableStraight⟩,
   ⟨word1, wordUnstable, word0, shiftedPair, shiftedFinal, [2, 0, 1], unstableShifted⟩]

private def pathRows : Nat → Nat → List Path :=
  Nat.rec (motive := fun _ => Nat → List Path)
    (Nat.rec (motive := fun _ => List Path) [[]] (fun _ xs => xs.map (right :: ·)))
    (fun _ row => Nat.rec (motive := fun _ => List Path)
      ((row 0).map (left :: ·))
      (fun n ys => (row n).map (diagonal :: ·) ++
        (row (n + 1)).map (left :: ·) ++ ys.map (right :: ·)))

private theorem paths_eq_rows (m n : Nat) : paths m n = pathRows m n := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => rw [paths]; rfl
    | succ n ih => rw [paths, ih]; rfl
  | succ m ih =>
    induction n with
    | zero => rw [paths, ih]; rfl
    | succ n ihn => rw [paths, ih, ih, ihn]; rfl

/-- Every guide has unique intermediate and final profile optima. -/
theorem all_cases_checked : (stableCases ++ unstableCases).all checked = true := by
  unfold checked uniqueBest
  simp only [paths_eq_rows]
  decide +kernel

def candidateScores (c : Case) : Int × Int :=
  (score 1 1 (singleton c.first) (singleton c.second) c.firstPath,
   score 2 1 (intermediate c) (singleton c.remaining) c.secondPath)

theorem exact_candidate_scores :
    (stableCases ++ unstableCases).map candidateScores =
      [(3, 6), (3, 6), (3, 6), (3, 4), (3, 4), (2, 4)] := by
  decide

theorem literal_path_counts : (paths 5 5).length = 1683 ∧ (paths 6 5).length = 3653 := by
  simp only [paths_eq_rows]
  decide +kernel

theorem distinct_sequences :
    [word0, word1, wordStable].Nodup ∧ [word0, word1, wordUnstable].Nodup := by
  decide

/-- The stable triple has one alignment; the unstable triple has two. -/
theorem output_difference :
    stableCases.map output = [stableOutput, stableOutput, stableOutput] ∧
    unstableCases.map output = [unstableStraight, unstableStraight, unstableShifted] ∧
    unstableStraight ≠ unstableShifted := by
  decide

/-- Each of the three unordered binary guides admits exactly the same output. -/
def FamilyStable (cs : List Case) : Prop :=
  ∃ o, ∀ c ∈ cs, GuideOutput c o ∧ ∀ v, GuideOutput c v → v = o

theorem checked_each {c : Case} (hc : c ∈ stableCases ++ unstableCases) :
    checked c = true := (List.all_eq_true.mp all_cases_checked) c hc

/-- Stability and instability concern all legal optimal progressive runs. -/
theorem stable_and_unstable : FamilyStable stableCases ∧ ¬ FamilyStable unstableCases := by
  constructor
  · refine ⟨stableOutput, ?_⟩
    intro c hc
    have hcheck := checked_each (List.mem_append_left _ hc)
    have hout := checked_output c hcheck
    have heq : output c = stableOutput := by
      have hm : output c ∈ stableCases.map output := List.mem_map_of_mem (f := output) hc
      rw [output_difference.1] at hm
      simpa using hm
    simpa [heq] using hout
  · rintro ⟨o, ho⟩
    let c0 : Case :=
      ⟨word0, word1, wordUnstable, straight, straight, [0, 1, 2], unstableStraight⟩
    let c2 : Case :=
      ⟨word1, wordUnstable, word0, shiftedPair, shiftedFinal, [2, 0, 1], unstableShifted⟩
    have h0 : c0 ∈ unstableCases := by simp [c0, unstableCases]
    have h2 : c2 ∈ unstableCases := by simp [c2, unstableCases]
    have hc0 := checked_output c0 (checked_each (List.mem_append_right _ h0))
    have hc2 := checked_output c2 (checked_each (List.mem_append_right _ h2))
    have eq0 : output c0 = o := (ho c0 h0).2 _ hc0.1
    have eq2 : output c2 = o := (ho c2 h2).2 _ hc2.1
    have eo0 : output c0 = unstableStraight := by decide
    have eo2 : output c2 = unstableShifted := by decide
    exact output_difference.2.2 (eo0.symm.trans (eq0.trans (eq2.symm.trans eo2)))

def unigram (s : List Letter) : Nat × Nat := (s.count A, s.count B)
def unigramDistance (s t : List Letter) : Nat :=
  Nat.dist (unigram s).1 (unigram t).1 + Nat.dist (unigram s).2 (unigram t).2

def distanceData (x y z : List Letter) : List Nat :=
  [unigramDistance x x, unigramDistance x y, unigramDistance x z,
   unigramDistance y x, unigramDistance y y, unigramDistance y z,
   unigramDistance z x, unigramDistance z y, unigramDistance z z]

/-- Same lengths, same composition, and identical complete input distance data. -/
theorem same_distance_data :
    [word0.length, word1.length, wordStable.length, wordUnstable.length] = [5, 5, 5, 5] ∧
    [unigram word0, unigram word1, unigram wordStable, unigram wordUnstable] =
      [(2, 3), (2, 3), (2, 3), (2, 3)] ∧
    distanceData word0 word1 wordStable = List.replicate 9 0 ∧
    distanceData word0 word1 wordUnstable = List.replicate 9 0 := by
  decide

/-- No classifier of this distance matrix can separate these two certified cases. -/
theorem no_distance_only_separator (f : List Nat → Bool) :
    ¬ (f (distanceData word0 word1 wordStable) = true ∧
       f (distanceData word0 word1 wordUnstable) = false) := by
  obtain ⟨_, _, hs, hu⟩ := same_distance_data
  rw [hs, hu]
  intro h
  have : (true : Bool) = false := h.1.symm.trans h.2
  cases this

/-- Distance data alone cannot characterize output stability even for this fixed
alphabet, scoring rule, length, composition, and three-taxon guide family. -/
theorem no_distance_only_stability_classifier (f : List Nat → Bool) :
    ¬ ((f (distanceData word0 word1 wordStable) = true ↔ FamilyStable stableCases) ∧
       (f (distanceData word0 word1 wordUnstable) = true ↔ FamilyStable unstableCases)) := by
  intro h
  have hs := h.1.2 stable_and_unstable.1
  have heq : distanceData word0 word1 wordStable = distanceData word0 word1 wordUnstable :=
    same_distance_data.2.2.1.trans same_distance_data.2.2.2.symm
  rw [heq] at hs
  exact stable_and_unstable.2 (h.2.1 hs)

end GuideTiesChallenge.Witnesses
