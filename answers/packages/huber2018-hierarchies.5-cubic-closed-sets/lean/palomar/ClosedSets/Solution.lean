import Mathlib

/-!
Finite, literal triplet definitions. Ordered records are allowed; exchanging the
first two entries of a resolved record or permuting a star makes no difference to
closedness. The table implementation uses one canonical record for each shape.
No graph algorithm correctness or complexity is assumed by these definitions.
-/
namespace ClosedSetsChallenge

inductive Triplet (α : Type*) where
  | resolved (a b c : α)
  | star (a b c : α)
  deriving DecidableEq, Repr

variable {α : Type*} [DecidableEq α]

def support : Triplet α → Finset α
  | .resolved a b c => {a, b, c}
  | .star a b c => {a, b, c}

def distinct : Triplet α → Prop
  | .resolved a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c
  | .star a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- A resolved ab|c forbids ac or bc crossing the boundary; a star forbids all
three possible two-inside/one-outside patterns. -/
def compatible (A : Finset α) : Triplet α → Prop
  | .resolved a b c =>
      (a ∈ A → c ∈ A → b ∈ A) ∧ (b ∈ A → c ∈ A → a ∈ A)
  | .star a b c =>
      (a ∈ A → c ∈ A → b ∈ A) ∧ (b ∈ A → c ∈ A → a ∈ A) ∧
      (a ∈ A → b ∈ A → c ∈ A)

def Closed (R : Finset (Triplet α)) (A : Finset α) : Prop :=
  ∀ t ∈ R, compatible A t

def SN (U : Finset α) (R : Finset (Triplet α)) (A : Finset α) : Prop :=
  A.Nonempty ∧ A ⊆ U ∧ Closed R A

def SNFamily (U : Finset α) (R : Finset (Triplet α)) : Set (Finset α) :=
  {A | SN U R A}

/-- Intersection of all closed supersets of a seed inside the finite universe. -/
def closure (U : Finset α) (R : Finset (Triplet α)) (S : Finset α) : Set α :=
  {x | x ∈ U ∧ ∀ A : Finset α, A ⊆ U → Closed R A → S ⊆ A → x ∈ A}

def Valid (U : Finset α) (R : Finset (Triplet α)) : Prop :=
  ∀ t ∈ R, distinct t ∧ support t ⊆ U

def Dense (U : Finset α) (R : Finset (Triplet α)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ≠ b → a ≠ c → b ≠ c →
    ∃ t ∈ R, support t = {a, b, c}

def Binary (R : Finset (Triplet α)) : Prop :=
  ∀ t ∈ R, ∃ a b c, t = Triplet.resolved a b c

def expandOne : Triplet α → Finset (Triplet α)
  | .resolved a b c => {.resolved a b c}
  | .star a b c => {.resolved a b c, .resolved a c b, .resolved b c a}

def expand (R : Finset (Triplet α)) : Finset (Triplet α) :=
  R.biUnion expandOne

def firstResolution : Triplet α → Triplet α
  | .resolved a b c => .resolved a b c
  | .star a b c => .resolved a b c

/-- A query reads the whole mask on one unordered taxon triple. -/
def AgreesOn (Q : Finset (Finset α)) (R S : Finset (Triplet α)) : Prop :=
  ∀ t : Triplet α, support t ∈ Q → (t ∈ R ↔ t ∈ S)

/-- A transcript certificate for deciding whether this prescribed A is closed.
Every exact deterministic algorithm's queried cells satisfy this condition. -/
def DeterminesClosed (U : Finset α) (R : Finset (Triplet α))
    (A : Finset α) (Q : Finset (Finset α)) : Prop :=
  ∀ S : Finset (Triplet α), Dense U S → Valid U S →
    AgreesOn Q R S → (Closed R A ↔ Closed S A)

/-- Crossing supports with two taxa in A and one in the disjoint block B. -/
def crossings (A B : Finset α) : Finset (Finset α) :=
  ((A.powersetCard 2).product B).image (fun pc => insert pc.2 pc.1)

def orderedTriples (U : Finset α) : Finset (α × (α × α)) :=
  (U.product (U.product U)).filter
    (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)

/-- Choose the A-pair if exactly two of the triple's taxa lie in A. -/
def chooseCompatible (A : Finset α) (a b c : α) : Triplet α :=
  if a ∈ A ∧ b ∈ A then .resolved a b c
  else if a ∈ A ∧ c ∈ A then .resolved a c b
  else .resolved b c a

def baseline (U A : Finset α) : Finset (Triplet α) :=
  (orderedTriples U).image (fun q => chooseCompatible A q.1 q.2.1 q.2.2)

end ClosedSetsChallenge


namespace ClosedSetsChallenge
variable {α : Type*} [DecidableEq α]

theorem compatible_resolved_swap (A : Finset α) (a b c : α) :
    compatible A (Triplet.resolved a b c) ↔ compatible A (Triplet.resolved b a c) := by
  simp only [compatible]
  tauto

theorem compatible_star_swap (A : Finset α) (a b c : α) :
    compatible A (Triplet.star a b c) ↔ compatible A (Triplet.star b a c) := by
  simp only [compatible]
  tauto

theorem compatible_star_rotate (A : Finset α) (a b c : α) :
    compatible A (Triplet.star a b c) ↔ compatible A (Triplet.star b c a) := by
  simp only [compatible]
  tauto

/-- Paper Proposition 2.1: exact local equivalence, with arbitrary coexistence. -/
theorem expandOne_compatible_iff (A : Finset α) (t : Triplet α) :
    (∀ u ∈ expandOne t, compatible A u) ↔ compatible A t := by
  cases t <;> simp [expandOne, compatible] <;> tauto

/-- Paper Theorem 2.2(a); no density or validity assumption is needed. -/
theorem closed_expand_iff (R : Finset (Triplet α)) (A : Finset α) :
    Closed (expand R) A ↔ Closed R A := by
  constructor
  · intro h t ht
    apply (expandOne_compatible_iff A t).mp
    intro u hu
    exact h u (Finset.mem_biUnion.mpr ⟨t, ht, hu⟩)
  · intro h u hu
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
    exact (expandOne_compatible_iff A t).mpr (h t ht) u hut

theorem sn_expand_iff (U : Finset α) (R : Finset (Triplet α)) (A : Finset α) :
    SN U (expand R) A ↔ SN U R A := by
  simp only [SN, closed_expand_iff]

/-- Complete output family, rather than only one implication. -/
theorem snFamily_expand (U : Finset α) (R : Finset (Triplet α)) :
    SNFamily U (expand R) = SNFamily U R := by
  ext A
  exact sn_expand_iff U R A

/-- Paper Theorem 2.2(b): every seed closure is preserved, even without density. -/
theorem closure_expand (U : Finset α) (R : Finset (Triplet α)) (S : Finset α) :
    closure U (expand R) S = closure U R S := by
  ext x
  simp only [closure, Set.mem_setOf_eq, closed_expand_iff]

theorem firstResolution_mem (t : Triplet α) : firstResolution t ∈ expandOne t := by
  cases t <;> simp [firstResolution, expandOne]

theorem firstResolution_support (t : Triplet α) :
    support (firstResolution t) = support t := by
  cases t <;> rfl

theorem expansion_support {t u : Triplet α} (hu : u ∈ expandOne t) :
    support u = support t := by
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hu
      subst u
      rfl
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u
      · rfl
      · ext x
        simp [support]
        tauto
      · ext x
        simp [support]
        tauto

theorem expansion_distinct {t u : Triplet α}
    (ht : distinct t) (hu : u ∈ expandOne t) : distinct u := by
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hu
      subst u
      exact ht
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h <;> subst u <;> simp only [distinct] at *
      · exact ht
      · exact ⟨ht.2.1, ht.1, Ne.symm ht.2.2⟩
      · exact ⟨ht.2.2, Ne.symm ht.1, Ne.symm ht.2.1⟩

theorem valid_expand (U : Finset α) (R : Finset (Triplet α))
    (h : Valid U R) : Valid U (expand R) := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hd, hs⟩ := h t ht
  refine ⟨expansion_distinct hd hut, ?_⟩
  rw [expansion_support hut]
  exact hs

/-- Paper Theorem 2.2(c). -/
theorem dense_expand (U : Finset α) (R : Finset (Triplet α))
    (h : Dense U R) : Dense U (expand R) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨t, ht, hsupport⟩ := h a ha b hb c hc hab hac hbc
  refine ⟨firstResolution t, Finset.mem_biUnion.mpr
    ⟨t, ht, firstResolution_mem t⟩, ?_⟩
  exact (firstResolution_support t).trans hsupport

theorem binary_expand (R : Finset (Triplet α)) : Binary (expand R) := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
  cases t with
  | resolved a b c =>
      simp only [expandOne, Finset.mem_singleton] at hut
      exact ⟨a, b, c, hut⟩
  | star a b c =>
      simp only [expandOne, Finset.mem_insert, Finset.mem_singleton] at hut
      rcases hut with h | h | h
      · exact ⟨a, b, c, h⟩
      · exact ⟨a, c, b, h⟩
      · exact ⟨b, c, a, h⟩

/-- The formal adapter for a credited binary SN-tree engine. The engine's
published correctness theorem is an explicit premise, not a proof of that engine. -/
theorem transport_binary_engine (U : Finset α)
    (engine : Finset (Triplet α) → Set (Finset α))
    (hengine : ∀ R, Valid U R → Dense U R → Binary R →
      engine R = SNFamily U R)
    (R : Finset (Triplet α)) (hv : Valid U R) (hd : Dense U R) :
    engine (expand R) = SNFamily U R := by
  rw [hengine (expand R) (valid_expand U R hv) (dense_expand U R hd)
    (binary_expand R), snFamily_expand]

end ClosedSetsChallenge


namespace ClosedSetsChallenge
variable {α : Type*} [DecidableEq α]

theorem dense_mono (U : Finset α) {R S : Finset (Triplet α)}
    (hRS : R ⊆ S) (h : Dense U R) : Dense U S := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨t, ht, hs⟩ := h a ha b hb c hc hab hac hbc
  exact ⟨t, hRS ht, hs⟩

theorem valid_insert (U : Finset α) (R : Finset (Triplet α)) (t : Triplet α)
    (hR : Valid U R) (ht : distinct t ∧ support t ⊆ U) :
    Valid U (insert t R) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  · subst u
    exact ht
  · exact hR u h

/-- Paper Lemma 4.1(a): changing only an unread mask is invisible. -/
theorem agreesOn_insert_of_unqueried (Q : Finset (Finset α))
    (R : Finset (Triplet α)) (t : Triplet α) (h : support t ∉ Q) :
    AgreesOn Q R (insert t R) := by
  intro u hu
  constructor
  · exact Finset.mem_insert_of_mem
  · intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hin
    · subst u
      exact False.elim (h hu)
    · exact hin

/-- Paper Lemma 4.1(b): a single crossing star destroys closedness. -/
theorem not_closed_insert_star (R : Finset (Triplet α)) (A : Finset α)
    (a b c : α) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    ¬Closed (insert (Triplet.star a b c) R) A := by
  intro h
  have ht := h (Triplet.star a b c) (Finset.mem_insert_self _ _)
  exact hc (ht.2.2 ha hb)

/-- Paper Theorem 4.2: every crossing support must occur in an exact transcript. -/
theorem every_crossing_probe (U : Finset α) (R : Finset (Triplet α))
    (A : Finset α) (Q : Finset (Finset α))
    (hd : Dense U R) (hv : Valid U R) (hclosed : Closed R A)
    (hdet : DeterminesClosed U R A Q)
    (a b c : α) (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U)
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    {a, b, c} ∈ Q := by
  by_contra hq
  have hac : a ≠ c := by
    intro h
    exact hc (h ▸ ha)
  have hbc : b ≠ c := by
    intro h
    exact hc (h ▸ hb)
  have ht : distinct (Triplet.star a b c) ∧
      support (Triplet.star a b c) ⊆ U := by
    refine ⟨⟨hab, hac, hbc⟩, ?_⟩
    intro x hx
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> subst x <;> assumption
  have hd' : Dense U (insert (Triplet.star a b c) R) :=
    dense_mono U (by intro t ht; exact Finset.mem_insert_of_mem ht) hd
  have hv' := valid_insert U R (Triplet.star a b c) hv ht
  have hagree := agreesOn_insert_of_unqueried Q R (Triplet.star a b c) hq
  have hnew := (hdet (insert (Triplet.star a b c) R) hd' hv' hagree).mp hclosed
  exact not_closed_insert_star R A a b c ha hb hc hnew

/-- Paper Lemma 4.3: different two-plus-one choices give different supports. -/
theorem crossings_card (A B : Finset α) (hd : Disjoint A B) :
    (crossings A B).card = A.card.choose 2 * B.card := by
  have hinj : Set.InjOn (fun pc : Finset α × α => insert pc.2 pc.1)
      ↑((A.powersetCard 2).product B) := by
    intro p hp q hq heq
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
    have hpSub := (Finset.mem_powersetCard.mp hpA).1
    have hqSub := (Finset.mem_powersetCard.mp hqA).1
    change insert p.2 p.1 = insert q.2 q.1 at heq
    have hlast : p.2 = q.2 := by
      have hm : p.2 ∈ insert q.2 q.1 := by
        rw [← heq]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hd) (hqSub h) hpB)
    have hnp : p.2 ∉ p.1 := by
      intro h
      exact (Finset.disjoint_left.mp hd) (hpSub h) hpB
    have hnq : p.2 ∉ q.1 := by
      intro h
      exact (Finset.disjoint_left.mp hd) (hqSub h) hpB
    have herase := congrArg (fun s : Finset α => s.erase p.2) heq
    have hfirst : p.1 = q.1 := by
      simpa [← hlast, hnp, hnq] using herase
    exact Prod.ext hfirst hlast
  calc
    (crossings A B).card = ((A.powersetCard 2).product B).card :=
      Finset.card_image_iff.mpr hinj
    _ = (A.powersetCard 2).card * B.card := Finset.card_product _ _
    _ = A.card.choose 2 * B.card := by rw [Finset.card_powersetCard]

/-- Paper Theorem 4.4: exact finite query lower bound, with arbitrary side sizes. -/
theorem crossing_probe_lower_bound (U A B : Finset α)
    (R : Finset (Triplet α)) (Q : Finset (Finset α))
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (hd : Dense U R) (hv : Valid U R) (hclosed : Closed R A)
    (hdet : DeterminesClosed U R A Q) :
    A.card.choose 2 * B.card ≤ Q.card := by
  have hsub : crossings A B ⊆ Q := by
    intro s hs
    obtain ⟨⟨p, c⟩, hpc, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp, hcB⟩ := Finset.mem_product.mp hpc
    obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, hpEq⟩ := Finset.card_eq_two.mp hp2
    change p = {a, b} at hpEq
    subst p
    have ha : a ∈ A := hpA (by simp)
    have hb : b ∈ A := hpA (by simp)
    have hc : c ∉ A := by
      intro hcA
      exact (Finset.disjoint_left.mp hAB) hcA hcB
    have hprobe := every_crossing_probe U R A Q hd hv hclosed hdet a b c
      (hA ha) (hA hb) (hB hcB) hab ha hb hc
    have heq : insert c ({a, b} : Finset α) = {a, b, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    change insert c ({a, b} : Finset α) ∈ Q
    rw [heq]
    exact hprobe
  calc
    A.card.choose 2 * B.card = (crossings A B).card := (crossings_card A B hAB).symm
    _ ≤ Q.card := Finset.card_le_card hsub

theorem chooseCompatible_compatible (A : Finset α) (a b c : α) :
    compatible A (chooseCompatible A a b c) := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [chooseCompatible, compatible, ha, hb, hc]

theorem chooseCompatible_support (A : Finset α) (a b c : α) :
    support (chooseCompatible A a b c) = {a, b, c} := by
  unfold chooseCompatible
  split
  · rfl
  · split
    · ext x
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext x
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto

theorem chooseCompatible_distinct (A : Finset α) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    distinct (chooseCompatible A a b c) := by
  unfold chooseCompatible
  split
  · exact ⟨hab, hac, hbc⟩
  · split
    · exact ⟨hac, hab, Ne.symm hbc⟩
    · exact ⟨hbc, Ne.symm hab, Ne.symm hac⟩

theorem baseline_closed (U A : Finset α) : Closed (baseline U A) A := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  exact chooseCompatible_compatible A q.1 q.2.1 q.2.2

theorem baseline_valid (U A : Finset α) : Valid U (baseline U A) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hqU, hqNe⟩ := Finset.mem_filter.mp hq
  obtain ⟨haU, hbcU⟩ := Finset.mem_product.mp hqU
  obtain ⟨hbU, hcU⟩ := Finset.mem_product.mp hbcU
  refine ⟨chooseCompatible_distinct A q.1 q.2.1 q.2.2 hqNe.1 hqNe.2.1 hqNe.2.2, ?_⟩
  rw [chooseCompatible_support]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h <;> subst x <;> assumption

theorem baseline_dense (U A : Finset α) : Dense U (baseline U A) := by
  intro a ha b hb c hc hab hac hbc
  refine ⟨chooseCompatible A a b c, ?_, chooseCompatible_support A a b c⟩
  apply Finset.mem_image.mpr
  refine ⟨(a, (b, c)), ?_, rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩,
      hab, hac, hbc⟩

/-- Paper Corollary 4.5: the lower bound has dense valid instances for all sizes. -/
theorem dense_hard_family (A B : Finset α) (hAB : Disjoint A B) :
    ∃ R : Finset (Triplet α), Valid (A ∪ B) R ∧ Dense (A ∪ B) R ∧ Closed R A ∧
      ∀ Q : Finset (Finset α), DeterminesClosed (A ∪ B) R A Q →
        A.card.choose 2 * B.card ≤ Q.card := by
  refine ⟨baseline (A ∪ B) A, baseline_valid _ _, baseline_dense _ _,
    baseline_closed _ _, ?_⟩
  intro Q hQ
  exact crossing_probe_lower_bound (A ∪ B) A B (baseline (A ∪ B) A) Q
    Finset.subset_union_left Finset.subset_union_right hAB
    (baseline_dense _ _) (baseline_valid _ _) (baseline_closed _ _) hQ

end ClosedSetsChallenge
