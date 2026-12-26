import ConverseDomain.Main

/-! Local switching definitions and finite-word laws.
No graph-reconstruction or identifiability theorem is assumed here. -/

namespace ConverseDomainChallenge

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def ValidChoice (P : V → Finset V) (root : V) (c : V → V) : Prop :=
  ∀ v, v ≠ root → c v ∈ P v

def Keeps (root : V) (c : V → V) (u v : V) : Prop :=
  v ≠ root ∧ c v = u

/-- Every switching keeps both root arcs and avoids an unlabelled nonroot leaf.
For a binary rooted network the original leaves are exactly the vertices with
no children. This definition is the explicit degree condition, not a definition
of graph isomorphism or of identifiability. -/
def AllSwitchingsDomain (P : V → Finset V) (root : V) : Prop :=
  (∀ c, ValidChoice P root c → ∀ v, root ∈ P v → c v = root) ∧
  (∀ c, ValidChoice P root c → ∀ u, u ≠ root → (∃ v, u ∈ P v) →
    ∃ v, Keeps root c u v)

/-- Tree-child at every nonroot internal vertex, and no root--reticulation arc. -/
def LocalCriterion (P : V → Finset V) (root : V) : Prop :=
  (∀ v, root ∈ P v → P v = {root}) ∧
  (∀ u, u ≠ root → (∃ v, u ∈ P v) → ∃ v, P v = {u})

section Words

variable {S A : Type*} [Fintype S]

def tailLaw (T : S → S → ℝ) (E : S → A → ℝ) : List A → S → ℝ
  | [], _ => 1
  | a :: w, s => ∑ t, T s t * E t a * tailLaw T E w t

def wordLaw (π : S → ℝ) (T : S → S → ℝ) (E : S → A → ℝ) : List A → ℝ
  | [] => 1
  | a :: w => ∑ s, π s * E s a * tailLaw T E w s

end Words

end ConverseDomainChallenge

namespace ConverseDomainChallenge
open scoped BigOperators
variable {V S S' A : Type*} [DecidableEq V] [Fintype S] [Fintype S']

private theorem tailLaw_agrees (T : S → S → ℝ) (E : S → A → ℝ)
    (w : List A) (s : S) : tailLaw T E w s = ConverseDomain.tailLaw T E w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [tailLaw, ConverseDomain.tailLaw, ih]

private theorem wordLaw_agrees (π : S → ℝ) (T : S → S → ℝ) (E : S → A → ℝ)
    (w : List A) : wordLaw π T E w = ConverseDomain.wordLaw π T E w := by
  cases w <;> simp only [wordLaw, ConverseDomain.wordLaw, tailLaw_agrees]

theorem valid_choice_exists (P : V → Finset V) (root : V)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    ∃ c, ValidChoice P root c := by
  exact ConverseDomain.valid_choice_exists P root hP

theorem choice_with_value (P : V → Finset V) (root v w : V)
    (hP : ∀ z, z ≠ root → (P z).Nonempty)
    (hw : w ∈ P v) :
    ∃ c, ValidChoice P root c ∧ c v = w := by
  exact ConverseDomain.choice_with_value P root v w hP hw

theorem all_choices_keep_iff (P : V → Finset V) (root u v : V)
    (hroot : P root = ∅)
    (hP : ∀ z, z ≠ root → (P z).Nonempty)
    (hu : u ∈ P v) :
    (∀ c, ValidChoice P root c → c v = u) ↔ P v = {u} := by
  exact ConverseDomain.all_choices_keep_iff P root u v hroot hP hu

theorem avoiding_choice_exists (P : V → Finset V) (root u : V)
    (hP : ∀ v, v ≠ root → (P v).Nonempty)
    (hnot : ∀ v, P v ≠ {u}) :
    ∃ c, ValidChoice P root c ∧ ∀ v, v ≠ root → c v ≠ u := by
  exact ConverseDomain.avoiding_choice_exists P root u hP hnot

theorem all_choices_have_child_iff (P : V → Finset V) (root u : V)
    (hroot : P root = ∅)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    (∀ c, ValidChoice P root c → ∃ v, Keeps root c u v) ↔
      ∃ v, P v = {u} := by
  exact ConverseDomain.all_choices_have_child_iff P root u hroot hP

theorem all_switchings_domain_iff (P : V → Finset V) (root : V)
    (hroot : P root = ∅)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    AllSwitchingsDomain P root ↔ LocalCriterion P root := by
  exact ConverseDomain.all_switchings_domain_iff P root hroot hP

theorem tail_law_equiv (e : S ≃ S')
    (T : S → S → ℝ) (E : S → A → ℝ)
    (T' : S' → S' → ℝ) (E' : S' → A → ℝ)
    (hT : ∀ s t, T' (e s) (e t) = T s t)
    (hE : ∀ s a, E' (e s) a = E s a)
    (w : List A) (s : S) :
    tailLaw T' E' w (e s) = tailLaw T E w s := by
  simpa only [tailLaw_agrees] using ConverseDomain.tail_law_equiv e T E T' E' hT hE w s

theorem word_law_equiv (e : S ≃ S')
    (π : S → ℝ) (T : S → S → ℝ) (E : S → A → ℝ)
    (π' : S' → ℝ) (T' : S' → S' → ℝ) (E' : S' → A → ℝ)
    (hπ : ∀ s, π' (e s) = π s)
    (hT : ∀ s t, T' (e s) (e t) = T s t)
    (hE : ∀ s a, E' (e s) a = E s a)
    (w : List A) :
    wordLaw π' T' E' w = wordLaw π T E w := by
  simpa only [wordLaw_agrees] using ConverseDomain.word_law_equiv e π T E π' T' E' hπ hT hE w

end ConverseDomainChallenge
