module

public import Mathlib

@[expose] public section

namespace NearPerfectChallenge

/-- Complete, unordered characters, addressed by column and taxon. -/
abbrev CharacterMatrix (n m : ℕ) := Fin m → Fin n → ℕ

/-- Finite nonempty tree. Edges are stored in increasing endpoint order. -/
structure Tree where
  order : ℕ
  edges : Finset (Fin order × Fin order)
  ordered : ∀ e ∈ edges, e.1 < e.2
  connected : ∀ a b, Relation.ReflTransGen
    (fun u v => (u, v) ∈ edges ∨ (v, u) ∈ edges) a b
  edge_count : edges.card + 1 = order

def Tree.Adj (T : Tree) (a b : Fin T.order) : Prop :=
  (a, b) ∈ T.edges ∨ (b, a) ∈ T.edges

def Tree.FiberConnected {α : Type} (T : Tree) (f : Fin T.order → α) (s : α) : Prop :=
  ∀ u v, f u = s → f v = s →
    Relation.ReflTransGen (fun a b => T.Adj a b ∧ f a = s ∧ f b = s) u v

/-- A full assignment uses observed states in every coordinate. -/
structure Realization {n m : ℕ} (P : CharacterMatrix n m) where
  tree : Tree
  taxon : Fin n → Fin tree.order
  label : Fin m → Fin tree.order → ℕ
  realizes : ∀ i x, label i (taxon x) = P i x
  observed : ∀ i v, ∃ x, label i v = P i x

noncomputable def blocks {n m : ℕ} (P : CharacterMatrix n m) (i : Fin m) : Finset ℕ :=
  Finset.univ.image (P i)

noncomputable def baseline {n m : ℕ} (P : CharacterMatrix n m) : ℕ :=
  ∑ i : Fin m, (blocks P i).card - 1

noncomputable def Realization.cost {n m : ℕ} {P : CharacterMatrix n m} (T : Realization P) : ℕ :=
  ∑ e ∈ T.tree.edges, (Finset.univ.filter fun i : Fin m => T.label i e.1 ≠ T.label i e.2).card

abbrev Eligibility (m : ℕ) := Fin m → ℕ → Prop

def ConvexOutside {n m : ℕ} {P : CharacterMatrix n m} (E : Eligibility m)
    (T : Realization P) : Prop :=
  ∀ i s, ¬E i s → T.tree.FiberConnected (T.label i) s

def Feasible {n m : ℕ} (P : CharacterMatrix n m) (E : Eligibility m) (q : ℕ) : Prop :=
  ∃ T : Realization P, ConvexOutside E T ∧ T.cost ≤ baseline P + q

def Compatible {n m : ℕ} (P : CharacterMatrix n m) : Prop :=
  ∃ T : Realization P, ∀ i s, T.tree.FiberConnected (T.label i) s

def Finer {n m : ℕ} (Q P : CharacterMatrix n m) : Prop :=
  ∀ i x y, Q i x = Q i y → P i x = P i y

def SameColumn {n m : ℕ} (Q P : CharacterMatrix n m) (i : Fin m) : Prop :=
  ∀ x y, Q i x = Q i y ↔ P i x = P i y

def EligibleSupport {n m : ℕ} (P : CharacterMatrix n m) (E : Eligibility m) (b : ℕ) : Prop :=
  ∀ i s, E i s → (Finset.univ.filter fun x : Fin n => P i x = s).card ≤ b

/-- Split a block into two nonempty blocks. Keep the least taxon in the old block and
give the other side a canonical fresh label. -/
def OneSplit {n m : ℕ} (P : CharacterMatrix n m) (E : Eligibility m) (i : Fin m)
    (Q Q' : CharacterMatrix n m) : Prop :=
  ∃ u v : ℕ, ∃ x y : Fin n,
    Q i x = u ∧ Q i y = u ∧ Q' i x = u ∧ Q' i y = v ∧
    E i (P i x) ∧ v = (∑ z : Fin n, Q i z) + 1 ∧
    (∀ z, Q i z = u → x ≤ z) ∧
    (∀ z, Q i z = u → P i z = P i x ∧ (Q' i z = u ∨ Q' i z = v)) ∧
    (∀ z, Q i z ≠ u → Q' i z = Q i z) ∧
    (∀ j, j ≠ i → Q' j = Q j)

inductive Within {n m : ℕ} (P : CharacterMatrix n m) (E : Eligibility m) :
    ℕ → CharacterMatrix n m → CharacterMatrix n m → Prop where
  | stop (q Q) : Within P E q Q Q
  | step {q Q Q' U} (i : Fin m) :
    OneSplit P E i Q Q' → Within P E q Q' U → Within P E (q + 1) Q U

def Witness {n m : ℕ} (Q : CharacterMatrix n m) (W : Finset (Fin m)) : Prop :=
  ∀ U : CharacterMatrix n m, Finer U Q → Compatible U → ∃ i ∈ W, ¬SameColumn U Q i

noncomputable def highColumns {n m : ℕ} (Q : CharacterMatrix n m) : ℕ :=
  (Finset.univ.filter fun i : Fin m => 3 < (blocks Q i).card).card

def variantBound (R d : ℕ) : ℕ := R ^ (d * (R - 2))

def branchingBound (q b k r : ℕ) : ℕ :=
  let R := max 4 (r + q)
  3 * variantBound R (k + q) * R * 2 ^ b

/-- A taxon split is displayed if removing an edge gives exactly its two taxon sides. -/
def Displays {n : ℕ} (T : Tree) (taxon : Fin n → Fin T.order)
    (side : Fin n → Prop) : Prop :=
  ∃ e ∈ T.edges, ∃ v, (v = e.1 ∨ v = e.2) ∧
    ∀ x, side x ↔ Relation.ReflTransGen
      (fun a b => T.Adj a b ∧ (a, b) ≠ e ∧ (b, a) ≠ e) v (taxon x)

def PullbackSplit {n l : ℕ} (K : Tree) (encode : Fin l → Fin K.order)
    (p : Fin n → Fin l) (side : Fin n → Prop) : Prop :=
  ∃ e ∈ K.edges, ∀ x, side x ↔ Relation.ReflTransGen
    (fun a b => K.Adj a b ∧ (a, b) ≠ e ∧ (b, a) ≠ e) e.1 (encode (p x))

/--
A witness-guided search accepts a compatible current refinement or performs
one permitted split in a selected witness column and decrements the budget.
-/
def Search {n m : ℕ} (P : CharacterMatrix n m) (E : Eligibility m)
    (choose : CharacterMatrix n m → Finset (Fin m)) : ℕ → CharacterMatrix n m → Prop
  | 0, Q => Compatible Q
  | q+1, Q => Compatible Q ∨
      ∃ i ∈ choose Q, ∃ Q', OneSplit P E i Q Q' ∧ Search P E choose q Q'


/-- Lemma 1. State refinement characterizes the allowed parsimony excess. -/
theorem refinement_iff_budget {n m : ℕ} (hn : 0 < n) (P : CharacterMatrix n m)
    (E : Eligibility m) (q : ℕ) :
    Feasible P E q ↔ ∃ Q, Within P E q P Q ∧ Compatible Q := by
  sorry

/-- Label normalization in Section 2, preserving convexity outside the eligible states. -/
theorem normalize_labels {n m : ℕ} {P : CharacterMatrix n m} (E : Eligibility m)
    (T : Realization P) (hT : ConvexOutside E T) :
    ∃ U : Realization P, ConvexOutside E U ∧ U.cost ≤ T.cost ∧
      Function.Injective (fun v i => U.label i v) := by
  sorry

/-- Lemma 2. Convex assignments correspond to displayed pullback splits of a state tree. -/
theorem state_tree_replacement {n l : ℕ} (hl : 2 ≤ l) (p : Fin n → Fin l)
    (hp : Function.Surjective p) (T : Tree) (taxon : Fin n → Fin T.order) :
    (∃ f : Fin T.order → Fin l, (∀ x, f (taxon x) = p x) ∧
      ∀ s, T.FiberConnected f s) ↔
    ∃ K : Tree, ∃ encode : Fin l → Fin K.order, Function.Bijective encode ∧
      ∀ side, PullbackSplit K encode p side → Displays T taxon side := by
  sorry

/-- Lemma 3. A bounded union of ternary obstructions hits every compatible refinement. -/
theorem bounded_witness {n m : ℕ} (hn : 0 < n) (Q : CharacterMatrix n m) (R d : ℕ)
    (hR : 4 ≤ R) (hr : ∀ i, (blocks Q i).card ≤ R) (hd : highColumns Q ≤ d)
    (hQ : ¬Compatible Q) :
    ∃ W : Finset (Fin m), W.card ≤ 3 * variantBound R d ∧ Witness Q W := by
  sorry

/-- Theorem 4, the local branching bound before substituting the witness size. -/
theorem bounded_moves {n m : ℕ} (P Q : CharacterMatrix n m) (E : Eligibility m)
    (b R : ℕ) (support : EligibleSupport P E b) (refines : Finer Q P)
    (hr : ∀ i, (blocks Q i).card ≤ R) (W : Finset (Fin m)) :
    ∃ next : List (CharacterMatrix n m), next.length ≤ W.card * R * 2 ^ b ∧
      ∀ Q', Q' ∈ next ↔ ∃ i ∈ W, OneSplit P E i Q Q' := by
  sorry

/-- Theorem 4, correctness of the bounded witness search with a valid witness selector. -/
theorem witness_search_iff_budget {n m : ℕ} (hn : 0 < n) (P : CharacterMatrix n m)
    (E : Eligibility m) (q b : ℕ) (support : EligibleSupport P E b)
    (choose : CharacterMatrix n m → Finset (Fin m))
    (valid : ∀ Q, Finer Q P → ¬Compatible Q → Witness Q (choose Q)) :
    Search P E choose q P ↔ Feasible P E q := by
  sorry

end NearPerfectChallenge
