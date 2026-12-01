module
public import MinimalParents.Main
@[expose] public noncomputable section
namespace MinimalParentsChallenge
open MinimalParents
open scoped Classical

/-- Lemma 1, including every proper contraction of the split system. -/
theorem privateCriterion {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n) :
    minimal a p t ↔ topology a t ∧ displays p t ∧ ∀ c ∈ t, ∃ j, sole p t c j := MinimalParents.privateCriterion a p t

/-- Lemma 1, the number of internal edges is at most the number of partial splits. -/
theorem edgeBound {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n)
    (h : minimal a p t) : t.card ≤ s := MinimalParents.edgeBound a p t h

/-- Theorem 2, validity is equivalent to possession of a unique labelled encoding.
The second conjunct gives global uniqueness among accepted encodings. -/
theorem canonical {n s : ℕ} (a : Taxon n) (p : Inputs n s) (hp : properInputs p)
    (t : System n) :
    (minimal a p t ↔ ∃ e : Encoding n s, accepted a p e ∧ decode e = t) ∧
    (∀ e f : Encoding n s, accepted a p e → accepted a p f →
      decode e = t → decode f = t → e = f) := MinimalParents.canonical a p hp t

/-- Theorem 3, suffix recursion summed over frames counts distinct minimal trees. -/
theorem exactCount {n s : ℕ} (a : Taxon n) (p : Inputs n s) (hp : properInputs p) :
    countParents a p = (Finset.univ.filter (fun t : System n => minimal a p t)).card := MinimalParents.exactCount a p hp

end MinimalParentsChallenge
