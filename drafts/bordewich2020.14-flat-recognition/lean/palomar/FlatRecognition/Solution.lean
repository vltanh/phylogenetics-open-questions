module
public import FlatRecognition.Results
public section
namespace FlatRecognitionChallenge
open FlatRecognition

/-- Theorem 2, simultaneous complementation. -/
theorem simultaneous_flip {α : Type} (w : List α) (u v : α → Bool) :
    pairOK w (fun x => !(u x)) (fun x => !(v x)) ↔ pairOK w u v := by
  exact FlatRecognition.simultaneous_flip w u v

/-- Theorem 2, individual parity constraints. -/
theorem parity_equivalence {ι α : Type} (M : Matrix ι α) (w : List α) (s : ι → Bool) :
    freeAt (orient M s) w ↔ ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  exact FlatRecognition.parity_equivalence M w s

/-- Theorem 2, number of feasible side orientations. -/
theorem orientation_count {ι α : Type} [Fintype ι] (M : Matrix ι α) (w : List α)
    (feasible : ∃ s, freeAt (orient M s) w) :
    Nat.card {s : ι → Bool // freeAt (orient M s) w} = 2^(componentCount M w) := by
  exact FlatRecognition.orientation_count M w feasible

/-- Lemma 1, published geometry and common-coordinate reorientation. -/
theorem geometric_bridge {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ s, unsignedFree (orient M s) := by
  exact FlatRecognition.geometric_bridge M h

/-- Theorem 2, parity certificate for unrestricted flatness. -/
theorem order_certificate {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ w, isOrder w ∧ ∃ s : ι → Bool,
      ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  exact FlatRecognition.order_certificate M h

/-- Keszegh and Pálvölgyi Proposition 2.16. -/
theorem dual_free {ι α : Type} [Fintype ι] [Fintype α] (M : Matrix ι α) :
    unsignedFree M ↔ unsignedFree (transpose M) := by
  exact FlatRecognition.dual_free M

/-- Theorem 3, the sentinel construction yields nonempty splits. -/
theorem opposite_proper {ι α : Type} (M : Matrix ι α) : proper (oppositeTaxa M) := by
  exact FlatRecognition.opposite_proper M

/-- Theorem 3, ABA-free recognition equals flatness on opposite-pair inputs. -/
theorem opposite_characterization {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) : Flat (oppositeTaxa M) ↔ unsignedFree M := by
  exact FlatRecognition.opposite_characterization M

/-- Corollary 4, graph ABA-freeness equals separation by one permutation. -/
theorem graph_separation {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    unsignedFree M ↔ separated M := by
  exact FlatRecognition.graph_separation M two simple

/-- Basavaraju et al. Theorem 3, graph separation characterization. -/
theorem separation_interval {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    separated M ↔ intervalLineGraph M := by
  exact FlatRecognition.separation_interval M two simple

/-- Corollary 4, anchored graph recognition. -/
theorem anchored_graph {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    Flat (oppositeTaxa M) ↔ intervalLineGraph M := by
  exact FlatRecognition.anchored_graph M two simple

/-- Corollary 4, all cycles of length at least four are deletion-minimal. -/
theorem cycle_obstruction (k : ℕ) (large : 4 ≤ k) :
    ¬ Flat (oppositeTaxa (cycleIncidence k)) ∧
    ∀ e, Flat (oppositeTaxa (removeEdge (cycleIncidence k) e)) := by
  exact FlatRecognition.cycle_obstruction k large

/-- Theorem 5, unobserved local circuits and full signed elimination. -/
theorem radon_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α) :
    Flat M ↔ ∃ S, circuitWitness M S := by
  exact FlatRecognition.radon_characterization M h large

/-- Corollary 6, neighboring-tope completion tests. -/
theorem deficit_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α) :
    let topes := fullSigns M
    let d := (Fintype.card α).choose 2 - (topes.card-2)/2
    Flat M ↔ ∃ S, addTopes d topes S ∧ fullTest S := by
  exact FlatRecognition.deficit_characterization M h large

end FlatRecognitionChallenge
