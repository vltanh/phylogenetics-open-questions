module
public import FlatRecognition.Results
public section
namespace FlatRecognitionChallenge
open FlatRecognition

theorem simultaneous_flip {α : Type} (w : List α) (u v : α → Bool) :
    pairOK w (fun x => !(u x)) (fun x => !(v x)) ↔ pairOK w u v := by
  exact FlatRecognition.simultaneous_flip w u v

theorem parity_equivalence {ι α : Type} (M : Matrix ι α) (w : List α) (s : ι → Bool) :
    freeAt (orient M s) w ↔ ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  exact FlatRecognition.parity_equivalence M w s

theorem orientation_count {ι α : Type} [Fintype ι] (M : Matrix ι α) (w : List α)
    (feasible : ∃ s, freeAt (orient M s) w) :
    Nat.card {s : ι → Bool // freeAt (orient M s) w} = 2^(componentCount M w) := by
  exact FlatRecognition.orientation_count M w feasible

theorem geometric_bridge {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ s, unsignedFree (orient M s) := by
  exact FlatRecognition.geometric_bridge M h

theorem order_certificate {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ w, isOrder w ∧ ∃ s : ι → Bool,
      ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  exact FlatRecognition.order_certificate M h

theorem dual_free {ι α : Type} [Fintype ι] [Fintype α] (M : Matrix ι α) :
    unsignedFree M ↔ unsignedFree (transpose M) := by
  exact FlatRecognition.dual_free M

theorem opposite_proper {ι α : Type} (M : Matrix ι α) : proper (oppositeTaxa M) := by
  exact FlatRecognition.opposite_proper M

theorem opposite_characterization {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) : Flat (oppositeTaxa M) ↔ unsignedFree M := by
  exact FlatRecognition.opposite_characterization M

theorem graph_separation {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    unsignedFree M ↔ separated M := by
  exact FlatRecognition.graph_separation M two simple

theorem separation_interval {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    separated M ↔ intervalLineGraph M := by
  exact FlatRecognition.separation_interval M two simple

theorem anchored_graph {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    Flat (oppositeTaxa M) ↔ intervalLineGraph M := by
  exact FlatRecognition.anchored_graph M two simple

theorem cycle_obstruction (k : ℕ) (large : 4 ≤ k) :
    ¬ Flat (oppositeTaxa (cycleIncidence k)) ∧
    ∀ e, Flat (oppositeTaxa (removeEdge (cycleIncidence k) e)) := by
  exact FlatRecognition.cycle_obstruction k large

theorem radon_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α)
    (flatLaw : completionLaw ι α) (rankLaw : circuitLaw α) :
    Flat M ↔ ∃ S, circuitWitness M S := by
  exact FlatRecognition.radon_characterization M h large flatLaw rankLaw

theorem deficit_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α)
    (flatLaw : completionLaw ι α) (walls : wallLaw α) :
    let topes := fullSigns M
    let d := (Fintype.card α).choose 2 - (topes.card-2)/2
    Flat M ↔ ∃ S, addTopes d topes S ∧ fullTest S := by
  exact FlatRecognition.deficit_characterization M h large flatLaw walls

theorem slash_characterization {ι α : Type} [Fintype ι] (M : Matrix ι α) :
    unsignedFree M ↔ SlashFree M :=
  FlatRecognition.slash_characterization M

theorem normalize {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] (M : Matrix ι α) :
    (∃ s, unsignedFree (orient M s)) ↔ ∃ a, SlashFree (atTaxon M a) :=
  FlatRecognition.normalize M

theorem polynomial_reduction {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M) : Flat M ↔ ∃ a, SlashFree (atTaxon M a) :=
  FlatRecognition.polynomial_reduction M h

theorem slash_obstruction {ι α : Type} (M : Matrix ι α) (h : SlashFree M) : unobstructed M :=
  FlatRecognition.slash_obstruction M h

theorem linked_test {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M)
    (hh : ∀ N : Matrix ι α, unobstructed N → SlashFree N) :
    Flat M ↔ ∃ a, unobstructed (atTaxon M a) :=
  FlatRecognition.linked_test M h hh

theorem circuit_test {ι α : Type} [DecidableEq α] (M : Matrix ι α) (S : Finset (Circuit α)) :
    circuitWitness M S ↔ uniformCircuits S ∧ ∀ i, orthogonal S (M i) :=
  FlatRecognition.circuit_test M S

theorem extend_path {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T U : Finset (Finset α)} (c : complementClosed T) (conn : wallConnected T)
    (seed : ∅ ∈ U) (sub : U ⊆ T) (cl : complementClosed U) :
    ∃ d, T.card = U.card + 2*d ∧ addTopes d U T :=
  FlatRecognition.extend_path c conn seed sub cl

end FlatRecognitionChallenge
