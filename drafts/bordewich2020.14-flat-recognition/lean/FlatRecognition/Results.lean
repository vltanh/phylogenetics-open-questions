module

public import FlatRecognition.Defs

public section
namespace FlatRecognition

theorem simultaneous_flip {α : Type} (w : List α) (u v : α → Bool) :
    pairOK w (fun x => !(u x)) (fun x => !(v x)) ↔ pairOK w u v := by
  simp [pairOK]

theorem parity_equivalence {ι α : Type} (M : Matrix ι α) (w : List α) (s : ι → Bool) :
    freeAt (orient M s) w ↔ ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  sorry

theorem orientation_count {ι α : Type} [Fintype ι] (M : Matrix ι α) (w : List α)
    (feasible : ∃ s, freeAt (orient M s) w) :
    Nat.card {s : ι → Bool // freeAt (orient M s) w} = 2^(componentCount M w) := by
  sorry

theorem geometric_bridge {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ s, unsignedFree (orient M s) := by
  sorry

theorem order_certificate {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ w, isOrder w ∧ ∃ s : ι → Bool,
      ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  rw [geometric_bridge M h]
  constructor
  · rintro ⟨s,w,ho,hf⟩
    exact ⟨w,ho,s,(parity_equivalence M w s).mp hf⟩
  · rintro ⟨w,ho,s,hf⟩
    exact ⟨s,w,ho,(parity_equivalence M w s).mpr hf⟩

/-- Keszegh–Pálvölgyi Proposition 2.16, in the matrix representation. -/
theorem dual_free {ι α : Type} [Fintype ι] [Fintype α] (M : Matrix ι α) :
    unsignedFree M ↔ unsignedFree (transpose M) := by
  sorry

theorem opposite_proper {ι α : Type} (M : Matrix ι α) : proper (oppositeTaxa M) := by
  intro i
  exact ⟨⟨Sum.inl true,rfl⟩,⟨Sum.inl false,rfl⟩⟩

theorem opposite_characterization {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) : Flat (oppositeTaxa M) ↔ unsignedFree M := by
  sorry

theorem graph_separation {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    unsignedFree M ↔ separated M := by
  sorry

/-- Basavaraju et al., Theorem 3, concerning simple graphs. -/
theorem separation_interval {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    separated M ↔ intervalLineGraph M := by
  sorry

theorem anchored_graph {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    Flat (oppositeTaxa M) ↔ intervalLineGraph M := by
  exact (opposite_characterization M).trans
    ((graph_separation M two simple).trans (separation_interval M two simple))

theorem cycle_obstruction (k : ℕ) (large : 4 ≤ k) :
    ¬ Flat (oppositeTaxa (cycleIncidence k)) ∧
    ∀ e, Flat (oppositeTaxa (removeEdge (cycleIncidence k) e)) := by
  sorry

theorem radon_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α) :
    Flat M ↔ ∃ S, circuitWitness M S := by
  sorry

theorem deficit_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α) :
    let topes := fullSigns M
    let d := (Fintype.card α).choose 2 - (topes.card-2)/2
    Flat M ↔ ∃ S, addTopes d topes S ∧ fullTest S := by
  sorry

end FlatRecognition
