module

public import CompatibleCuts.Main
public import CompatibleCuts.Extensions

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [LinearOrder V]

private theorem count_hits {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ e ∈ s, indicator (p e) := by
  calc
    _ = ∑ _e ∈ s.filter p, (1 : ℕ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases h : p e <;> simp [indicator, h]

theorem destination_card (E : Finset (V × V)) (hE : SimpleEdges E) (v : V) :
    (destinations E v).card = degree E v := by
  classical
  simp only [destinations, degree, count_hits, sum_inputTriplets E hE]
  apply sum_congr rfl
  intro e he
  have hne := (hE e he).ne
  by_cases h : v = e.1 <;> by_cases g : v = e.2 <;> simp_all [indicator]

theorem tag_load (E T : Finset (V × V)) (hE : SimpleEdges E) (v : V) (b : Bool) :
    taggedLoad T E v b =
      degree E v + ((destinations E v).filter (fun e => b = decide (e ∈ T))).card := by
  classical
  rw [← (occurrences_exact E hE v).2, taggedLoad, occurrence]
  simp only [destinations, filter_filter, count_hits, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hne : e.1 ≠ e.2 := by
    rcases mem_union.mp he with h | h
    · exact (hE _ h).ne
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
      exact (hE f hf).ne.symm
  by_cases hx : v = e.1 <;> by_cases hy : v = e.2 <;> simp_all [indicator]

theorem balanced_tags (E : Finset (V × V)) (hE : SimpleEdges E) :
    ∃ T : Finset (V × V), ∀ (v : V) (b : Bool),
      taggedLoad T E v b ≤ degree E v + (degree E v + 1) / 2 := by
  classical
  have part (v : V) : ∃ t ⊆ destinations E v, t.card = degree E v / 2 := by
    apply exists_subset_card_eq
    rw [destination_card E hE]
    omega
  choose g hsub hsize using part
  let T := (inputTriplets E).filter fun e => e ∈ g e.2
  refine ⟨T, fun v b => ?_⟩
  have yes : ((destinations E v).filter (fun e => true = decide (e ∈ T))) = g v := by
    ext e
    rw [mem_filter, eq_comm (a := true), decide_eq_true_eq]
    constructor
    · rintro ⟨m, he⟩
      have hv := (mem_filter.mp m).2
      rw [hv]
      exact (mem_filter.mp he).2
    · intro he
      have m := hsub v he
      refine ⟨m, mem_filter.mpr ⟨(mem_filter.mp m).1, ?_⟩⟩
      rwa [← (mem_filter.mp m).2]
  rw [tag_load E T hE]
  have sum := card_filter_add_card_filter_not (s := destinations E v)
    (fun e => true = decide (e ∈ T))
  rw [yes, hsize, destination_card E hE] at sum
  cases b
  · have flip (p : Bool) : (¬ true = p) ↔ false = p := by cases p <;> simp
    simp only [flip] at sum
    omega
  · rw [yes, hsize]
    omega

theorem tagged_inputs (T E : Finset (V × V)) (hE : SimpleEdges E) (H : Hierarchy V) :
    let triples := (inputTriplets E).image fun e =>
      ((e.1, false), (e.1, true), (e.2, decide (e ∈ T)))
    triples.card = 2 * E.card ∧
    (∑ r ∈ triples, indicator (Displays H r.1 r.2.1 r.2.2)) = taggedScore T H E := by
  let write := fun e : V × V => ((e.1, false), (e.1, true), (e.2, decide (e ∈ T)))
  have inj : Function.Injective write := by
    intro e f h
    exact congrArg (fun r : Taxon V × Taxon V × Taxon V => (r.1.1,r.2.2.1)) h
  constructor
  · rw [card_image_of_injective _ inj, inputTriplets_card E hE]
  · rw [sum_image (fun _ _ _ _ h => inj h), sum_inputTriplets E hE]
    rfl

end CompatibleCuts
