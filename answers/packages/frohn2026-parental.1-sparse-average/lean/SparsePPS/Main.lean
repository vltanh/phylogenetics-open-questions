module

public import SparsePPS.Trial
public import SparsePPS.Sharp
public import SparsePPS.Optimum
public import SparsePPS.Fitch

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

private lemma min_vector {N : Network} (cost : (ℕ → ℚ) → ℚ)
    (ext : ∀ p q : ℕ → ℚ, (∀ v ∈ upper N, p v = q v) → cost p = cost q) :
    ∃ p, ReducedFeasible N true p ∧ ∀ q, ReducedFeasible N true q → cost p ≤ cost q := by
  let vectors := Fintype.piFinset (fun _ : upper N => ({0,1} : Finset ℚ))
  let candidates := vectors.filter fun q => ReducedFeasible N true (onUpper N q)
  have fit (q : ℕ → ℚ) (hq : ReducedFeasible N true q) : (fun v : upper N => q v) ∈ candidates := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro v
      simpa only [mem_insert, mem_singleton] using (hq.1 v v.property).2.2 rfl
    constructor
    · intro v h
      rw [restrict_upper N q h]
      exact hq.1 _ h
    intro v h hl
    rw [restrict_upper N q h]
    exact hq.2 _ h hl
  have h : candidates.Nonempty := by
    let q := fun v => if N.state v then (1 : ℚ) else 0
    refine ⟨_, fit q ⟨?_, fun _ _ _ => rfl⟩⟩
    intro v _
    unfold q
    split <;> norm_num
  obtain ⟨p,hp,hmin⟩ := candidates.exists_min_image (fun y => cost (onUpper N y)) h
  refine ⟨_, (mem_filter.mp hp).2, fun q hq => ?_⟩
  exact (hmin _ (fit q hq)).trans_eq (ext _ _ (fun v hv => restrict_upper N q hv))

theorem native_minima (N : Network) (hN : Valid N) :
    ∃ f l i, FitchMinimum N f ∧ NativeMinimum N false l ∧ NativeMinimum N true i ∧
      f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  have best {b : Bool} (p : ℕ → ℚ) (hp : ReducedFeasible N b p)
      (hm : ∀ q, ReducedFeasible N b q → ReducedCost N p ≤ ReducedCost N q) :
      NativeMinimum N b (ReducedCost N p) := by
    exact ⟨⟨_, hN.lifted hp, hN.lift_cost hp⟩, fun a ha =>
      (hm _ (project_valid ha)).trans (hN.lower_bound ha)⟩
  obtain ⟨p,hp,hf⟩ := min_vector (N := N) (UpperCost N) (by
    intro p q he
    refine sum_congr rfl fun e h => ?_
    obtain ⟨_,hu,hv⟩ := mem_filter.mp h
    rw [he e.1 hu, he e.2 hv])
  obtain ⟨u,hu,_,hl⟩ := half_integral_optimum N hN
  obtain ⟨v,hv,hi⟩ := min_vector (N := N) (ReducedCost N) (fun _ _ => hN.cost_congr)
  have hF : FitchMinimum N (UpperCost N p) := ⟨⟨_, hp, rfl⟩, hf⟩
  exact ⟨_, _, _, hF, best _ hu hl, best _ hv hi, additive_bound N hN _ _ _ hF
    (best _ hu hl) (best _ hv hi)⟩

end SparsePPS
