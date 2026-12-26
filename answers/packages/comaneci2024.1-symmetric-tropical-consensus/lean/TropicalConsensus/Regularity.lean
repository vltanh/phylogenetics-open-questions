module

public import TropicalConsensus.Projection

@[expose] public section

namespace TropicalConsensus

open Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma consensus_peak (U : MaxPlusSet ι) (v : σ → ι → ℝ)
    (hv : ∀ s, v s ∈ U.carrier) : peak (consensus U v) = 0 := by
  have hc := consensus_spec U v hv
  have hle : peak (consensus U v) ≤ 0 := peak_le (fun i => hc.1.2.2 i)
  let z := shift (consensus U v) (-peak (consensus U v))
  have hz : z ∈ U.carrier ∧ IsFW v z ∧ z ≤ 0 := by
    refine ⟨U.shift_mem hc.1.1 _, hc.1.2.1.shift _, fun i => ?_⟩
    have h := le_peak (consensus U v) i
    dsimp [z, shift]
    linarith
  have hzle := hc.2 hz
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hzle i
  dsimp [z, shift] at hi
  linarith

lemma eq_of_tropicalDist_zero_of_peak_eq {x y : ι → ℝ}
    (hd : tropicalDist x y = 0) (hp : peak x = peak y) : x = y := by
  let A := peak (fun i => x i - y i)
  have he : x = shift y A := by
    funext i
    have h₁ := le_peak (fun i => x i - y i) i
    have h₂ := le_peak (fun i => y i - x i) i
    dsimp [shift, A]
    unfold tropicalDist at hd
    linarith
  have hA : A = 0 := by
    rw [he, peak_shift] at hp
    linarith
  funext i
  have hi := congrFun he i
  change x i = y i + A at hi
  simpa only [hA, add_zero] using hi

/-- Unanimity, with the canonical normalization `max xᵢ = 0`. -/
theorem consensus_unanimity (U : MaxPlusSet ι) (u : ι → ℝ)
    (hu : u ∈ U.carrier) (hn : peak u = 0) :
    consensus U (fun _ : σ => u) = u := by
  let v : σ → ι → ℝ := fun _ => u
  have hc := consensus_spec U v (fun _ => hu)
  have hzero : loss v u = 0 := by simp [loss, v]
  have hcle : loss v (consensus U v) ≤ 0 := by simpa [hzero] using hc.1.2.1 u
  obtain ⟨s⟩ := ‹Nonempty σ›
  have hdle := (tropicalDist_le_loss v (consensus U v) s).trans hcle
  have hd : tropicalDist (consensus U v) u = 0 :=
    le_antisymm hdle (tropicalDist_nonneg _ _)
  apply eq_of_tropicalDist_zero_of_peak_eq hd
  rw [consensus_peak U v (fun _ => hu), hn]

lemma peak_reindex (x : ι → ℝ) (e : Equiv.Perm ι) :
    peak (fun i => x (e i)) = peak x := by
  apply le_antisymm
  · exact peak_le (fun i => le_peak x (e i))
  · apply peak_le
    intro i
    simpa using le_peak (fun j => x (e j)) (e.symm i)

lemma tropicalDist_reindex (x y : ι → ℝ) (e : Equiv.Perm ι) :
    tropicalDist (fun i => x (e i)) (fun i => y (e i)) = tropicalDist x y := by
  exact congrArg₂ (· + ·) (peak_reindex (fun i => x i - y i) e)
    (peak_reindex (fun i => y i - x i) e)

lemma loss_reindex (v : σ → ι → ℝ) (x : ι → ℝ) (e : Equiv.Perm ι) :
    loss (fun s i => v s (e i)) (fun i => x (e i)) = loss v x := by
  simp [loss, tropicalDist_reindex]

lemma IsFW.reindex {v : σ → ι → ℝ} {x : ι → ℝ} (hx : IsFW v x)
    (e : Equiv.Perm ι) : IsFW (fun s i => v s (e i)) (fun i => x (e i)) := by
  intro y
  have h := hx (fun i => y (e.symm i))
  rw [← loss_reindex v x e] at h
  have he := loss_reindex v (fun i => y (e.symm i)) e
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  exact h

lemma loss_anonymous (v : σ → ι → ℝ) (e : Equiv.Perm σ) (x : ι → ℝ) :
    loss (fun s => v (e s)) x = loss v x := by
  exact Equiv.sum_comp e (fun s => tropicalDist x (v s))

/-- Reordering a sample cannot change its canonical consensus. -/
theorem consensus_anonymity (U : MaxPlusSet ι) (v : σ → ι → ℝ)
    (hv : ∀ s, v s ∈ U.carrier) (e : Equiv.Perm σ) :
    consensus U (fun s => v (e s)) = consensus U v := by
  have ha := consensus_spec U (fun s => v (e s)) (fun s => hv (e s))
  have hb := consensus_spec U v hv
  have he : ∀ x, IsFW (fun s => v (e s)) x ↔ IsFW v x := by
    intro x
    simp only [IsFW, loss_anonymous]
  apply le_antisymm
  · exact hb.2 ⟨ha.1.1, (he _).1 ha.1.2.1, ha.1.2.2⟩
  · exact ha.2 ⟨hb.1.1, (he _).2 hb.1.2.1, hb.1.2.2⟩

/-- Coordinate symmetries preserving the domain commute with consensus. -/
theorem consensus_neutrality (U : MaxPlusSet ι) (v : σ → ι → ℝ)
    (hv : ∀ s, v s ∈ U.carrier) (e : Equiv.Perm ι)
    (hU : ∀ x, x ∈ U.carrier ↔ (fun i => x (e i)) ∈ U.carrier) :
    consensus U (fun s i => v s (e i)) = fun i => consensus U v (e i) := by
  have hb := consensus_spec U v hv
  have ha := consensus_spec U (fun s i => v s (e i))
    (fun s => (hU _).1 (hv s))
  apply le_antisymm
  · let y := consensus U (fun s i => v s (e i))
    have hmy : (fun i => y (e.symm i)) ∈ U.carrier := by
      apply (hU _).2
      simpa only [Equiv.symm_apply_apply] using ha.1.1
    have hfy : IsFW v (fun i => y (e.symm i)) := by
      have h := ha.1.2.1.reindex e.symm
      simpa only [Equiv.apply_symm_apply] using h
    have hy := hb.2 ⟨hmy, hfy, fun i => ha.1.2.2 (e.symm i)⟩
    intro i
    simpa [y] using hy (e i)
  · exact ha.2 ⟨(hU _).1 hb.1.1, hb.1.2.1.reindex e,
      fun i => hb.1.2.2 (e i)⟩

/-- The second optimization is a scalar linear objective with one unique optimizer. -/
theorem greatestFW_unique_sum_maximizer (v : σ → ι → ℝ) {x : ι → ℝ}
    (hx : IsFW v x) (hx0 : x ≤ 0)
    (hmax : ∀ y, IsFW v y → y ≤ 0 → (∑ i, y i) ≤ ∑ i, x i) :
    x = greatestFW v := by
  have hg := greatestFW_spec v
  have hle := hg.2 ⟨hx, hx0⟩
  have hsum := hmax _ hg.1.1 hg.1.2
  apply le_antisymm hle
  intro i
  by_contra h
  have hlt : x i < greatestFW v i := lt_of_not_ge h
  have hsumlt : (∑ j, x j) < ∑ j, greatestFW v j := by
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  linarith

end TropicalConsensus
