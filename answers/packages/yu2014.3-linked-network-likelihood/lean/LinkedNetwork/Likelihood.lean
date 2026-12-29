module

public import LinkedNetwork.Compose
public import LinkedNetwork.Root
public import LinkedNetwork.Network

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {n b v : ℕ}

lemma mean_nonneg (w : Settings n b v) (i : Fin v) (p : Vertex v) :
    0 ≤ mean w i p := mul_nonneg (clock_pos w.dna).le (w.nonneg i p)

lemma phase_sound (w : Settings n b v) (a : Action n v) : (phase w a).sound := by
  cases a with
  | route i _ _ _ => exact coin_law (w.valid i) _ _
  | shift _ _ => exact move_law _
  | travel i p => exact ⟨mean_nonneg w i p, jump_law _ _⟩

lemma plan_sound (N : Network n v) (w : Settings n b v) : sound (plan N w) := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  exact phase_sound w a

lemma full_law (N : Network n v) (w : Settings n b v) (Y : Data n) (m k : ℕ) :
    Law (approxPlan m (plan N w)) ∧ unitPay (exactPlan (plan N w) (infinity w.dna Y)) ∧
    ∀ S, |exactPlan (plan N w) (infinity w.dna Y) S -
      approxPlan m (plan N w) (steps (root w.dna) k (observed Y)) S| ≤ radius N w m k := by
  obtain ⟨a,h⟩ := Proof.ancestral w.dna Y k
  exact Proof.compose (plan_sound N w) a h m

/-- `thm:likelihood` For any network, the finite score has absolute error at most the explicit radius. -/
theorem Proof.certificate {n b v : ℕ} (N : Network n v) (w : Settings n b v) (Y : Data n)
    (m k : ℕ) : likelihood N w Y ∈ Set.Icc (0:ℝ) 1 ∧
    |likelihood N w Y - score N w Y m k| ≤ radius N w m k ∧
    Filter.Tendsto (fun j => radius N w j j) Filter.atTop (nhds 0) := by
  obtain ⟨_,a,h⟩ := full_law N w Y m k
  refine ⟨a (start N),h (start N),?_⟩
  have hs := (Proof.absorption w.dna 0 (start N)).2
  simpa only [radius, add_zero] using (Proof.budget_limit (plan N w)).add hs

lemma score_limit (N : Network n v) (w : Settings n b v) (Y : Data n) :
    Tendsto (fun j => score N w Y j j) atTop (𝓝 (likelihood N w Y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Proof.certificate N w Y 0 0).2.2 (fun _ => norm_nonneg _)
  intro j
  dsimp only
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (Proof.certificate N w Y j j).2.1

lemma terminal_mass (F : Op (State n)) (h : Law F) (S : State n) :
    ∑ Y, F (observed Y) S = 1 := by
  have h1 : (fun T : State n => ∑ Y, observed Y T) = (fun _ => (1:ℝ)) := by
    funext T
    simp [observed]
  rw [← h.sum, h1, h.const]

/-- `thm:mass` Every finite evaluation and its exact limit assign total mass one to alignments. -/
theorem Proof.mass {n b v : ℕ} (N : Network n v) (w : Settings n b v) (m k : ℕ) :
    (∀ Y, score N w Y m k ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ Y, score N w Y m k) = 1 ∧ (∑ Y, likelihood N w Y) = 1 := by
  have law := fun m k =>
    (full_law N w (fun _ => 0) m k).1.comp ((root_law w.dna).iter k)
  have h : ∀ m k, (∑ Y, score N w Y m k) = 1 :=
    fun n k => terminal_mass _ (law n k) (start N)
  refine ⟨fun Y => (law m k).unit (observed_range Y) (start N),h m k,?_⟩
  have e := tendsto_finsetSum univ (fun Y _ => score_limit N w Y)
  simp only [h] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

end
end LinkedNetwork
