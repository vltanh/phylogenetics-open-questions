module

public import VoteWeights.SumCuts
public import VoteWeights.Singleton
public import VoteWeights.CutsCross

@[expose] public noncomputable section

namespace VoteWeights

open Finset Filter
open scoped Classical Topology

def badMultiple {m : ℕ} (i : Fin 2) (t : ℝ) (G : Finset (Link m)) : Prop :=
  ∃ A ∈ (block m i).powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2),
    (cutWeight G (block m i) A : ℝ) ≤ t

lemma vote_multiple_limit {r : ℕ} (several : 2 ≤ r)
    (f : (m : ℕ) → Fin m → Option (Fin r)) (a b c ρ K : ℝ) (share : Fin r → ℝ)
    (t : ℕ → ℝ) (ha : 0 < a) (hc : 0 < c) (hr : 0 < ρ)
    (hk : c < K) (hK : degreeRate c K = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((univ.filter fun v => f m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (ht : ∃ C, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (good : ∀ i, K ≤ a * (ρ + share i))
    (hp : ∀ᶠ m in atTop, ∀ e ∈ pool (f m), edgeProb m a b e ∈ Set.Icc 0 1)
    (i : Fin 2) :
    Tendsto (fun m => chance (pool (f m)) (edgeProb m a b) (badMultiple i (t m)))
      atTop (𝓝 0) := by
  let N := fun m A => (cutPool (f m) (block m i) A).card
  obtain ⟨C, bound⟩ := rounding
  have mt := tendsto_natCast_atTop_atTop (R := ℝ)
  have sm (δ : ℝ) (hd : 0 < δ) : ∀ᶠ m in atTop, ∀ A ⊆ block m i, (A.card : ℝ) ≤ δ*m →
      (A.card : ℝ) * ((K/a-2*δ)*m) ≤ N m A := by
    filter_upwards [bound, (mt.const_mul_atTop hd).eventually (eventually_ge_atTop (2*C))]
      with m hm mpos
    intro A hA sz
    let H := univ.filter (fun v => f m v = none)
    let B := fun j => univ.filter (fun v => f m v = some j)
    have ne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨j, _, minj⟩ := exists_min_image univ (fun j => (B j).card) ne
    let D := H.card + (B j).card
    have dm : D ≤ m := by
      have sep : Disjoint H (B j) := by
        rw [disjoint_left]
        intro x hx hy
        have h := (mem_filter.mp hx).2
        have h' := (mem_filter.mp hy).2
        rw [h] at h'
        contradiction
      unfold D
      rw [← card_union_of_disjoint sep]
      simpa using card_le_univ (H ∪ B j)
    have dj (v) : D ≤ H.card + (B v).card := Nat.add_le_add_left (minj v (mem_univ v)) _
    have hb := card_cutPool_degree_bound (f m) hA dm dj
    have ar : (K/a-2*δ)*m ≤ ((D - A.card : ℕ) : ℝ) := by
      have hj : |((B j).card : ℝ) - share j * m| ≤ C := hm (some j)
      have h0 : |(H.card : ℝ) - ρ * m| ≤ C := hm none
      have gr := mul_le_mul_of_nonneg_right
        ((div_le_iff₀' ha).mpr (good j)) (Nat.cast_nonneg (α := ℝ) m)
      have hD : (D:ℝ) ≤ ((D - A.card : ℕ) : ℝ) + A.card := by exact_mod_cast
        (show D ≤ D - A.card + A.card by omega)
      rw [show (D:ℝ) = (H.card:ℝ) + (B j).card from Nat.cast_add _ _] at hD
      linarith [(abs_le.mp hj).1, (abs_le.mp h0).1]
    apply (mul_le_mul_of_nonneg_left ar (Nat.cast_nonneg A.card)).trans
    exact_mod_cast hb
  have lg : ∀ᶠ m in atTop, ∀ A ⊆ block m i, A.card ≤ m/2 →
      ρ/8 * (A.card : ℝ) * m ≤ N m A := by
    filter_upwards [bound, (mt.const_mul_atTop (show 0 < ρ/2 by positivity)).eventually
      (eventually_ge_atTop C)] with m hm mpos
    intro A hA sz
    let H := univ.filter (fun v => f m v = none)
    have h0 : |(H.card : ℝ) - ρ * m| ≤ C := hm none
    have h1 : ρ/2 * m ≤ H.card := by linarith [(abs_le.mp h0).1]
    have h2 : (A.card : ℝ) * H.card ≤ 4 * N m A := by
      exact_mod_cast card_cutPool_abstain_bound (f m) hA sz
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) A.card)]
  have all := multiple_cuts_limit Vert (fun m => block m i) (fun m => card_block m i)
    N a c K (ρ/8) ha hc hk (by positivity) hK t ht sm lg
  apply squeeze_zero' _ _ all
  · filter_upwards [hp] with m bnd using chance_nonneg _ _ bnd _
  · filter_upwards [hp] with m bnd
    unfold badMultiple
    refine (chance_union_le _ _ bnd _ (fun A G => (cutWeight G (block m i) A : ℝ) ≤ t m)).trans ?_
    apply sum_le_sum
    intro A hA
    exact (chance_cut_internal (f m) a b _ (mem_powerset.mp (mem_filter.mp hA).1)).le

end VoteWeights
