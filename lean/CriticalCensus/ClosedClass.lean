module

public import CriticalCensus.Subnetwork

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem restricted_pow {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hR : Closed M (Set.range e)) (n : ℕ) (i j : Fin r) :
    ((restricted M e)^n) i j = (M^n) (e i) (e j) := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, e.injective.eq_iff]
  | succ n ih =>
    rw [pow_succ', pow_succ' M, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro k hk
      rw [hR (e i) (Set.mem_range_self i) k hk, zero_mul]
    · intro k
      rw [ih k]
      rfl

/-- **Lemma 13** (`lem:class`). Existence of a closed irreducible class. -/
theorem closed_class_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M) :
    ∃ (d : ℕ) (e : Fin (d+1) ↪ Fin q), Closed M (Set.range e) ∧
      IrreducibleChannel (restricted M e) := by
  classical
  let R (i : Fin q) := Finset.univ.filter (fun j => ∃ n : ℕ, 0 < (M^n) i j)
  have hR (i j : Fin q) : j ∈ R i ↔ ∃ n : ℕ, 0 < (M^n) i j := by simp [R]
  have hpow (n : ℕ) (i j : Fin q) : 0 ≤ (M^n) i j :=
    Matrix.nonneg_of_mem_rowStochastic (pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hM) n)
  have htrans {i j : Fin q} (hj : j ∈ R i) : R j ⊆ R i := by
    intro k hk
    obtain ⟨m, hm⟩ := (hR i j).mp hj
    obtain ⟨n, hn⟩ := (hR j k).mp hk
    refine (hR i k).mpr ⟨m+n, ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hpow m i l) (hpow n l k))
      ⟨j, Finset.mem_univ _, mul_pos hm hn⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun i => (R i).card)
    Finset.univ_nonempty
  have hfixed {i : Fin q} (hi : i ∈ R a) : R i = R a :=
    Finset.eq_of_subset_of_card_le (htrans hi) (ha i (Finset.mem_univ i))
  have haa : a ∈ R a := (hR a a).mpr ⟨0, by simp⟩
  have hpos : 0 < (R a).card := Finset.card_pos.mpr ⟨a, haa⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := ((R a).orderEmbOfFin hd).toEmbedding
  have he : Set.range e = (R a : Set (Fin q)) := (R a).range_orderEmbOfFin hd
  have hclosed : Closed M (Set.range e) := by
    rw [he]
    intro i hi j hj
    by_contra h
    have hij : 0 < M i j := (hM.1 i j).lt_of_ne (Ne.symm h)
    exact hj (htrans hi ((hR i j).mpr ⟨1, by rwa [pow_one]⟩))
  refine ⟨d, e, hclosed, fun i j => ?_⟩
  have hmem (k : Fin (d+1)) : e k ∈ R a := by
    change e k ∈ (R a : Set (Fin q))
    rw [← he]
    exact Set.mem_range_self k
  have hj : e j ∈ R (e i) := by rw [hfixed (hmem i)]; exact hmem j
  obtain ⟨n, hn⟩ := (hR (e i) (e j)).mp hj
  exact ⟨n, by rw [restricted_pow hclosed]; exact hn⟩

end CriticalCensus
