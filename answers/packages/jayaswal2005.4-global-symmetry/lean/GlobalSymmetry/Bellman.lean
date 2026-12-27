import GlobalSymmetry.Defs

noncomputable section

open scoped Classical

namespace GlobalSymmetry
open scoped BigOperators
variable {S : Type} [DecidableEq S]

lemma minimum_le (d : Finset S) (hd : d.Nonempty) (f : S → ℚ)
    (a : S) (ha : a ∈ d) : minimum d hd f ≤ f a := by
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

lemma minimum_attained (d : Finset S) (hd : d.Nonempty) (f : S → ℚ) :
    ∃ a ∈ d, f a = minimum d hd f := by
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

lemma head_mem (p : Problem S) (x : Config p) : head p x ∈ domain p := by
  cases p with
  | node d hd u n edge child => exact x.1.2

/-- Bellman lower bound for the actual recursively computed table. -/
theorem value_lower (p : Problem S) (x : Config p) :
    value p (head p x) ≤ energy p x := by
  induction p with
  | node d hd u n edge child ih =>
    rcases x with ⟨a, xs⟩
    dsimp only [head, value, energy]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i hi
    calc
      minimum (domain (child i)) (domain_nonempty (child i))
          (fun b => edge i a.val b + value (child i) b) ≤
          edge i a.val (head (child i) (xs i)) + value (child i) (head (child i) (xs i)) :=
        minimum_le _ _ _ _ (head_mem _ _)
      _ ≤ edge i a.val (head (child i) (xs i)) + energy (child i) (xs i) :=
        add_le_add_right (ih i (xs i)) _

/-- Backtracking attains every admissible root-state table entry. -/
theorem value_attained (p : Problem S) (a : S) (ha : a ∈ domain p) :
    ∃ x : Config p, head p x = a ∧ energy p x = value p a := by
  induction p generalizing a with
  | node d hd u n edge child ih =>
    choose b hb hmin using fun i : Fin n =>
      minimum_attained (domain (child i)) (domain_nonempty (child i))
        (fun b => edge i a b + value (child i) b)
    choose xs hhead henergy using fun i : Fin n => ih i (b i) (hb i)
    refine ⟨(⟨a, ha⟩, xs), rfl, ?_⟩
    dsimp only [energy, value]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hhead i, henergy i, hmin i]

/-- Global minimum, with a literal configuration attaining it. -/
theorem bellman_exact (p : Problem S) :
    (∀ x : Config p, optimum p ≤ energy p x) ∧
      ∃ x : Config p, energy p x = optimum p := by
  constructor
  · intro x
    exact (minimum_le _ _ _ _ (head_mem p x)).trans (value_lower p x)
  · obtain ⟨a, ha, hmin⟩ := minimum_attained (domain p) (domain_nonempty p) (value p)
    obtain ⟨x, hx, he⟩ := value_attained p a ha
    exact ⟨x, he.trans hmin⟩

/-- The same theorem applies to every rooting, including asymmetric edge tables. -/
theorem all_root_exact {R : Type} (rooted : R → Problem S) :
    ∀ r, (∀ x : Config (rooted r), optimum (rooted r) ≤ energy (rooted r) x) ∧
      ∃ x : Config (rooted r), energy (rooted r) x = optimum (rooted r) := by
  intro r
  exact bellman_exact (rooted r)

/-- A table entry remains a valid Bellman entry when recomputed by removing one
incoming message from the common vertex total. This is the two-pass reuse identity. -/
theorem remove_incoming {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℚ) (i : I) : (∑ j, m j) - m i = (Finset.univ.erase i).sum m := by
  have h := Finset.sum_erase_add (s := Finset.univ) (f := m) (by simp : i ∈ Finset.univ)
  linarith


/-- Number of candidate additions in the two directed table evaluations per
edge. Domain sizes include the singleton domains at observed leaves. -/
theorem directed_work_bound {V E : Type} [Fintype E]
    (ends : E → V × V) (d : V → ℕ) (K : ℕ) (hK : ∀ v, d v ≤ K) :
    directedTableWork ends d ≤ 2 * Fintype.card E * K^2 := by
  calc
    directedTableWork ends d ≤ ∑ _e : E, 2 * K * K := by
      apply Finset.sum_le_sum
      intro e he
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hK (ends e).1)) (hK (ends e).2)
    _ = 2 * Fintype.card E * K^2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, pow_two]
      ring

end GlobalSymmetry
