module

public import MedianBarrier.Stability
public import MedianBarrier.FiniteBound

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

theorem sharp_hub {n p a : ℕ} (ha : 1 ≤ a) :
    sharpStar a ([.hub] : List (Letter n p)) = n*(a+1) := by
  simp [sharpStar,sharp_singleton ha,sharp]

theorem sharp_leaf {n p a : ℕ} (ha : 1 ≤ a) (j : Fin n) :
    sharpStar a ([.leaf j] : List (Letter n p)) = 2*(n-1)*a := by
  have h := sum_zero_at univ j (2*a)
  simp only [sharpStar,sharp_singleton ha]
  simpa [sharp,mul_assoc,mul_comm,mul_left_comm] using h

theorem sharp_decoy {n p a : ℕ} (ha : 1 ≤ a) (S : Block n p) (hn : p ≤ n) :
    sharpStar a [.decoy S] = (n+2*(n-p))*a := by
  have h := sum_membership S.val a (3*a)
  simp only [sharpStar,sharp_singleton ha,sharp,reduceCtorEq,↓reduceIte]
  rw [h,S.property]
  calc
    a*p+3*a*(n-p) = (p+(n-p)+2*(n-p))*a := by ring
    _ = _ := by rw [Nat.add_sub_of_le hn]

theorem sharp_pool_value {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n) :
    (∀ w : List (Letter n p), Generated a w → finiteBound n p*a ≤ sharpStar a w) ∧
    (∃ w : List (Letter n p), SharpPool a w ∧ sharpStar a w = finiteBound n p*a) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := (iterated_pool_exact ha hp hn w).mp hw
    cases x with
    | hub => exact False.elim (hx rfl)
    | leaf j =>
      rw [sharp_leaf ha]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
    | decoy S =>
      rw [sharp_decoy ha S hn]
      exact Nat.mul_le_mul_right _ (min_le_right _ _)
  · unfold finiteBound
    by_cases h : 2*(n-1) ≤ n+2*(n-p)
    · let i : Fin n := ⟨0,by omega⟩
      rw [min_eq_left h]
      exact ⟨[.leaf i],(sharp_pool_exact ha hp hn _).mpr ⟨.leaf i,by simp,rfl⟩,
        sharp_leaf ha i⟩
    · obtain ⟨S,_⟩ := extend_to_block (∅ : Finset (Fin n)) (by simp) hn
      rw [min_eq_right (le_of_not_ge h)]
      exact ⟨[.decoy S],(sharp_pool_exact ha hp hn _).mpr ⟨.decoy S,by simp,rfl⟩,
        sharp_decoy ha S hn⟩

theorem sharp_optimum {n p a : ℕ} (hp : 2 ≤ p) (hn : p < n) (ha : n < a)
    (w : List (Letter n p)) :
    n*(a+1) ≤ sharpStar a w ∧ (sharpStar a w = n*(a+1) ↔ w = [.hub]) := by
  have ha' : 1 ≤ a := by omega
  by_cases hw : w = [.hub]
  · simp [hw,sharp_hub ha']
  have ht : n*(a+1) < sharpStar a w := by
    by_cases h : w.length = 1
    · have hc : n+1 ≤ finiteBound n p := by unfold finiteBound; omega
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
      have hpool := (sharp_pool_exact ha' hp hn.le [x]).mpr
        ⟨x,fun hx => hw (by rw [hx]),rfl⟩
      have hh := (sharp_pool_value ha' hp hn.le).1 [x] (.seed hpool)
      exact lt_of_lt_of_le (show n*(a+1)<(n+1)*a by nlinarith)
        ((Nat.mul_le_mul_right a hc).trans hh)
    · have hle : n*(3*a) ≤ sharpStar a w := by
        simpa [sharpStar] using sum_le_sum (s := (univ : Finset (Fin n)))
          (fun i _ => nonsingleton_edit_lower (sharp a) (3*a) w (.leaf i) h)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hle
  exact ⟨ht.le,iff_of_false ht.ne' hw⟩

theorem finite_witness (n p q : ℕ) (hp : 2 ≤ p) (hn : p < n) (hq : 1 ≤ q) :
    ∃ a, n < a ∧ IsMetricScoring (@sharpSymbol n p a) ∧
      (∀ w : List (Letter n p),
        sharpStar a ([.hub] : List (Letter n p)) ≤ sharpStar a w ∧
          (sharpStar a w = sharpStar a ([.hub] : List (Letter n p)) ↔ w = [.hub])) ∧
      (∀ w : List (Letter n p), Generated a w →
        (q*finiteBound n p-1) * sharpStar a ([.hub] : List (Letter n p)) < q*n*sharpStar a w) := by
  let a := n + q*finiteBound n p
  have hk : 0 < finiteBound n p := by unfold finiteBound; omega
  have hb : 0 < q*finiteBound n p := Nat.mul_pos hq hk
  have ha : n < a := by unfold a; omega
  have ha' : 1 ≤ a := by omega
  refine ⟨a,ha,sharp_is_metric _ ha',fun w => ?_,fun w hw => ?_⟩
  · rw [sharp_hub ha']
    exact sharp_optimum hp hn ha w
  · rw [sharp_hub ha']
    have hle := (sharp_pool_value ha' hp hn.le).1 w hw
    have hsub : (q*finiteBound n p-1)*(a+1) < q*finiteBound n p*a := by
      have h' : q*finiteBound n p < a := by unfold a; omega
      have h'' : q*finiteBound n p-1+1=q*finiteBound n p := by omega
      nlinarith only [h',congrArg (fun z => z*a) h'']
    calc
      _ = n*((q*finiteBound n p-1)*(a+1)) := by ring
      _ < n*(q*finiteBound n p*a) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
      _ = q*n*(finiteBound n p*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hle

end

end MedianBarrier
