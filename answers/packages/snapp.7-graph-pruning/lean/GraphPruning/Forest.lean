module

public import GraphPruning.Pass

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

variable {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) (z : ↥(detached g) → Bool)

theorem paired_step (v : Fin n) (x : Fin n → Bool) :
    (∏ c, front g obs z v.val x c) + (∏ c, front g obs z v.val (toggle v x) c) =
      ∏ c, front g obs z (v.val + 1) x c := by
  rw [before, before, after, same_rest, ← mul_add, same_weight g z v v x _ le_rfl]
  congr 1
  rw [show toggle v x v = !(x v) by simp [toggle]]
  simp only [weightAt, front, Nat.lt_add_one, ↓reduceIte]
  cases h : parentRule g z v with
  | none =>
    cases x v <;> simp [meanBit, bern] <;> ring
  | some pf =>
    obtain ⟨p,f⟩ := pf
    have := rises g z v p f h
    have hp : ¬p.val < v.val + 1 := by omega
    cases hx : x v <;> cases hy : f (x p) <;> simp [hp,hy,evidenceWeight]

theorem frontier (k : ℕ) (hk : k ≤ n) :
    (∑ x : Fin n → Bool, ∏ c, front g obs z k x c) =
    2^k * ∑ x : Fin n → Bool, ∏ c, front g obs z 0 x c := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v : Fin n := ⟨k,hk⟩
    let F := fun (x : Fin n → Bool) => ∏ c, front g obs z k x c
    have ht : (∑ x, F (toggle v x)) = ∑ x, F x :=
      Equiv.sum_comp ((involutive_toggle v).toPerm _) F
    have hi : (∑ x, F x) = 2^k * ∑ x : Fin n → Bool, ∏ c, front g obs z 0 x c :=
      ih (by omega)
    calc
      _ = ∑ x, (F x + F (toggle v x)) := sum_congr rfl fun x _ =>
        (paired_step g obs z v x).symm
      _ = _ := by rw [sum_add_distrib, ht, hi, pow_succ]; ring

theorem fixed_pruning :
    forestMass g obs z = ∑ x : Fin n → Bool, ∏ c, front g obs z 0 x c := by
  have hs (x : Fin n → Bool) : (∏ c, front g obs z n x c) = forestMass g obs z := by
    apply prod_congr rfl
    intro c _
    simp only [front, c.isLt, ↓reduceIte, parentRule, sourceBias]
    cases g.gate c with
    | root p => rfl
    | copy p => simp [p.isLt]
    | select p q d => simp [p.isLt]
  have h := frontier g obs z n le_rfl
  simp only [hs, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) h

theorem restore_edges (x : Fin n → Bool) (v : Fin n) :
    front g obs (fun i => x i) 0 x v =
    evidenceWeight (obs v = none ∨ obs v = some (x v)) * gateWeight g x v := by
  have hl : localEvidence g obs (fun i => x i) v (x v) =
      evidenceWeight (obs v = none ∨ obs v = some (x v)) := by
    simp [localEvidence,evidenceWeight]
  simp only [front, Nat.not_lt_zero, ↓reduceIte, hl, weightAt, gateWeight, parentRule, sourceBias]
  cases h : g.gate v with
  | root p | copy p => rfl
  | select p q d =>
    have hq : q ∈ detached g := mem_biUnion.mpr ⟨v, mem_univ v, by simp [h]⟩
    simp [hq]

theorem incompatible (x : Fin n → Bool) (hne : z ≠ fun i : ↥(detached g) => x i.val) :
    (∏ v, front g obs z 0 x v) = 0 := by
  have h : ∃ i, z i ≠ x i.val := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i.val) (by
    simp [front, localEvidence, i.property, evidenceWeight, hi])

theorem forest_pruning {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) :
    (∑ fixed : ↥(detached g) → Bool, forestMass g obs fixed) = mass g obs := by
  simp_rw [fixed_pruning]
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (fun i : ↥(detached g) => x i)]
  · exact prod_congr rfl fun v _ => restore_edges g obs x v
  · exact fun z _ h => incompatible g obs z x h
  · simp

end GraphPruning.Proof
