module

public import GeneratorGrowth.Ordered

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem output_le_two (c : Kind) : c.output ≤ 2 := by
  cases c <;> decide

def portSlot {t : V → Kind} (p : OutPort t) : Fin 2 :=
  ⟨p.2.val, lt_of_lt_of_le p.2.isLt (output_le_two (t p.1))⟩

def targets (t : V → Kind) (O : OrderedRaw V) (p : OutPort t) : V :=
  (O p.1 (portSlot p)).getD p.1

theorem target_observed {t : V → Kind} {O : OrderedRaw V} (h : Typed t O)
    (p : OutPort t) : O p.1 (portSlot p) = some (targets t O p) := by
  have hn : O p.1 (portSlot p) ≠ none := (h.2 _ _).mpr p.2.isLt
  cases ho : O p.1 (portSlot p) with
  | none => exact False.elim (hn ho)
  | some v => simp [targets, ho]

theorem targets_capacity {t : V → Kind} {O : OrderedRaw V} (h : Typed t O)
    (v : V) : Fintype.card {p : OutPort t // targets t O p = v} = (t v).input := by
  classical
  let E : {p : OutPort t // targets t O p = v} ≃
      ((u : V) × {j : Fin 2 // O u j = some v}) := {
    toFun := fun p => ⟨p.1.1, ⟨portSlot p.1, by
      rw [target_observed h, p.2]⟩⟩
    invFun := fun pair =>
      let j : Fin (t pair.1).output := ⟨pair.2.1.val, (h.2 _ _).mp (by
        rw [pair.2.2]
        simp)⟩
      ⟨⟨pair.1, j⟩, by
        have he := target_observed h (⟨pair.1, j⟩ : OutPort t)
        have hs : portSlot (⟨pair.1, j⟩ : OutPort t) = pair.2.1 := Fin.ext rfl
        rw [hs, pair.2.2] at he
        exact (Option.some.inj he).symm⟩
    left_inv := by intro p; apply Subtype.ext; apply Sigma.ext rfl; simp
    right_inv := by rintro ⟨u, j⟩; apply Sigma.ext rfl; simp }
  calc
    Fintype.card {p : OutPort t // targets t O p = v} =
        Fintype.card ((u : V) × {j : Fin 2 // O u j = some v}) := Fintype.card_congr E
    _ = ∑ u, Fintype.card {j : Fin 2 // O u j = some v} := Fintype.card_sigma
    _ = indegree (forget O) v := by simp [indegree, forget, Fintype.card_subtype]
    _ = (t v).input := h.1 v

theorem targets_injective {t : V → Kind} {O P : OrderedRaw V}
    (hO : Typed t O) (hP : Typed t P) (he : targets t O = targets t P) : O = P := by
  funext v j
  by_cases hj : j.val < (t v).output
  · let p : OutPort t := ⟨v, ⟨j.val, hj⟩⟩
    have hs : portSlot p = j := Fin.ext rfl
    have ho := target_observed hO p
    have hp := target_observed hP p
    rw [hs] at ho hp
    exact ho.trans ((congrArg some (congrFun he p)).trans hp.symm)
  · have ho : O v j = none := by
      by_contra hn
      exact hj ((hO.2 _ _).mp hn)
    have hp : P v j = none := by
      by_contra hn
      exact hj ((hP.2 _ _).mp hn)
    exact ho.trans hp.symm

theorem ordered_port_card {k : ℕ} (P : Ordered V k) :
    Fintype.card (OutPort P.1.1) = Fintype.card V + k - 1 := by
  classical
  have he : Fintype.card (OutPort P.1.1) = arcs (forget P.1.2) := by
    simp only [OutPort, Fintype.card_sigma, Fintype.card_fin, arcs]
    apply sum_congr rfl
    intro v _
    exact (typed_degrees P.2.1 v).2.symm
  rw [he]
  have h := (source_dimensions P.2.2).1
  omega

/-- Count all labelled ordered graphs by their four node types and an actual port matching. -/
theorem ordered_count (k : ℕ) :
    Fintype.card (Ordered V k) ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  classical
  let kindMap : Ordered V k → (V → Kind) := fun P => P.1.1
  have hfibre : ∀ t, Fintype.card {P : Ordered V k // kindMap P = t} ≤
      (Fintype.card V + k - 1).factorial := by
    intro t
    let Fiber := {P : Ordered V k // kindMap P = t}
    have htyped (P : Fiber) : Typed t P.1.1.2 := by
      have h := P.1.2.1
      change Typed (kindMap P.1) P.1.1.2 at h
      simpa only [P.2] using h
    let encode : Fiber → Assignments (A := OutPort t) (fun v => (t v).input) := fun P =>
      ⟨targets t P.1.1.2, fun v =>
        (card_eq_of_fintypes _ _).trans (targets_capacity (htyped P) v)⟩
    have henc : Function.Injective encode := by
      intro P Q heq
      have ht : P.1.1.1 = Q.1.1.1 := P.2.trans Q.2.symm
      have ho : P.1.1.2 = Q.1.1.2 := targets_injective (htyped P) (htyped Q)
        (congrArg Subtype.val heq)
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ht ho
    by_cases hn : Nonempty Fiber
    · obtain ⟨P⟩ := hn
      have hout : Fintype.card (OutPort t) = Fintype.card V + k - 1 := by
        have he := ordered_port_card P.1
        change Fintype.card (OutPort (kindMap P.1)) = _ at he
        simpa only [P.2] using he
      calc
        Fintype.card Fiber ≤
            Fintype.card (Assignments (A := OutPort t) (fun v => (t v).input)) :=
          Fintype.card_le_of_injective encode henc
        _ ≤ (Fintype.card (OutPort t)).factorial := assignment_count _
        _ = (Fintype.card V + k - 1).factorial := by rw [hout]
    · let : IsEmpty Fiber := ⟨fun P => hn ⟨P⟩⟩
      simp
  have h := card_le_mul_fibres kindMap (Fintype.card V + k - 1).factorial
    (fun t => (le_of_eq (card_eq_of_fintypes _ _)).trans (hfibre t))
  have hk : Fintype.card Kind = 4 := by decide
  simpa [Fintype.card_fun, hk] using h

theorem source_count_by_vertices (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  calc
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
        Fintype.card (OrderedClass V k) * (Fintype.card V).factorial :=
      Nat.mul_le_mul_right _ (source_class_le_ordered k)
    _ ≤ Fintype.card (Ordered V k) := ordered_labelling_bound k
    _ ≤ 4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := ordered_count k

theorem source_count_power (k n : ℕ) (hk : 1 ≤ k) (hn : n < 3 * k) :
    Fintype.card (SourceClass (Fin n) k) ≤ 4 ^ n * (4 * k) ^ (k - 1) := by
  have hc := source_count_by_vertices (V := Fin n) k
  simp only [Fintype.card_fin] at hc
  have he : n + k - 1 = n + (k - 1) := by omega
  have hfac : (n + k - 1).factorial ≤ n.factorial * (4 * k) ^ (k - 1) := by
    rw [he]
    apply factorial_tail_bound
    omega
  have hh : Fintype.card (SourceClass (Fin n) k) * n.factorial ≤
      (4 ^ n * (4 * k) ^ (k - 1)) * n.factorial := by
    calc
      _ ≤ 4 ^ n * (n + k - 1).factorial := hc
      _ ≤ 4 ^ n * (n.factorial * (4 * k) ^ (k - 1)) := Nat.mul_le_mul_left _ hfac
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hh (Nat.factorial_pos n)

/-- Explicit upper bound for the original unordered multigraph isomorphism classes. -/
theorem generator_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (256 * k) ^ k := by
  classical
  have hs : g k ≤ (3 * k) * (4 ^ (3 * k) * (4 * k) ^ (k - 1)) := by
    unfold g
    calc
      _ ≤ ∑ _n ∈ range (3 * k), 4 ^ (3 * k) * (4 * k) ^ (k - 1) := by
        apply sum_le_sum
        intro n hn
        calc
          _ ≤ 4 ^ n * (4 * k) ^ (k - 1) := source_count_power k n hk (mem_range.mp hn)
          _ ≤ _ := Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by decide : 1 ≤ 4) (le_of_lt (mem_range.mp hn)))
      _ = _ := by simp
  have he : k - 1 + 1 = k := by omega
  have hpow : (4 * k) ^ k = (4 * k) ^ (k - 1) * (4 * k) :=
    (congrArg (fun n : ℕ => (4 * k) ^ n) he.symm).trans (pow_succ _ _)
  calc
    g k ≤ (3 * k) * (4 ^ (3 * k) * (4 * k) ^ (k - 1)) := hs
    _ ≤ (4 * k) * (4 ^ (3 * k) * (4 * k) ^ (k - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 4 ^ (3 * k) * (4 * k) ^ k := by rw [hpow]; ring
    _ = (256 * k) ^ k := by
      rw [pow_mul, ← mul_pow]
      congr 1
      norm_num
      ring

end GeneratorGrowth
