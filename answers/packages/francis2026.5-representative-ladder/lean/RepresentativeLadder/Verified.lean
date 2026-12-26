module

public import RepresentativeLadder.Defs
import all RepresentativeLadder.Defs

public noncomputable section

namespace RepresentativeLadder

open scoped BigOperators

private abbrev Positions (n : ℕ) := Fin 3 ↪ Fin n

private def DistinctTriple {n : ℕ} (t : Fin n × Fin n × Fin n) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private def embeddingOfTriple {n : ℕ} {a b c : Fin n}
    (h : DistinctTriple (a,b,c)) : Positions n where
  toFun := ![a,b,c]
  inj' := by
    have ⟨hab,hac,hbc⟩ := h
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

private def distinctTripleEquiv (n : ℕ) :
    {t : Fin n × Fin n × Fin n // DistinctTriple t} ≃ Positions n where
  toFun t := embeddingOfTriple t.property
  invFun p :=
    ⟨(p 0, p 1, p 2), ⟨p.injective.ne (by decide), p.injective.ne (by decide),
      p.injective.ne (by decide)⟩⟩
  left_inv := by
    rintro ⟨⟨a,b,c⟩, h⟩
    apply Subtype.ext
    rfl
  right_inv := by
    intro p
    ext i
    fin_cases i <;> rfl

private def drawn {n : ℕ} (cert : Fin n → Fin n → Fin n → Bool) (p : Positions n) : ℕ :=
  if cert (p 0) (p 1) (p 2) then 1 else 0

private theorem orderedCount_eq_sum {n : ℕ} (cert : Fin n → Fin n → Fin n → Bool) :
    orderedCount cert = ∑ p : Positions n, drawn cert p := by
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter DistinctTriple
  let hit : Fin n × Fin n × Fin n → Prop := fun t => cert t.1 t.2.1 t.2.2 = true
  have hCount : orderedCount cert = (s.filter hit).card := by
    simp [orderedCount, s, Finset.filter_filter, DistinctTriple, hit, and_comm, and_left_comm]
  have hcast : (∑ t ∈ s, if hit t then (1 : ℕ) else 0) = (s.filter hit).card := by
    exact Finset.sum_boole hit s
  rw [hCount, ← hcast]
  rw [Finset.sum_subtype (p := DistinctTriple) s (by intro t; simp [s])]
  exact Fintype.sum_equiv (distinctTripleEquiv n) _ _ fun _ => rfl

private def relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Positions n) : Positions n :=
  p.trans π.toEmbedding

private def relabelEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Positions n) where
  toFun := relabel π
  invFun := relabel π.symm
  left_inv p := by ext i; simp [relabel]
  right_inv p := by ext i; simp [relabel]

private theorem relabel_transitive {n : ℕ} (p q : Positions n) :
    ∃ π : Equiv.Perm (Fin n), relabel π p = q := by
  obtain ⟨π, h⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  exact ⟨π, Function.Embedding.ext h⟩

private theorem sum_relabel_independent {n : ℕ} (f : Positions n → ℕ) (p q : Positions n) :
    (∑ π : Equiv.Perm (Fin n), f (relabel π p)) =
      ∑ π : Equiv.Perm (Fin n), f (relabel π q) := by
  obtain ⟨σ, hσ⟩ := relabel_transitive p q
  rw [← hσ]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro π
  rfl

private theorem sum_relabel {n : ℕ} (f : Positions n → ℕ) (p : Positions n) :
    Fintype.card (Positions n) * (∑ π : Equiv.Perm (Fin n), f (relabel π p)) =
      Fintype.card (Equiv.Perm (Fin n)) * (∑ q, f q) := by
  calc
    _ = ∑ q : Positions n, ∑ π : Equiv.Perm (Fin n), f (relabel π p) := by simp
    _ = ∑ q : Positions n, ∑ π : Equiv.Perm (Fin n), f (relabel π q) :=
      Finset.sum_congr rfl (fun q _ => sum_relabel_independent f p q)
    _ = ∑ π : Equiv.Perm (Fin n), ∑ q : Positions n, f (relabel π q) := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n), ∑ q : Positions n, f q :=
      Finset.sum_congr rfl fun π _ => Equiv.sum_comp (relabelEquiv π) f
    _ = _ := by simp

private theorem card_positions (n : ℕ) : Fintype.card (Positions n) =
    n * (n-1) * (n-2) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [show 3 = 2+1 by decide, Nat.descFactorial_succ,
    show 2 = 1+1 by decide, Nat.descFactorial_succ, Nat.descFactorial_one]
  ac_rfl

private theorem total_coverage_sum {n : ℕ} (cert : Fin n → Fin n → Fin n → Bool)
    (rows : List (WeightedTriple n)) :
    Fintype.card (Positions n) *
        (∑ π : Equiv.Perm (Fin n), coveredWeight cert rows π) =
      Fintype.card (Equiv.Perm (Fin n)) * orderedCount cert * totalWeight rows := by
  induction rows with
  | nil => simp [coveredWeight, totalWeight]
  | cons row rows ih =>
    let position : Positions n := embeddingOfTriple row.distinct
    have hrow (π : Equiv.Perm (Fin n)) :
        (if cert (π row.a) (π row.b) (π row.c) then row.weight else 0) =
          drawn cert (relabel π position) * row.weight := by
      change (if cert (π row.a) (π row.b) (π row.c) then row.weight else 0) =
        (if cert (π row.a) (π row.b) (π row.c) then 1 else 0) * row.weight
      split <;> simp
    trans Fintype.card (Positions n) *
        (∑ π : Equiv.Perm (Fin n),
          (drawn cert (relabel π position) * row.weight + coveredWeight cert rows π))
    · congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact congrArg (· + coveredWeight cert rows π) (hrow π)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Nat.mul_add, ← Nat.mul_assoc, ih,
      sum_relabel, ← orderedCount_eq_sum]
    simp only [totalWeight, List.map_cons, List.sum_cons, Nat.mul_add]

/-- Some relabelling covers at least the uniform average certificate weight. -/
theorem relabelling_lower_bound {n : ℕ} (_size : 3 ≤ n)
    (cert : Fin n → Fin n → Fin n → Bool) (rows : List (WeightedTriple n)) :
    ∃ label : Equiv.Perm (Fin n),
      n * (n - 1) * (n - 2) * coveredWeight cert rows label ≥
        orderedCount cert * totalWeight rows := by
  classical
  rw [← card_positions]
  by_contra! noLabel
  have h := Finset.sum_lt_sum_of_nonempty
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) ⟨1, Finset.mem_univ _⟩
    (fun label _ => noLabel label)
  rw [← Finset.mul_sum, total_coverage_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.mul_assoc] at h
  exact (lt_irrefl _ h).elim

/-- One conditional-expectation step retains a nonempty class with at least the initial mean. -/
theorem conditional_choice {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (classOf : α → β) (score : α → ℕ) :
    ∃ b : β, (Finset.univ.filter (fun a => classOf a = b)).Nonempty ∧
      Fintype.card α * (∑ a ∈ Finset.univ.filter (fun a => classOf a = b), score a) ≥
        (Finset.univ.filter (fun a => classOf a = b)).card * ∑ a, score a := by
  classical
  let fiber (b : β) := Finset.univ.filter (fun a => classOf a = b)
  let left (b : β) := Fintype.card α * (∑ a ∈ fiber b, score a)
  let right (b : β) := (fiber b).card * ∑ a, score a
  change ∃ b, (fiber b).Nonempty ∧ left b ≥ right b
  by_contra! noClass
  have hmaps : ∀ a ∈ (Finset.univ : Finset α), classOf a ∈ (Finset.univ : Finset β) :=
    fun _ _ => Finset.mem_univ _
  have hscore : (∑ b : β, ∑ a ∈ fiber b, score a) = ∑ a, score a :=
    Finset.sum_fiberwise_of_maps_to hmaps score
  have hcard : (∑ b : β, (fiber b).card) = Fintype.card α := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hle (b : β) : left b ≤ right b := by
    by_cases hb : (fiber b).Nonempty
    · exact (noClass b hb).le
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hb
      simp [left, right, hempty]
  let a : α := Classical.choice inferInstance
  have hin : a ∈ fiber (classOf a) := by simp [fiber]
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset β)) (fun b _ => hle b)
    ⟨classOf a, Finset.mem_univ _, noClass _ ⟨a, hin⟩⟩
  change (∑ b, Fintype.card α * (∑ a ∈ fiber b, score a)) <
    ∑ b, (fiber b).card * ∑ a, score a at hlt
  rw [← Finset.mul_sum, hscore, ← Finset.sum_mul, hcard] at hlt
  exact (lt_irrefl _ hlt).elim

end RepresentativeLadder
