import NormalizedSP.Columns

namespace NormalizedSP

def nextState {q : ℕ} (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → ℕ :=
  fun i => p i + if mask i then 1 else 0

def inBand {q : ℕ} (B : ℕ) (p : Fin q → ℕ) : Prop :=
  ∀ i j, Int.natAbs ((p i : ℤ) - p j) ≤ B

def legalMask {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Prop :=
  (∃ i, mask i = true) ∧ ∀ i, mask i = true → p i < (words i).length

def maskColumn {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) : Fin q → Option A :=
  fun i => if mask i then (words i)[p i]? else none

def maskCost {A : Type*} [DecidableEq A] {q : ℕ} (weights : Fin q → ℕ)
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, maskColumn words p mask i))

noncomputable def latticeProblem {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) : FiniteProblem (Fin q → ℕ) := by
  classical
  exact {
    terminal := fun p => decide (∀ i, p i = (words i).length)
    moves := fun p =>
      ((Finset.univ : Finset (Fin q → Bool)).toList.filter
        (fun mask => decide (legalMask words p mask ∧ allowed (nextState p mask)))).map
        (fun mask => (maskCost weights words p mask, nextState p mask))
  }

theorem lattice_move_iff {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (p t : Fin q → ℕ) (c : ℕ) :
    (c, t) ∈ (latticeProblem weights words allowed).moves p ↔
      ∃ mask, legalMask words p mask ∧ allowed (nextState p mask) ∧
        maskCost weights words p mask = c ∧ nextState p mask = t := by
  classical
  simp [latticeProblem, List.mem_map, List.mem_filter, Prod.mk.injEq,
    and_assoc, and_left_comm, and_comm]

theorem lattice_terminal_iff {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ) :
    (latticeProblem weights words allowed).terminal p = true ↔
      ∀ i, p i = (words i).length := by
  classical
  simp [latticeProblem]

theorem mask_rank_increases {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (mask : Fin q → Bool) (h : legalMask words p mask) :
    (∑ i, p i) + 1 ≤ ∑ i, nextState p mask i := by
  obtain ⟨⟨j, hj⟩, _⟩ := h
  have hlt : (∑ i, p i) < ∑ i, nextState p mask i := by
    apply Finset.sum_lt_sum
    · intro i hi
      simp only [nextState]
      omega
    · exact ⟨j, by simp, by simp [nextState, hj]⟩
  omega

theorem path_fuel_bound {S : Type*} (P : FiniteProblem S) (rank : S → ℕ) (N : ℕ)
    (hterminal : ∀ s, P.terminal s = true → rank s ≤ N)
    (hstep : ∀ s c t, (c, t) ∈ P.moves s → rank s + 1 ≤ rank t)
    {s : S} {c n : ℕ} (hp : Path P s c n) : rank s + n ≤ N := by
  induction hp with
  | stop h => simpa using hterminal _ h
  | step _ hm _ ih =>
      have hinc := hstep _ _ _ hm
      omega

/-- Fuel equal to the total input length covers every possible complete alignment. -/
theorem lattice_path_fuel {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {c n : ℕ}
    (hp : Path (latticeProblem weights words allowed) p c n) :
    (∑ i, p i) + n ≤ ∑ i, (words i).length := by
  apply path_fuel_bound (latticeProblem weights words allowed)
    (fun p => ∑ i, p i) (∑ i, (words i).length) ?_ ?_ hp
  · intro s hs
    have he := (lattice_terminal_iff weights words allowed s).mp hs
    exact Finset.sum_le_sum (fun i hi => le_of_eq (he i))
  · intro s c t hm
    obtain ⟨mask, hl, _, _, rfl⟩ := (lattice_move_iff weights words allowed s t c).mp hm
    exact mask_rank_increases words s mask hl

/-- Concrete exact decision theorem for the compressed, banded prefix lattice. -/
theorem banded_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K : ℕ) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ c n, Path (latticeProblem weights words (inBand B)) (fun _ => 0) c n ∧ c ≤ K := by
  rw [bellman_correct _ _ _ K (by omega)]
  constructor
  · rintro ⟨c, n, hp, hc, _⟩
    exact ⟨c, n, hp, hc⟩
  · rintro ⟨c, n, hp, hc⟩
    have hf := lattice_path_fuel weights words (inBand B) hp
    exact ⟨c, n, hp, hc, by simpa using hf⟩

end NormalizedSP
