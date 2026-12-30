module

public import Mathlib

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

variable {n m : ℕ}

/-- We orient the merging pair by an independent fair coin. -/
abbrev Pair (n : ℕ) := Fin n × Fin n

def pairs (n : ℕ) : Finset (Pair n) :=
  (Finset.univ : Finset (Fin n)).offDiag

theorem pairs_card (n : ℕ) : (pairs n).card = n * n - n := by
  simp [pairs, Finset.offDiag_card]

theorem pairs_pos (h : 2 ≤ n) : 0 < ((pairs n).card : ℝ) := by
  have hpair : (pairs n).Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩), by simp [pairs]⟩
  exact_mod_cast Finset.card_pos.mpr hpair

def pairMean (v : Pair n → ℝ) : ℝ :=
  (∑ p ∈ pairs n, v p) / (pairs n).card

/-- A mask injects the visible slots into the slots of the entire forest. -/
def visiblePairs (e : Fin m ↪ Fin n) : Finset (Pair n) :=
  (pairs m).map (e.prodMap e)

theorem visible_subset (e : Fin m ↪ Fin n) : visiblePairs e ⊆ pairs n := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
  exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
    fun eq => (Finset.mem_offDiag.mp hq).2.2 (e.injective eq)⟩

theorem visible_card (e : Fin m ↪ Fin n) : (visiblePairs e).card = (pairs m).card :=
  Finset.card_map _

/-- Conditional values for a visible merger and for a merger that disappears
on restriction, respectively. -/
def onPair (e : Fin m ↪ Fin n) (yes : Pair m → ℝ) (no : Pair n → ℝ) (p : Pair n) : ℝ :=
  if h : p ∈ visiblePairs e then yes (Classical.choose (Finset.mem_map.mp h)) else no p

theorem onPair_visible (e : Fin m ↪ Fin n) (yes : Pair m → ℝ) (no : Pair n → ℝ)
    {q : Pair m} (hq : q ∈ pairs m) : onPair e yes no (e.prodMap e q) = yes q := by
  have hp : e.prodMap e q ∈ visiblePairs e := Finset.mem_map.mpr ⟨q, hq, rfl⟩
  rw [onPair, dite_eq_left hp]
  exact congrArg yes ((e.prodMap e).injective (Classical.choose_spec (Finset.mem_map.mp hp)).2)

theorem sum_visible (e : Fin m ↪ Fin n) (yes : Pair m → ℝ) (no : Pair n → ℝ) (a : ℝ)
    (hn : m < n → ∀ p, no p = a) :
    (∑ p ∈ pairs n, onPair e yes no p) =
      (∑ q ∈ pairs m, yes q) + ((pairs n).card - ((pairs m).card : ℝ)) * a := by
  have h := visible_subset e
  have vis : (∑ p ∈ visiblePairs e, onPair e yes no p) = ∑ q ∈ pairs m, yes q := by
    rw [visiblePairs, Finset.sum_map]
    exact Finset.sum_congr rfl fun _ hq => onPair_visible e yes no hq
  have inv : (∑ p ∈ pairs n \ visiblePairs e, onPair e yes no p) =
      ∑ _p ∈ pairs n \ visiblePairs e, a := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp hp
    have lt : m < n := by
      have hle : m ≤ n := by simpa using Fintype.card_le_of_embedding e
      by_contra hnot
      have heq : m = n := by omega
      exact outside ((Finset.eq_of_subset_of_card_le h
        (by rw [visible_card, heq])) ▸ mem)
    rw [onPair, dite_eq_right outside, hn lt]
  rw [← Finset.sum_sdiff h, inv, vis, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h), visible_card, add_comm]

/-- If ignored mergers leave the continuation value unchanged, the next
visible pair is uniform on the marked lineages. -/
theorem pair_projection (hm : 2 ≤ m) (e : Fin m ↪ Fin n)
    (yes : Pair m → ℝ) (no : Pair n → ℝ) (hn : m < n → ∀ p, no p = pairMean yes) :
    pairMean (onPair e yes no) = pairMean yes := by
  have hle : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hsum : ∑ q ∈ pairs m, yes q = (pairs m).card * pairMean yes :=
    (mul_div_cancel₀ _ (pairs_pos hm).ne').symm
  rw [pairMean, sum_visible e yes no (pairMean yes) hn, hsum,
    div_eq_iff (pairs_pos (hm.trans hle)).ne']
  ring

/-- Exchangeability of the transition under any relabelling of current lineages. -/
theorem pair_exchangeable (σ : Equiv.Perm (Fin n)) (f : Pair n → ℝ) :
    pairMean (fun p => f (σ p.1, σ p.2)) = pairMean f := by
  unfold pairMean
  congr 1
  refine Finset.sum_nbij' (fun p => (σ p.1, σ p.2)) (fun p => (σ.symm p.1, σ.symm p.2))
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · simp [pairs]
  · simp [pairs]
  · simp
  · simp

/-- The most recent merger is at the head of the history. Each entry records
the slots just before that merger. -/
abbrev History := List (ℕ × ℕ)

def record (p : Pair n) : ℕ × ℕ := (p.1.val, p.2.val)

/-- Slot assignments may change after each merger and depend on the whole
past. A marked slot is attached to each lineage carrying selected leaves. -/
abbrev MaskRule := (n m : ℕ) → m ≤ n → History → History → (Fin m ↪ Fin n)

/-- Ranked Kingman expectation of a test of the merger history. -/
def ranked (f : History → ℝ) : ℕ → History → ℝ
  | 0, v => f v
  | m+1, v => if 2 ≤ m+1 then
      pairMean (fun q : Pair (m+1) => ranked f m (record q :: v)) else f v

theorem ranked_step (f : History → ℝ) (hm : 2 ≤ m) (v : History) :
    ranked f m v = pairMean (fun q : Pair m => ranked f (m-1) (record q :: v)) := by
  cases m with
  | zero => omega
  | succ m => rw [ranked, ite_eq_left hm]; rfl

theorem ranked_stop (f : History → ℝ) (hm : ¬ 2 ≤ m) (v : History) : ranked f m v = f v := by
  cases m with
  | zero => rfl
  | succ m => rw [ranked, ite_eq_right hm]

/-- Draw among all slots, suppressing exactly those mergers with fewer than
two marked children. Only the visible history is scored. -/
def restricted (f : History → ℝ) (mask : MaskRule) :
    (n m : ℕ) → m ≤ n → History → History → ℝ
  | 0, _, _, _, v => f v
  | n+1, m, h, u, v =>
    if 2 ≤ m then
      let e := mask (n+1) m h u v
      pairMean (onPair e
        (fun q => restricted f mask n (m-1) (by omega)
          (record (e.prodMap e q) :: u) (record q :: v))
        (fun p => if h' : m ≤ n then restricted f mask n m h' (record p :: u) v else 0))
    else f v

/-- Sampling consistency of the ranked mergers for any initial mask, including
adaptive numbering of the surviving lineages. -/
theorem restricted_ranked (f : History → ℝ) (mask : MaskRule)
    (n m : ℕ) (h : m ≤ n) (u v : History) :
    restricted f mask n m h u v = ranked f m v := by
  induction n generalizing m u v with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    rw [restricted]
    by_cases hm : 2 ≤ m
    · rw [ite_eq_left hm, ranked_step f hm]
      simp only [ih]
      apply pair_projection hm
      intro hlt p
      rw [dite_eq_left (by omega : m ≤ n), ranked_step f hm]
    · rw [ite_eq_right hm, ranked_stop f hm]

/-- Reassigning the labels adaptively even when all slots are marked leaves
the full ranked history exchangeable. -/
theorem ranked_exchangeable (f : History → ℝ) (mask : MaskRule) (n : ℕ) :
    restricted f mask n n le_rfl [] [] = ranked f n [] :=
  restricted_ranked f mask n n le_rfl [] []

end LocusQuartets.Kingman
