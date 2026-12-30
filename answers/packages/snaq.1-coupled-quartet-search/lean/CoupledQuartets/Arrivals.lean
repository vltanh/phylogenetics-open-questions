module

public import CoupledQuartets.Ancestry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v}

structure Arrivals (N : Network v) (s : QuartetState v) where
  port : Label → Fin v × Slot
  distinct : Function.Injective port
  origin : ∀ i,
    (port i = (s i,0) ∧ possibleChildren N (s i) = ∅) ∨
    (latest s < (port i).1 ∧ port i ∈ possibleChildren N (s i))

def sampled (N : Network v) (s : QuartetState v) (distinct : Function.Injective s)
    (leaf : ∀ i, possibleChildren N (s i) = ∅) : Arrivals N s :=
  ⟨fun i => (s i,0),fun _ _ h => distinct (congrArg Prod.fst h),fun i => .inl ⟨rfl,leaf i⟩⟩

lemma Arrivals.at_branch (r : Arrivals N s) (h : 1 < (entrants s).card) :
    (entrants s).card ≤ (possibleChildren N (latest s)).card := by
  have source (i : Label) (hi : i ∈ entrants s) : r.port i ∈ possibleChildren N (latest s) := by
    have e := mem_entrants.mp hi
    rcases r.origin i with ⟨_,hleaf⟩|⟨_,hm⟩
    · rw [e] at hleaf
      have all (k : Label) (hk : k ∈ entrants s) : r.port k = (s k,0) := by
        rcases r.origin k with ⟨hk',_⟩|⟨_,hm⟩
        · exact hk'
        · rw [mem_entrants.mp hk,hleaf] at hm
          exact (Finset.notMem_empty _ hm).elim
      have bound : (entrants s).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro k hk l hl
        apply r.distinct
        rw [all k hk,all l hl,mem_entrants.mp hk,mem_entrants.mp hl]
      exact (h.not_ge bound).elim
    · rwa [← e]
  exact Finset.card_le_card_of_injOn r.port (fun i hi => source i hi) r.distinct.injOn

lemma arrivals_bound (r : Arrivals N s) (binary : ∀ x, (possibleChildren N x).card ≤ 2) :
    (entrants s).card ≤ 2 := by
  by_cases h : 1 < (entrants s).card
  · exact (r.at_branch h).trans (binary _)
  · omega

lemma arrivals_nonroot (r : Arrivals N s) (binary : ∀ x, (possibleChildren N x).card ≤ 2) :
    (latest s).val ≠ 0 := by
  intro h
  have every : entrants s = Finset.univ := by
    ext i
    have le := Fin.le_def.mp (le_latest s i)
    have e := Fin.ext (show (s i).val = (latest s).val by omega)
    simp [mem_entrants,e]
  have bd := arrivals_bound r binary
  rw [every] at bd
  simp [Label] at bd

def Arrivals.next (r : Arrivals N s) (h : (entrants s).card ≤ 1)
    (hz : (latest s).val ≠ 0) (j : Slot) (hp : 0 < N.inheritance (latest s) j) :
    Arrivals N (advance N s (sameSlot s j)) := by
  have fresh (i : Label) (hi : s i ≠ latest s) : r.port i ≠ (latest s,j) := by
    intro e
    have f : (r.port i).1 = latest s := congrArg Prod.fst e
    rcases r.origin i with ⟨he,_⟩|⟨lt,_⟩
    · exact hi ((congrArg Prod.fst he).symm.trans f)
    · exact lt.ne f.symm
  refine ⟨fun i => if s i = latest s then (latest s,j) else r.port i,?_,?_⟩
  · intro i k e
    dsimp only at e
    split at e <;> split at e
    · exact Finset.card_le_one.mp h i (mem_entrants.mpr (by assumption))
        k (mem_entrants.mpr (by assumption))
    · exact (fresh k (by assumption) e.symm).elim
    · exact (fresh i (by assumption) e).elim
    · exact r.distinct e
  · intro i
    have lt := latest_decreases N s (sameSlot s j) hz
    by_cases e : s i = latest s
    · refine Or.inr ⟨by simpa only [ite_eq_left e] using lt,?_⟩
      simp [advance,sameSlot,possibleChildren,e,hz,hp]
    · simp only [ite_eq_right e,advance]
      rcases r.origin i with h|⟨ll,hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨lt.trans ll,hm⟩

end CoupledQuartets
