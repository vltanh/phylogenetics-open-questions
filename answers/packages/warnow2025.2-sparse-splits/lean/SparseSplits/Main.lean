module
public import SparseSplits.Data
public import SparseSplits.Recovery
public import SparseSplits.Design
public import SparseSplits.Cover
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

lemma miss_label {n m : ℕ} (F : Fin m → Finset ℕ) (N : Candidate n) :
    misses N (data F) = univ.filter fun j => ¬ shows N (F j) := by
  ext j
  have eq (s : Split n) : agrees (data F j) s ↔ label (F j) = s := by
    simp [agrees,data,funext_iff]
  rw [misses,mem_filter,mem_filter]
  simp only [eq,shows,exists_eq_right']

theorem sparseRecovery {n g : ℕ} (hn : 6 ≤ n) (b : ℕ)
    (ring : Candidate n → (ℕ → ℕ) → Prop)
    (model : ∀ N, N.valid g → profile n (shows N) (ring N)) :
    ∃ F : Fin ((n-2)*(2*b+1)) → Finset ℕ,
      (∀ j, interior n (F j) ∧ stepCut n id (F j)) ∧
      ∀ Z : Alignment n ((n-2)*(2*b+1)),
        (changed (columnGroups n _) (data F) Z).card ≤ b →
        forced g (columnGroups n _) Z b
          (fun N => ∃ p, Layout n p ∧ ring N p ∧ correct n p) := by
  obtain ⟨F,cuts,rigid⟩ := design hn b
  refine ⟨F,cuts,(radiusSpec _ _ b b _).mp ?_⟩
  intro N hN
  obtain ⟨valid,fit⟩ := mem_feasible.mp hN
  have few := (column_spec (by omega) N valid _ _).mp fit
  rw [miss_label,← two_mul] at few
  exact rigid _ _ (model N valid) few

theorem necessaryRecovery {n m b g : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (trueCalls : ∀ j, interior n (F j) → stepCut n id (F j))
    (property : Candidate n → Prop)
    (rivals : ∀ p, Layout n p → ¬ correct n p →
      ∃ N : Candidate n, N.valid g ∧ ¬property N ∧
        ∀ j, (interior n (F j) → stepCut n p (F j)) → shows N (F j))
    (safe : ∀ Z, (changed (columnGroups n m) (data F) Z).card ≤ b →
      forced g (columnGroups n m) Z b property) :
    (n-2)*(2*b+1) ≤ m := by
  have keep := (radiusSpec (columnGroups n m) _ b b property).mpr safe
  apply lower hn F trueCalls
  intro p hp wrong
  obtain ⟨N,hv,bad,display⟩ := rivals p hp wrong
  by_contra! few
  apply bad
  apply keep N
  refine mem_feasible.mpr ⟨hv,(column_spec (by omega) N hv _ _).mpr ?_⟩
  rw [miss_label,← two_mul]
  refine (card_le_card ?_).trans few
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  exact (mem_filter.mp hj).2 (display j h)

end SparseSplits
