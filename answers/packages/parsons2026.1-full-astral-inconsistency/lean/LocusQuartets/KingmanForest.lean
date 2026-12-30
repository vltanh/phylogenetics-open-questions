module

public import LocusQuartets.Kingman
public import LocusQuartets.RootForest

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open scoped Classical
open Root (Tree)

/-- Give each current lineage a slot. The fallback applies only to slot
indices outside the current forest. -/
def slot (F : Finset Tree) (i : ℕ) : Tree :=
  if h : i < F.card then (F.equivFin.symm ⟨i,h⟩).val else .leaf 0

theorem slot_fin (F : Finset Tree) (i : Fin F.card) :
    slot F i.val = (F.equivFin.symm i).val := by
  rw [slot, dite_eq_left i.isLt]

theorem slot_injective (F : Finset Tree) : Function.Injective (fun i : Fin F.card => slot F i) := by
  intro i j h
  dsimp only at h
  rw [slot_fin, slot_fin] at h
  exact F.equivFin.symm.injective (Subtype.ext h)

theorem slot_complete {F : Finset Tree} {t : Tree} (ht : t ∈ F) :
    ∃ i : Fin F.card, slot F i.val = t := by
  refine ⟨F.equivFin ⟨t, ht⟩, ?_⟩
  rw [slot_fin, Equiv.symm_apply_apply]

/-- Averaging an ordered pair of slots is the same as averaging an ordered
pair of distinct current trees. -/
theorem forest_average {n : ℕ} {F : Finset Tree} (h : F.card = n)
    (f : Pair n → ℝ) (g : Tree × Tree → ℝ)
    (hg : ∀ p ∈ pairs n, (slot F p.1, slot F p.2) ∈ F.offDiag →
      f p = g (slot F p.1, slot F p.2)) :
    pairMean f = (∑ p ∈ F.offDiag, g p) / (F.offDiag.card : ℝ) := by
  subst n
  have hit (p : Pair F.card) (hp : p ∈ pairs F.card) :
      (slot F p.1, slot F p.2) ∈ F.offDiag := by
    refine Finset.mem_offDiag.mpr ⟨?_, ?_, fun he =>
      (Finset.mem_offDiag.mp hp).2.2 (slot_injective F he)⟩
    · rw [slot_fin]
      exact (F.equivFin.symm p.1).property
    · rw [slot_fin F p.2]
      exact (F.equivFin.symm p.2).property
  rw [pairMean, pairs_card, Finset.offDiag_card]
  congr 1
  refine Finset.sum_bij (fun p _ => (slot F p.1, slot F p.2)) hit ?_ ?_
    (fun p hp => hg p hp (hit p hp))
  · intro p _ q _ he
    exact Prod.ext (slot_injective F (congrArg Prod.fst he))
      (slot_injective F (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨i,hi⟩ := slot_complete hx
    obtain ⟨j,hj⟩ := slot_complete hy
    refine ⟨(i,j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩,
      Prod.ext hi hj⟩
    exact fun h => hne (hi.symm.trans ((congrArg (fun q : Fin F.card => slot F q) h).trans hj))

/-- Build the forest specified by the merger history, starting at `F`. -/
def replay (F : Finset Tree) : History → Finset Tree
  | [] => F
  | p :: v =>
    let G := replay F v
    Root.step G (slot G p.1) (slot G p.2)

/-- The terminal forest of a completed history from a nonempty sample is
a singleton, so summing evaluates its unique tree. -/
def forestTest (f : Tree → ℝ) (F : Finset Tree) (v : History) : ℝ :=
  ∑ t ∈ replay F v, f t

theorem ranked_replay (f : Tree → ℝ) (F : Finset Tree) (n : ℕ) (v : History)
    (h : Root.Forest (replay F v)) (hc : (replay F v).card = n) :
    ranked (forestTest f F) n v = Root.pairEval f n (replay F v) := by
  induction n generalizing v with
  | zero => rw [ranked, Root.pairEval, forestTest, Finset.card_eq_zero.mp hc, Finset.sum_empty]
  | succ n ih =>
    cases n with
    | zero => rw [ranked, ite_eq_right (by decide : ¬ 2 ≤ 0+1), Root.pairEval]; rfl
    | succ n =>
      rw [ranked, ite_eq_left (by omega : 2 ≤ n+1+1), Root.pairEval]
      refine forest_average hc _ _ fun p _ hp => ?_
      exact ih (record p :: v) (h.step hp) (Nat.add_right_cancel ((Root.step_card h hp).trans hc))

/-- Ranked mergers on the initial root lineages compute the forest recurrence. -/
theorem ranked_initial (f : Tree → ℝ) (m : ℕ) :
    ranked (forestTest f (Root.initial m)) (Root.size m) [] =
      Root.pairEval f (Root.size m) (Root.initial m) :=
  ranked_replay f _ _ [] (Root.initial_forest m) (Root.initial_card m)

/-- A ranked history on the ambient population, restricted to the chosen
root lineages and then evaluated on their genealogy. -/
theorem restricted_initial (f : Tree → ℝ) (m n : ℕ) (h : Root.size m ≤ n)
    (mask : MaskRule) :
    restricted (forestTest f (Root.initial m)) mask n (Root.size m) h [] [] =
      Root.pairEval f (Root.size m) (Root.initial m) := by
  rw [restricted_ranked, ranked_initial]

end LocusQuartets.Kingman
