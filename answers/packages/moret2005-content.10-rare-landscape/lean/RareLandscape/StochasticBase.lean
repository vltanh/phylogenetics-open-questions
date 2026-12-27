module

public import RareLandscape.Kernel
public import RareLandscape.Mean

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

/-- `lem:reset` True pattern probabilities are nonnegative. -/
theorem truth_nonneg {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (ε : ℝ) (hε : 0 ≤ ε) (y : Pattern X S) :
    0 ≤ TrueLaw P ε y := by
  exact sum_nonneg fun η _ => mul_nonneg (P.positive _).le (prod_nonneg fun e he =>
    transition_nonneg _ (P.rate e he) _ (mul_nonneg hε (P.scales_pos e he).le) _ _)

def fitMatrix {S V : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (t : Times V) (e : V × V) : Matrix S S ℝ :=
  Matrix.of (fun g h => Transition Q (t e) g h)

/-- `lem:reset` Every fitted pattern probability lies in the unit interval. -/
theorem fit_probability {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (t : Times V)
    (ht : NonnegTimes T t) (y : Pattern X S) :
    0 ≤ FittedLaw P F T t y ∧ FittedLaw P F T t y ≤ 1 := by
  classical
  have hn : ∀ e ∈ T.arcs, ∀ g h, 0 ≤ fitMatrix F.Q t e g h :=
    fun e he => transition_nonneg _ F.rate _ (ht e he)
  have hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, fitMatrix F.Q t e g h) = 1 :=
    fun e _ => transition_row _ F.rate (t e)
  change 0 ≤ TreeLaw T P.pi (fitMatrix F.Q t) y ∧ TreeLaw T P.pi (fitMatrix F.Q t) y ≤ 1
  rw [tree_assignment_sum P]
  exact ⟨sum_nonneg fun η _ => state_nonneg P T _ hn η,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun η _ _ =>
      state_nonneg P T _ hn η).trans_eq (state_total P T _ hM)⟩

lemma fit_stationary {S X V : Type*} [Fintype S] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) : Stationary P.pi F.Q := by
  intro h
  simp_rw [F.reversible _ h, ← mul_sum, F.rate.2, mul_zero]

/-- `lem:reset` An irreducible generator on a nontrivial state space has positive mean exit. -/
theorem exit_pos {S X V : Type*} [Fintype S] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (hs : 2 ≤ Fintype.card S) :
    0 < ExitRate P.pi F.Q := by
  classical
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hs
  have hneg (g : S) : F.Q g g < 0 := by
    obtain ⟨h,hne⟩ := exists_ne g
    obtain ⟨k,hw⟩ := F.connected g h
    have hj : ∃ i, i ≠ g ∧ 0 < F.Q g i := by
      cases hw with
      | nil => contradiction
      | cons ne hp _ => exact ⟨_,ne.symm,hp⟩
    obtain ⟨i,hi,hp⟩ := hj
    have hpos : 0 < ∑ h ∈ univ.erase g, F.Q g h :=
      sum_pos' (fun j hj => F.rate.1 g j (mem_erase.mp hj).1.symm)
        ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hp⟩
    have heq := F.rate.2 g
    rw [← add_sum_erase _ _ (mem_univ g)] at heq
    linarith
  exact neg_pos.mpr (sum_neg (fun g _ => mul_neg_of_pos_of_neg (P.positive _) (hneg g)) univ_nonempty)

lemma collision_lt_one {S X V : Type*} [Fintype S] [DecidableEq V]
    (P : Truth S X V) (hs : 2 ≤ Fintype.card S) :
    (∑ g, P.pi g ^ 2) < 1 := by
  classical
  let : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hs
  rw [← P.total]
  refine sum_lt_sum_of_nonempty univ_nonempty fun g _ => ?_
  obtain ⟨h,hne⟩ := exists_ne g
  have hpos : 0 < ∑ h ∈ univ.erase g, P.pi h :=
    sum_pos (fun h _ => P.positive h) ⟨h,mem_erase.mpr ⟨hne,mem_univ _⟩⟩
  have heq := P.total
  rw [← add_sum_erase _ _ (mem_univ g)] at heq
  rw [sq]
  exact mul_lt_of_lt_one_right (P.positive _) (by linarith)

end RareLandscapeProof
