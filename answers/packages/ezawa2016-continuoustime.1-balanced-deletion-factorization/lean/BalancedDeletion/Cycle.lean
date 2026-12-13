module

public import BalancedDeletion.Dynamics

@[expose] public section
namespace BalancedDeletion

theorem univ_three : (Finset.univ : State 3) = {0, 1, 2} := by decide

theorem state_three_cases (S : State 3) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨
    S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  revert S
  decide

@[local simp] private theorem complement_2_1 : ({0} : State 2)ᶜ = {1} := by decide
@[local simp] private theorem complement_2_2 : ({1} : State 2)ᶜ = {0} := by decide
@[local simp] private theorem complement_2_3 : ({0, 1} : State 2)ᶜ = ∅ := by decide
@[local simp] private theorem insert_2_3_1 : insert 1 ({0} : State 2) = {0, 1} := by decide
@[local simp] private theorem complement_3_1 : ({0} : State 3)ᶜ = {1, 2} := by decide
@[local simp] private theorem complement_3_2 : ({1} : State 3)ᶜ = {0, 2} := by decide
@[local simp] private theorem complement_3_3 : ({0, 1} : State 3)ᶜ = {2} := by decide
@[local simp] private theorem insert_3_3_1 : insert 1 ({0} : State 3) = {0, 1} := by decide
@[local simp] private theorem complement_3_4 : ({2} : State 3)ᶜ = {0, 1} := by decide
@[local simp] private theorem complement_3_5 : ({0, 2} : State 3)ᶜ = {1} := by decide
@[local simp] private theorem insert_3_5_2 : insert 2 ({0} : State 3) = {0, 2} := by decide
@[local simp] private theorem complement_3_6 : ({1, 2} : State 3)ᶜ = {0} := by decide
@[local simp] private theorem insert_3_6_2 : insert 2 ({1} : State 3) = {1, 2} := by decide
@[local simp] private theorem complement_3_7 : ({0, 1, 2} : State 3)ᶜ = ∅ := by decide
@[local simp] private theorem insert_3_7_1 : insert 1 ({0, 2} : State 3) = {0, 1, 2} := by decide
@[local simp] private theorem insert_3_7_2 : insert 2 ({0, 1} : State 3) = {0, 1, 2} := by decide

theorem cycle_balanced (e : ℝ) : Balanced (cycleRates e) := by
  intro S
  rcases state_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor <;>
      simp +decide [outgoing, incoming, cycleRates, univ_three] <;> norm_num <;> ring

theorem cycle_nonnegative (e : ℝ) (hl : -1 ≤ e) (hu : e ≤ 1) :
    Nonnegative (cycleRates e) := by
  intro S i hi
  unfold cycleRates
  split_ifs <;> linarith

theorem cycle_strictly_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) :
    ∀ S i, i ∈ S → 0 < cycleRates e S i := by
  intro S i hi
  unfold cycleRates
  split_ifs <;> linarith

theorem cycle_remote_change (e : ℝ) :
    cycleRates e {0, 1} 0 - cycleRates e Finset.univ 0 = e := by
  simp +decide [cycleRates, univ_three] <;> ring

theorem cycle_not_local (e : ℝ) (he : e ≠ 0) : ¬ Local (cycleRates e) := by
  intro h
  have heq := h {0, 1} Finset.univ 0 (by simp) (by simp)
  have hd := cycle_remote_change e
  rw [heq, sub_self] at hd
  exact he hd.symm

theorem cycle_exact_factorization (e : ℝ) :
    IsForwardSolution (cycleRates e) (iidLaw 3) :=
  iid_forward_of_balanced _ (cycle_balanced e)

theorem cycle_two_deletion_weights (e : ℝ) :
    cycleRates e Finset.univ 0 * cycleRates e {1, 2} 1 +
    cycleRates e Finset.univ 1 * cycleRates e {0, 2} 0 = 2 := by
  simp +decide [cycleRates, univ_three] <;> ring

/-- All three-site balanced models are exactly the one-parameter circulation family
on active entries. Inactive entries do not describe transitions. -/
theorem three_site_classification (w : Rates 3) (hb : Balanced w) :
    ∀ S i, i ∈ S → w S i = cycleRates (w {0, 1} 0 - 1) S i := by
  have h0o := (hb {0}).1
  have h1o := (hb {1}).1
  have h2o := (hb {2}).1
  have h0i := (hb {0}).2
  have h1i := (hb {1}).2
  have h2i := (hb {2}).2
  have h01o := (hb {0, 1}).1
  have h02o := (hb {0, 2}).1
  have h12o := (hb {1, 2}).1
  have h01i := (hb {0, 1}).2
  have h02i := (hb {0, 2}).2
  have h12i := (hb {1, 2}).2
  norm_num [outgoing, incoming, univ_three] at h0o h1o h2o h0i h1i h2i h01o h02o h12o h01i h02i h12i
  intro S i hi
  rcases state_three_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    fin_cases i <;> simp +decide [cycleRates] at hi ⊢ <;> linarith

theorem three_site_nonnegative_classification (w : Rates 3)
    (hb : Balanced w) (hw : Nonnegative w) :
    ∃ e : ℝ, -1 ≤ e ∧ e ≤ 1 ∧
      ∀ S i, i ∈ S → w S i = cycleRates e S i := by
  refine ⟨w {0, 1} 0 - 1, ?_, ?_, three_site_classification w hb⟩
  · have h := hw {0, 1} 0 (by simp)
    linarith
  · have h := hw {0, 1} 1 (by simp)
    have hr := (hb {0, 1}).1
    norm_num [outgoing] at hr
    linarith

theorem state_two_cases (S : State 2) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert S
  decide

theorem two_site_rigidity (w : Rates 2) (hb : Balanced w) :
    ∀ S i, i ∈ S → w S i = 1 := by
  have h0o := (hb {0}).1
  have h1o := (hb {1}).1
  have h0i := (hb {0}).2
  have h1i := (hb {1}).2
  norm_num [outgoing, incoming, Finset.univ_fin2] at h0o h1o h0i h1i
  intro S i hi
  rcases state_two_cases S with rfl | rfl | rfl | rfl
  all_goals fin_cases i <;> norm_num at hi <;> norm_num <;> linarith

theorem one_site_rigidity (w : Rates 1) (hb : Balanced w) :
    ∀ S i, i ∈ S → w S i = 1 := by
  have hs : ∀ S : State 1, S = ∅ ∨ S = {0} := by decide
  have h0 := (hb {0}).1
  norm_num [outgoing] at h0
  intro S i hi
  rcases hs S with rfl | rfl
  · simp at hi
  · fin_cases i
    exact h0

theorem minimal_three_sites (n : ℕ) (hn : n ≤ 2) (w : Rates n)
    (hb : Balanced w) : Local w := by
  interval_cases n
  · intro S T i
    exact Fin.elim0 i
  · intro S T i hi hj
    rw [one_site_rigidity w hb S i hi, one_site_rigidity w hb T i hj]
  · intro S T i hi hj
    rw [two_site_rigidity w hb S i hi, two_site_rigidity w hb T i hj]

end BalancedDeletion
