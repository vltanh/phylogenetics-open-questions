module
public import TransferRatio.Front
@[expose] public noncomputable section
namespace TransferRatio
open Finset

theorem approximation (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  rw [marked_distance n t u ht hu]
  exact ⟨h.1.lower,h.2⟩

theorem marker_cost (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ distance n t u ∧ distance n t u ≤ optimum t u + 1 := by
  rw [marked_distance n t u ht hu]
  exact marker_bounds n t u ht hu

theorem zero_gap_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  rw [marked_distance n t u ht hu]
  exact equality_iff n t u ht hu

theorem approximation_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ distance n t u ≤ k ∧ k ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  obtain ⟨k,s,m⟩ := forest_path n t u ht hu p h.1
  exact ⟨_,s,Nat.sInf_le (s := {j : ℕ | Steps n t u j}) s,m,(approximation n t u ht hu p h).2⟩

theorem quadratic_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : QuadraticOutput program w c) : MachineGoals.quadratic_approximation := by
  refine ⟨program,w,c,hw,?_⟩
  intro n t u ht hu
  obtain ⟨a,b⟩ := out n t u ht hu
  exact ⟨a,b.1,approximation _ _ _ ht hu _ b⟩

theorem linear_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : ScanOutput program w c) : MachineGoals.linear_receivers := by
  refine ⟨program,w,c,hw,?_⟩
  intro n t u f ht hu b p
  obtain ⟨a,d⟩ := out n t u f ht hu b p
  have e (i) (m : i < n) : classAt n f i ∈ colors n f :=
    mem_image.mpr ⟨i,mem_range.mpr m,rfl⟩
  have j : Indexes t (colors n f) (classAt n f) := by
    intro x y
    rw [ht.2] at y
    exact ⟨e _ (mem_range.mp y),mem_filter.mpr ⟨y,rfl⟩⟩
  exact ⟨a,fun i m => (d i m).trans (receivers n t u ht hu _ p _ j _ (e i m))⟩

end TransferRatio
