module
public import CPMoments.TreeOrder
@[expose] public noncomputable section

namespace CPMoments

def Tree.height : Tree → ℕ
  | .leaf => 0
  | .fork l r => max l.height r.height + 1

def catHeight (j : ℕ) : ℕ := g^[j] 1

theorem catHeight_succ (j : ℕ) : catHeight (j+1) = g (catHeight j) := by
  simp only [catHeight, Function.iterate_succ_apply']

theorem g_monotone : Monotone g :=
  fun _ _ hle => Nat.add_le_add_right (h_monotone hle) 1

theorem catHeight_pos (j : ℕ) : 1 ≤ catHeight j := by
  cases j with
  | zero => decide
  | succ n => rw [catHeight_succ]; unfold g h; omega

theorem catHeight_mono : Monotone catHeight := by
  apply monotone_nat_of_le_succ
  intro n
  rw [catHeight_succ]
  have hx := catHeight_pos n
  have hstep := h_succ (catHeight n-1)
  rw [Nat.sub_add_cancel hx] at hstep
  have hbase : 1 ≤ h (catHeight n-1) := by simp [h]
  unfold g
  omega

theorem rank_height_interval (t : Tree) :
    catHeight t.height ≤ t.rank ∧ t.rank < catHeight (t.height+1) := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    let d := max l.height r.height
    change catHeight (d+1) ≤ combine l.rank r.rank ∧
      combine l.rank r.rank < catHeight (d+1+1)
    have hlo : catHeight d ≤ max l.rank r.rank := by
      rcases le_total l.height r.height with h | h
      · dsimp [d]; rw [max_eq_right h]; exact hr.1.trans (le_max_right _ _)
      · dsimp [d]; rw [max_eq_left h]; exact hl.1.trans (le_max_left _ _)
    have hlhi := hl.2.trans_le (catHeight_mono (Nat.add_le_add_right (le_max_left l.height r.height) 1))
    have hrhi := hr.2.trans_le (catHeight_mono (Nat.add_le_add_right (le_max_right l.height r.height) 1))
    have hhi : max l.rank r.rank + 1 ≤ catHeight (d+1) := by
      change l.rank < catHeight (d+1) at hlhi
      change r.rank < catHeight (d+1) at hrhi
      omega
    have hlo' := h_monotone hlo
    have hhi' := h_monotone hhi
    rw [h_succ] at hhi'
    have hmin : 1 ≤ min l.rank r.rank := by
      have := rank_positive l
      have := rank_positive r
      omega
    rw [catHeight_succ d, catHeight_succ (d+1)]
    unfold combine g
    omega

def graftOne (t : Tree) : Tree := .fork t .leaf

theorem graftOne_rank (t : Tree) : (graftOne t).rank = g t.rank := by
  have ht := rank_positive t
  simp only [graftOne, Tree.rank, combine, g, max_eq_left ht, min_eq_right ht]

theorem iterated_graft_size_rank (t : Tree) (j : ℕ) :
    (graftOne^[j] t).size = t.size+j ∧ (graftOne^[j] t).rank = g^[j] t.rank := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',graftOne_rank,ih.2]
    constructor
    · simp [graftOne,Tree.size,ih.1,Nat.add_assoc]
    · rfl

def cherry : Tree := .fork .leaf .leaf

def leadingSeeds : Tree × Tree × Tree :=
  (graftOne (graftOne (graftOne cherry)), graftOne (.fork cherry cherry),
    .fork (graftOne cherry) cherry)

theorem leading_seeds :
    leadingSeeds.1.size = 5 ∧ leadingSeeds.2.1.size = 5 ∧ leadingSeeds.2.2.size = 5 ∧
    leadingSeeds.1.rank = 12 ∧ leadingSeeds.2.1.rank = 8 ∧ leadingSeeds.2.2.rank = 6 := by
  decide

theorem leading_ranks_attained (n : ℕ) (hn : 5 ≤ n) :
    catRank n ∈ support n ∧ pseudoRank n ∈ support n ∧ thirdRank n ∈ support n := by
  have H (t : Tree) (hsize : t.size=5) (r : ℕ) (hrank : t.rank=r) :
      g^[n-5] r ∈ support n := by
    let u := graftOne^[n-5] t
    have hu := iterated_graft_size_rank t (n-5)
    have hsizeU : u.size = t.size+(n-5) := hu.1
    have hs : u.size=n := by omega
    -- The orientation is immaterial to rank, but supplies a member of the plane enumeration.
    have hm : u ∈ allTrees n := hs ▸ mem_at_size u
    exact Finset.mem_image.mpr ⟨u,hm,by simpa [u,hrank] using hu.2⟩
  obtain ⟨ha,hb,hc,hr,hs,ht⟩ := leading_seeds
  exact ⟨H _ ha _ hr, H _ hb _ hs, H _ hc _ ht⟩

theorem leading_ranks_strict (n : ℕ) :
    thirdRank n < pseudoRank n ∧ pseudoRank n < catRank n := by
  suffices E : ∀ j, 1 ≤ g^[j] 6 ∧ g^[j] 6 < g^[j] 8 ∧ g^[j] 8 < g^[j] 12 by
    exact (E (n-5)).2
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have hf : 1 ≤ g^[j] 8 := by omega
    exact ⟨by unfold g h; omega, Nat.add_lt_add_right (h_strict ih.1 ih.2.1) 1,
      Nat.add_lt_add_right (h_strict hf ih.2.2) 1⟩

end CPMoments
