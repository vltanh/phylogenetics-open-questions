module
public import CPExtrema.Defs
public noncomputable section
namespace CPExtrema
open Finset

private def balancedRank : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => (balancedRank ((n+3)/2)).choose 2 + balancedRank ((n+2)/2) + 1
termination_by n => n
decreasing_by all_goals omega

private def caterpillarRank : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => (caterpillarRank (n+1)).choose 2 + 2

private theorem choose_next (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [show 2 = 1+1 by decide, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private theorem bal_even {m : ℕ} (hm : 1 ≤ m) :
    balancedRank (2*m) = (balancedRank m).choose 2 + balancedRank m + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [show 2*m.succ = (2*m)+2 by omega, balancedRank]
  rw [show (2*m+3)/2 = m.succ by omega, show (2*m+2)/2 = m.succ by omega]

private theorem bal_odd {m : ℕ} (hm : 1 ≤ m) :
    balancedRank (2*m+1) = (balancedRank (m+1)).choose 2 + balancedRank m + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [show 2*m.succ+1 = (2*m+1)+2 by omega, balancedRank]
  rw [show (2*m+1+3)/2 = m.succ+1 by omega, show (2*m+1+2)/2 = m.succ by omega]

private theorem balancedRank_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ balancedRank n := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · simp [balancedRank]
  · change 1 ≤ balancedRank (n+2)
    rw [balancedRank]
    omega

private theorem balancedRank_lt_succ (n : ℕ) : balancedRank n < balancedRank (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n ≤ 1
    · interval_cases n <;> simp [balancedRank]
    · let m := n/2
      have hm : 1 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have h₁ := ih m hmn
      by_cases h : n % 2 = 0
      · have heq : n = 2*m := by dsimp [m]; omega
        rw [heq, bal_even hm, bal_odd hm]
        have hchoose := Nat.choose_le_choose 2 h₁
        rw [choose_next] at hchoose
        have hpos := balancedRank_pos hm
        omega
      · have heq : n = 2*m+1 := by dsimp [m]; omega
        rw [heq, bal_odd hm, show 2*m+1+1 = 2*(m+1) by omega, bal_even (by omega)]
        omega

private theorem balancedRank_strict : StrictMono balancedRank :=
  strictMono_nat_of_lt_succ balancedRank_lt_succ

private theorem cat_succ {m : ℕ} (hm : 1 ≤ m) :
    caterpillarRank (m+1) = (caterpillarRank m).choose 2 + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rfl

private theorem caterpillarRank_lt_succ (n : ℕ) : caterpillarRank n < caterpillarRank (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    · have h₁ : 1 ≤ n := by omega
      have hchoose := Nat.choose_le_choose 2 ih
      rw [choose_next] at hchoose
      have hpos : 1 ≤ caterpillarRank n := by
        cases n with
        | zero => contradiction
        | succ n =>
          cases n with
          | zero => decide
          | succ n => change 1 ≤ caterpillarRank (n+2); rw [caterpillarRank]; omega
      have hlt : (caterpillarRank n).choose 2+2 < (caterpillarRank (n+1)).choose 2+2 := by
        omega
      exact (cat_succ h₁).trans_lt (hlt.trans_le (cat_succ (m:=n+1) (by omega)).symm.le)

private theorem caterpillarRank_strict : StrictMono caterpillarRank :=
  strictMono_nat_of_lt_succ caterpillarRank_lt_succ

private theorem rank_pos (t : Tree) : 1 ≤ t.rank := by
  cases t with
  | leaf => decide
  | fork l r => simp [Tree.rank]

private theorem child_decomposition {n : ℕ} {t : Tree} (ht : t ∈ allTrees (n+2)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a+b=n+2 ∧
      ∃ l ∈ allTrees a, ∃ r ∈ allTrees b, t = Tree.fork l r := by
  rw [allTrees] at ht
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨⟨l,r⟩, hprod, hrfl⟩ := Finset.mem_image.mp hi
  have hp := Finset.mem_product.mp hprod
  refine ⟨i.val+1, n+1-i.val, by omega, by omega, by omega, l, hp.1, r, hp.2, hrfl.symm⟩

private theorem fork_mem_allTrees {a b : ℕ} {l r : Tree}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : l ∈ allTrees a) (hr : r ∈ allTrees b) :
    Tree.fork l r ∈ allTrees (a+b) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [show a.succ+b.succ = (a+b)+2 by omega, allTrees]
  let i : Fin (a+b+1) := ⟨a, by omega⟩
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  refine Finset.mem_image.mpr ⟨(l,r), Finset.mem_product.mpr ⟨hl, ?_⟩, rfl⟩
  change r ∈ allTrees (a+b+1-a)
  rwa [show a+b+1-a = b.succ by omega]

private theorem chosen_low (n : ℕ) (hn : 1 ≤ n) :
    ∃ t ∈ allTrees n, t.rank = balancedRank n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · exact ⟨Tree.leaf, by simp [allTrees], by simp [Tree.rank,balancedRank]⟩
    · change ∃ t ∈ allTrees (n+2), t.rank = balancedRank (n+2)
      let a := (n+3)/2
      let b := (n+2)/2
      have ha : 1 ≤ a := by dsimp [a]; omega
      have hb : 1 ≤ b := by dsimp [b]; omega
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsum : a+b=n+2 := by dsimp [a,b]; omega
      obtain ⟨l, hl, hrl⟩ := ih a (by omega) ha
      obtain ⟨r, hr, hrr⟩ := ih b (by omega) hb
      have hfork := fork_mem_allTrees ha hb hl hr
      rw [hsum] at hfork
      refine ⟨Tree.fork l r, hfork, ?_⟩
      rw [Tree.rank, hrl, hrr, max_eq_left (balancedRank_strict.monotone hab),
        min_eq_right (balancedRank_strict.monotone hab), balancedRank]

private theorem chosen_high (n : ℕ) (hn : 1 ≤ n) :
    ∃ t ∈ allTrees n, t.rank = caterpillarRank n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨Tree.leaf, by simp [allTrees], by decide⟩
    · obtain ⟨t, ht, hrt⟩ := ih (by omega)
      have ht' := rank_pos t
      have hleaf : Tree.leaf ∈ allTrees 1 := by simp [allTrees]
      refine ⟨Tree.fork t Tree.leaf, fork_mem_allTrees (by omega) (by omega) ht hleaf, ?_⟩
      rw [Tree.rank]
      change (max t.rank 1).choose 2 + min t.rank 1 + 1 = caterpillarRank (n+1)
      rw [max_eq_left ht', min_eq_right ht', hrt, cat_succ (by omega)]

private theorem lower_rank_bound {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) :
    balancedRank n ≤ t.rank := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases n with _ | n
    · simp [allTrees] at ht
    rcases n with _ | n
    · simpa [balancedRank] using rank_pos t
    · change t ∈ allTrees (n+2) at ht
      obtain ⟨a,b,ha,hb,hs,l,hl,r,hr,rfl⟩ := child_decomposition ht
      have hrl := ih a (by omega) hl
      have hrr := ih b (by omega) hr
      have hmin : 1 ≤ min l.rank r.rank := le_min (rank_pos l) (rank_pos r)
      let ceil := (n+3)/2
      let floor := (n+2)/2
      have hfloor : floor ≤ ceil := by dsimp [floor,ceil]; omega
      rw [Tree.rank]
      change balancedRank (n+2) ≤ _
      rw [balancedRank]
      change (balancedRank ceil).choose 2 + balancedRank floor + 1 ≤ _
      by_cases balanced : max a b ≤ ceil
      · have hc : max a b = ceil := by dsimp [ceil] at *; omega
        have hf : min a b = floor := by dsimp [floor,ceil] at *; omega
        have hv : balancedRank ceil ≤ max l.rank r.rank := by
          rw [← hc, balancedRank_strict.monotone.map_max]
          exact max_le_max hrl hrr
        have hw : balancedRank floor ≤ min l.rank r.rank := by
          rw [← hf, balancedRank_strict.monotone.map_min]
          exact min_le_min hrl hrr
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.choose_le_choose 2 hv) hw) 1
      · have hgreater : balancedRank ceil + 1 ≤ max (balancedRank a) (balancedRank b) := by
          rw [← balancedRank_strict.monotone.map_max]
          exact Nat.succ_le_of_lt (balancedRank_strict (lt_of_not_ge balanced))
        have hv := hgreater.trans (max_le_max hrl hrr)
        have hs := Nat.choose_le_choose 2 hv
        rw [choose_next] at hs
        have hf := balancedRank_strict.monotone hfloor
        omega

private theorem upper_rank_bound {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) :
    t.rank ≤ caterpillarRank n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases n with _ | n
    · simp [allTrees] at ht
    rcases n with _ | n
    · have h : t = Tree.leaf := by simpa [allTrees] using ht
      rw [h]; decide
    · change t ∈ allTrees (n+2) at ht
      obtain ⟨a,b,ha,hb,hs,l,hl,r,hr,rfl⟩ := child_decomposition ht
      have hrl := ih a (by omega) hl
      have hrr := ih b (by omega) hr
      rw [Tree.rank]
      change _ ≤ caterpillarRank (n+2)
      rw [cat_succ (m:=n+1) (by omega)]
      by_cases hsmall : a = 1 ∨ b = 1
      · have hv : max l.rank r.rank ≤ caterpillarRank (n+1) := by
          exact max_le (hrl.trans (caterpillarRank_strict.monotone (by omega)))
            (hrr.trans (caterpillarRank_strict.monotone (by omega)))
        have hchoose := Nat.choose_le_choose 2 hv
        have hw : min l.rank r.rank ≤ 1 := by
          rcases hsmall with h | h
          · have hl' : l = Tree.leaf := by simpa [h,allTrees] using hl
            exact (min_le_left _ _).trans (by rw [hl']; decide)
          · have hr' : r = Tree.leaf := by simpa [h,allTrees] using hr
            exact (min_le_right _ _).trans (by rw [hr']; decide)
        omega
      · have hl' : l.rank ≤ caterpillarRank n := hrl.trans (caterpillarRank_strict.monotone (by omega))
        have hr' : r.rank ≤ caterpillarRank n := hrr.trans (caterpillarRank_strict.monotone (by omega))
        have hv := max_le hl' hr'
        have hw := (min_le_left l.rank r.rank).trans hl'
        have hchoose := Nat.choose_le_choose 2 hv
        have hinc := Nat.choose_le_choose 2 (Nat.succ_le_of_lt (caterpillarRank_lt_succ n))
        rw [choose_next] at hinc
        omega

private theorem low_eq_balanced (n : ℕ) (hn : 1 ≤ n) : low n = balancedRank n := by
  obtain ⟨t,ht,hr⟩ := chosen_low n hn
  have hm : ((support n).toList.min?) = some (balancedRank n) := by
    apply List.min?_eq_some_iff.mpr
    rw [← hr]
    refine ⟨Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨t,ht,rfl⟩), ?_⟩
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hb)
    rw [hr]
    exact lower_rank_bound hu
  simp [low, hm]

private theorem high_eq_caterpillar (n : ℕ) (hn : 1 ≤ n) : high n = caterpillarRank n := by
  obtain ⟨t,ht,hr⟩ := chosen_high n hn
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact upper_rank_bound hu
  · have hmem : caterpillarRank n ∈ support n := Finset.mem_image.mpr ⟨t,ht,hr⟩
    exact Finset.le_sup (f:=id) hmem

/-- Balanced root splits give the extremal even and odd recurrences. -/
theorem low_recurrence (n : ℕ) (hn : 1 ≤ n) :
    low (2*n) = (low n).choose 2 + low n + 1 ∧
    low (2*n+1) = (low (n+1)).choose 2 + low n + 1 := by
  rw [low_eq_balanced n hn, low_eq_balanced (2*n) (by omega),
    low_eq_balanced (2*n+1) (by omega), low_eq_balanced (n+1) (by omega)]
  exact ⟨bal_even hn,bal_odd hn⟩

/-- Attained upper extrema obey the caterpillar recurrence. -/
theorem high_recurrence (n : ℕ) (hn : 1 ≤ n) :
    high (n+1) = (high n).choose 2 + 2 := by
  rw [high_eq_caterpillar n hn, high_eq_caterpillar (n+1) (by omega)]
  exact cat_succ hn

/-- Both extrema are at least two once the leaf count is at least two. -/
theorem ranks_ge_two (n : ℕ) (hn : 2 ≤ n) : 2 ≤ low n ∧ 2 ≤ high n := by
  rw [low_eq_balanced n (by omega), high_eq_caterpillar n (by omega)]
  have hl : balancedRank 2 = 2 := by norm_num [balancedRank]
  have hh : caterpillarRank 2 = 2 := by decide
  exact ⟨hl ▸ balancedRank_strict.monotone hn, hh ▸ caterpillarRank_strict.monotone hn⟩

/-- The caterpillar sequence is the balanced sequence on the dyadic subsequence, plus one. -/
theorem max_low_power (n : ℕ) (hn : 2 ≤ n) : high n = 1 + low (2^(n-2)) := by
  suffices hs : ∀ k : ℕ, high (k+2) = 1 + low (2^k) by
    simpa [Nat.sub_add_cancel hn] using hs (n-2)
  intro k
  induction k with
  | zero =>
    have hl : low 1 = 1 := by simp [low,support,allTrees,Tree.rank]
    have hh : high 1 = 1 := by simp [high,support,allTrees,Tree.rank]
    rw [show 0+2 = 1+1 by decide, high_recurrence 1 (by decide), hh, show 2^0=1 by decide, hl]
    decide
  | succ k ih =>
    rw [show k.succ+2 = (k+2)+1 by omega, high_recurrence (k+2) (by omega), ih,
      pow_succ (2:ℕ), mul_comm (2^k) 2, (low_recurrence _ (Nat.two_pow_pos k)).1]
    rw [add_comm 1 (low (2^k)), choose_next]
    omega

/-- The thresholds at four leaves persist by monotonicity of both extremal sequences. -/
theorem ranks_at_least_four (n : ℕ) (hn : 4 ≤ n) : 4 ≤ low n ∧ 5 ≤ high n := by
  rw [low_eq_balanced n (by omega), high_eq_caterpillar n (by omega)]
  have hl : balancedRank 4 = 4 := by norm_num [balancedRank, Nat.choose]
  have hh : caterpillarRank 4 = 5 := by decide
  exact ⟨hl ▸ balancedRank_strict.monotone hn, hh ▸ caterpillarRank_strict.monotone hn⟩

end CPExtrema
