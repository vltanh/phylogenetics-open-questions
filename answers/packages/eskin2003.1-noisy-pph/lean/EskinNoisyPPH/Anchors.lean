module

public import EskinNoisyPPH.Equivalence

public section

open scoped BigOperators

namespace EskinNoisyPPH

variable {n m K : ℕ}

private def originalRows (h : Phase (n + (K + 1)) m) : Phase n m :=
  fun i => h (i.castAdd (K + 1))

private def anchorCharge (h : Phase (n + (K + 1)) m) (q : Fin (K + 1)) : Cost :=
  ∑ j, if call (h (q.natAdd n) false j) (h (q.natAdd n) true j) = 0 then 0 else 1

private theorem anchored_cost (observed : Fin n → Hap m) (h : Phase (n + (K + 1)) m) :
    totalCost (homozygousCosts (anchored observed K)) h =
      totalCost (homozygousCosts observed) (originalRows h) + ∑ q, anchorCharge h q := by
  rw [totalCost, Fin.sum_univ_add, totalCost]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [originalRows, homozygousCosts, anchored]
    split <;> simp_all
  · apply Finset.sum_congr rfl
    intro q _
    unfold anchorCharge
    apply Finset.sum_congr rfl
    intro j _
    simp [homozygousCosts, anchored, zeroAnc, call]
    split <;> rfl

private theorem all_zero_of_call {x y : Bool} (h : call x y = 0) : x = false ∧ y = false := by
  cases x <;> cases y <;> simp_all [call]

private theorem unchanged_anchor (observed : Fin n → Hap m) (h : Phase (n + (K + 1)) m)
    (hc : totalCost (homozygousCosts (anchored observed K)) h ≤ (K : Cost)) :
    ∃ q : Fin (K + 1), h (q.natAdd n) false = zeroAnc m := by
  by_contra! hnone
  have hcharge (q : Fin (K + 1)) : (1 : Cost) ≤ anchorCharge h q := by
    have hex : ∃ j, call (h (q.natAdd n) false j) (h (q.natAdd n) true j) ≠ 0 := by
      by_contra! hcall
      apply hnone q
      funext j
      exact (all_zero_of_call (hcall j)).1
    obtain ⟨j, hj⟩ := hex
    unfold anchorCharge
    have hs := Finset.single_le_sum
      (f := fun k => if call (h (q.natAdd n) false k) (h (q.natAdd n) true k) = 0 then (0 : Cost) else 1)
      (s := Finset.univ) (fun k _ => by split <;> simp) (Finset.mem_univ j)
    simpa [hj] using hs
  have hsum : ((K + 1 : ℕ) : Cost) ≤ ∑ q, anchorCharge h q := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun q _ => hcharge q)
  rw [anchored_cost] at hc
  have hlow := hsum.trans ((le_add_of_nonneg_left zero_le).trans hc)
  exact (Nat.not_succ_le_self K) (WithTop.coe_le_coe.mp hlow)

/-- The all-zero anchors force a zero ancestor within the complete-data flip budget. -/
theorem free_ancestry_anchor_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree none h ∧
      totalCost (homozygousCosts (anchored observed K)) h ≤ (K : Cost)) ↔
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) := by
  constructor
  · rintro ⟨h, ht, hc⟩
    obtain ⟨q, hq⟩ := unchanged_anchor observed h hc
    have hb := (observed_root_pair_tests h (q.natAdd n) false).mp (tree_implies_pair_tests none h ht)
    rw [hq] at hb
    have hsmall : allPairTests (some (zeroAnc m)) (originalRows h) := by
      intro j k hjk
      obtain ⟨a, ha, hn⟩ := hb j k hjk
      refine ⟨a, ha, ?_⟩
      rintro ⟨i, copy, he⟩
      exact hn ⟨i.castAdd (K + 1), copy, he⟩
    rw [anchored_cost] at hc
    exact ⟨originalRows h, (tree_iff_pair_tests _ _).mpr hsmall,
      (le_add_of_nonneg_right zero_le).trans hc⟩
  · rintro ⟨h, ht, hc⟩
    let big : Phase (n + (K + 1)) m := Fin.addCases h fun _ _ => zeroAnc m
    have hb : allPairTests none big := by
      intro j k hjk
      obtain ⟨a, ha, hn⟩ := tree_implies_pair_tests _ h ht j k hjk
      refine ⟨a, by simp [allowedOmission], ?_⟩
      rintro ⟨i, copy, he⟩
      apply Fin.addCases (m := n) (n := K + 1) (motive := fun i =>
        (big i copy j, big i copy k) = a → False) _ _ i he
      · intro p hleft
        exact hn ⟨p, copy, by simpa [big] using hleft⟩
      · intro q hright
        have hzero : (zeroAnc m j, zeroAnc m k) = a := by simpa [big] using hright
        exact ha (zeroAnc m) rfl hzero.symm
    refine ⟨big, (tree_iff_pair_tests none big).mpr hb, ?_⟩
    rw [anchored_cost]
    have hrows : originalRows big = h := by funext i; simp [originalRows, big]
    have hanchors (q : Fin (K + 1)) : anchorCharge big q = 0 := by
      simp [anchorCharge, big, zeroAnc, call]
    simpa [hrows, hanchors] using hc

end EskinNoisyPPH
