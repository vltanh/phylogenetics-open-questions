module

public import WernQuartets.Defs

public section

open scoped BigOperators

namespace WernQuartets

private theorem rank_split {n : ℕ} (q : Quartet n) (rank : Fin n → ℕ) (a b c d : Fin n)
    (hs : SameLeaves q a b c d)
    (ht : max (rank a) (rank b) < min (rank c) (rank d)) :
    q ∈ caterpillar rank ↔ Split q a b c d := by
  have mem (i : Fin 4) : q i = a ∨ q i = b ∨ q i = c ∨ q i = d := by
    have hx : q i ∈ Set.range q := ⟨i, rfl⟩
    rw [show Set.range q = _ from hs] at hx
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  have m0 := mem 0
  have m1 := mem 1
  have m2 := mem 2
  have m3 := mem 3
  have h01 := q.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have h02 := q.injective.ne (by decide : (0 : Fin 4) ≠ 2)
  have h03 := q.injective.ne (by decide : (0 : Fin 4) ≠ 3)
  have h12 := q.injective.ne (by decide : (1 : Fin 4) ≠ 2)
  have h13 := q.injective.ne (by decide : (1 : Fin 4) ≠ 3)
  have h23 := q.injective.ne (by decide : (2 : Fin 4) ≠ 3)
  simp only [caterpillar, Set.mem_ofPred_eq, Split, SamePair, max_lt_iff, lt_min_iff] at ht ⊢
  grind

private theorem rotate_leaves {n : ℕ} {q : Quartet n} {a b c d : Fin n}
    (hs : SameLeaves q a b c d) : SameLeaves q b c d a := by
  unfold SameLeaves at *
  rw [hs]
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem second_last {n : ℕ} {q : Quartet n} {a b c d : Fin n}
    (hs : SameLeaves q a b c d) : SameLeaves q a c d b := by
  unfold SameLeaves at *
  rw [hs]
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

set_option maxHeartbeats 600000 in
/-- Lemma 1, the local support on four leaves distinguished by their bottom ports. -/
theorem support_description {ell : ℕ} (h : 6 ≤ ell) (q : Quartet ell) :
    (∀ x i j k : Fin ell, x.val < 2 → 2 ≤ i.val → i < j → j < k →
      SameLeaves q x i j k →
      (q ∈ cycleSupport ell ↔ Split q x i j k ∨ Split q i j k x)) ∧
    (∀ a b i j : Fin ell, a.val = 0 → b.val = 1 → 2 ≤ i.val → i < j →
      SameLeaves q a b i j →
      (q ∈ cycleSupport ell ↔ Split q a i j b ∨ Split q a b i j)) ∧
    (∀ i j k l : Fin ell, 2 ≤ i.val → i < j → j < k → k < l →
      SameLeaves q i j k l → (q ∈ cycleSupport ell ↔ Split q i j k l)) := by
  simp only [cycleSupport, Set.mem_union]
  refine ⟨?_, ?_, ?_⟩
  · intro x i j k hx hi hij hjk hs
    have hl := rank_split q leftRank x i j k hs (by unfold leftRank; omega)
    have hr := rank_split q rightRank i j k x (rotate_leaves hs)
      (by unfold rightRank; split_ifs <;> omega)
    rw [hl, hr]
    by_cases h0 : x.val = 0
    · rw [rank_split q geneticRank x i j k hs (by unfold geneticRank; split_ifs <;> omega)]
      tauto
    · rw [rank_split q geneticRank i j k x (rotate_leaves hs)
        (by unfold geneticRank; split_ifs <;> omega)]
      tauto
  · intro a b i j ha hb hi hij hs
    have hg := rank_split q geneticRank a i j b (second_last hs)
      (by unfold geneticRank; split_ifs <;> omega)
    have hl := rank_split q leftRank a b i j hs (by unfold leftRank; omega)
    have hr := rank_split q rightRank i j a b (rotate_leaves (rotate_leaves hs))
      (by unfold rightRank; split_ifs <;> omega)
    rw [hg, hl, hr]
    have hflip : Split q i j a b ↔ Split q a b i j := by
      unfold Split
      tauto
    rw [hflip]
    tauto
  · intro i j k l hi hij hjk hkl hs
    rw [rank_split q geneticRank i j k l hs (by unfold geneticRank; split_ifs <;> omega),
      rank_split q leftRank i j k l hs (by unfold leftRank; omega),
      rank_split q rightRank i j k l hs (by unfold rightRank; split_ifs <;> omega)]
    simp only [or_self]

/-- Theorem 2, local choices parameterize maximum-support trees without duplicates. -/
theorem local_maximizers {ell : ℕ} (h : 6 ≤ ell) :
    Function.Injective (placementProfile (ell := ell)) ∧
      Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) ∧
      Set.ncard (fits ell (cycleSupport ell)) = Nat.choose (ell-1) 2 - 1 := by
  sorry

/-- Theorem 3, the maximum-score trees are exactly the independent local resolutions. -/
theorem global_maximizers {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    Function.Injective (planProfile S) ∧
      Set.range (planProfile S) = maximizers n (networkSupport S) ∧
      (∀ T ∈ maximizers n (networkSupport S), quartetSupport (networkSupport S) T =
        Nat.choose n 4) ∧
      Set.ncard (maximizers n (networkSupport S)) =
        ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) := by
  sorry

/-- Theorem 4, the central cherry is optimal and cannot be obtained by any cycle-edge deletion. -/
theorem six_cycle_obstruction :
    ∃ p : Placement 6, p.leftGap = 2 ∧ p.rightGap = 2 ∧ p.cherry = true ∧
      placementProfile p ∈ maximizers 6 (cycleSupport 6) ∧
      ∀ cut : Fin 6, placementProfile p ≠ edgeDeletedCycleProfile cut := by
  sorry

/-- Theorem 4, uniform ties on completed six-cycle support select the genetic tree with chance one ninth. -/
theorem six_cycle_uniform :
    uniformSuccess (cycleSupport 6) (caterpillar geneticRank) = (1 : ℚ) / 9 := by
  sorry

private def extreme {ell : ℕ} (h : 6 ≤ ell) : Placement ell :=
  ⟨1, ell - 3, false, le_rfl, by omega, by omega, by simp⟩

private theorem extreme_unique {ell : ℕ} (h : 6 ≤ ell) (p : Placement ell)
    (hp : mostSeparated p) : p = extreme h := by
  rcases p with ⟨i, j, c, hi, hij, hj, hc⟩
  change i = 1 ∧ j = ell - 3 at hp
  rcases hp with ⟨rfl, rfl⟩
  cases c
  · rfl
  · have := hc rfl
    omega

/-- The change of order is confined to the two extreme pairs of ranks. -/
private theorem rank_change {ell : ℕ} (h : 6 ≤ ell) (x y : Fin ell) :
    (placementRank (extreme h) x < placementRank (extreme h) y ↔
     geneticRank x < geneticRank y) ∨
    (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) ∨
    (x.val = 1 ∧ y.val = ell - 1) ∨ (x.val = ell - 1 ∧ y.val = 1) := by
  simp only [placementRank, geneticRank, extreme]
  split_ifs <;> omega

private theorem rank_end {ell : ℕ} (h : 6 ≤ ell) (x y : Fin ell) (hne : x ≠ y) :
    1 ≤ max (geneticRank x) (geneticRank y) ∧
    4 ≤ max (placementRank (extreme h) x) (placementRank (extreme h) y) ∧
    min (geneticRank x) (geneticRank y) ≤ ell - 2 ∧
    min (placementRank (extreme h) x) (placementRank (extreme h) y) ≤ 3*(ell-3)+2 := by
  simp only [placementRank, geneticRank, extreme]
  split_ifs <;> omega

private theorem rank_cross {ell : ℕ} (h : 6 ≤ ell) (x y : Fin ell)
    (a : ℕ) (ha : a = 0 ∨ a = 1) :
    let r := if a = 0 then geneticRank else placementRank (extreme h)
    let s := if a = 0 then placementRank (extreme h) else geneticRank
    r x < r y → (if a = 0 then 1 else 4) < r y →
    r x < (if a = 0 then ell-2 else 3*(ell-3)+2) → s x < s y := by
  dsimp only
  rcases rank_change h x y with he|he|he|he|he
  · rcases ha with rfl | rfl <;> simp [he] <;> tauto
  all_goals
    rcases ha with rfl | rfl <;>
      simp only [one_ne_zero, ↓reduceIte] <;> simp only [geneticRank, placementRank, extreme] <;> split_ifs <;> omega

private theorem pair_order {ell : ℕ} (h : 6 ≤ ell) (x y z w : Fin ell)
    (hxy : x ≠ y) (hzw : z ≠ w) :
    let p := placementRank (extreme h)
    max (p x) (p y) < min (p z) (p w) ↔
      max (geneticRank x) (geneticRank y) < min (geneticRank z) (geneticRank w) := by
  dsimp only
  have h₁ := rank_end h x y hxy
  have h₂ := rank_end h z w hzw
  constructor
  · intro hp
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨rank_cross h x z 1 (.inr rfl) ?_ ?_ ?_, rank_cross h x w 1 (.inr rfl) ?_ ?_ ?_⟩,
      rank_cross h y z 1 (.inr rfl) ?_ ?_ ?_, rank_cross h y w 1 (.inr rfl) ?_ ?_ ?_⟩ <;>
      simp only [one_ne_zero, ↓reduceIte] <;> omega
  · intro hg
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨rank_cross h x z 0 (.inl rfl) ?_ ?_ ?_, rank_cross h x w 0 (.inl rfl) ?_ ?_ ?_⟩,
      rank_cross h y z 0 (.inl rfl) ?_ ?_ ?_, rank_cross h y w 0 (.inl rfl) ?_ ?_ ?_⟩ <;>
      simp only [↓reduceIte] <;> omega

private theorem extreme_profile {ell : ℕ} (h : 6 ≤ ell) :
    placementProfile (extreme h) = caterpillar geneticRank := by
  ext q
  have h01 := q.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have h23 := q.injective.ne (by decide : (2 : Fin 4) ≠ 3)
  have hc : (extreme h).cherry = false := rfl
  simp only [placementProfile, Set.mem_ofPred_eq, hc, Bool.false_eq_true, false_and, ite_false,
    caterpillar, pair_order h _ _ _ _ h01 h23, pair_order h _ _ _ _ h23 h01]

/-- Theorem 5, the opposite extreme attachments uniquely recover the genetic profile. -/
theorem select_genetic {n s : ℕ} (_hn : 4 ≤ n) (S : Scaffold n s) :
    ∃! plan : (c : Fin S.count) → Placement (S.size c),
      (∀ c, mostSeparated (plan c)) ∧ planProfile S plan = geneticProfile S := by
  refine ⟨fun c => extreme (S.large c), ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · unfold planProfile geneticProfile
    exact congrArg (spliced S) (funext fun c => extreme_profile (S.large c))
  · intro p hp
    exact funext fun c => extreme_unique (S.large c) (p c) (hp.1 c)

/-- Theorem 6, exact pass witnesses for the published QFM run on six-cycle support.
The initialization, terminal three-taxon cases and gluing are specified in the manuscript. -/
theorem qfm_pass_witness :
    let X : Finset FmTaxon := {0,1,2,3,4,5}
    let Y : Finset FmTaxon := {0,1,2,3,6}
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    validPass X Q {1,2} ∅ [0,3,1,4,2,5] ∧
    improvingPrefix Q {1,2} [0,3,1,4,2,5] 2 ∧
    validPass X Q {0,1,2,3} ∅ [1,0,4,5,2,3] ∧
    stationaryPass Q {0,1,2,3} [1,0,4,5,2,3] ∧
    validPass Y R {0,6} ∅ [1,0,3,6,2] ∧
    improvingPrefix R {0,6} [1,0,3,6,2] 1 ∧
    validPass Y R {0,1,6} ∅ [0,3,1,2,6] ∧
    stationaryPass R {0,1,6} [0,3,1,2,6] ∧
    validPass {0,1,6,7} U {0,1} ∅ [] := by
  sorry

private theorem ordinary_not_supported {n : ℕ} (q : Quartet n)
    (a : 2 ≤ (q 0).val) (b : 2 ≤ (q 1).val) (c : 2 ≤ (q 2).val) (d : 2 ≤ (q 3).val)
    (h : ((q 3) < q 0 ∧ q 0 < q 1 ∧ q 1 < q 2) ∨
      ((q 1) < q 2 ∧ q 2 < q 3 ∧ q 3 < q 0)) :
    q ∉ cycleSupport n := by
  simp only [cycleSupport, Set.mem_union, caterpillar, Set.mem_ofPred_eq]
  rintro ((hg | hl) | hr)
  · unfold geneticRank at hg
    split_ifs at hg <;> omega
  · unfold leftRank at hl
    omega
  · unfold rightRank at hr
    split_ifs at hr <;> omega

private theorem rotated_rank {n : ℕ} (cut x : Fin n) (hx : 2 ≤ x.val) :
    (geneticRank x + n - cut.val) % n =
      if cut.val < x.val then x.val - 1 - cut.val else x.val - 1 + n - cut.val := by
  have he : geneticRank x = x.val - 1 := by unfold geneticRank; split_ifs <;> omega
  rw [he]
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

/-- An interior cut misses a required ordinary quartet, except possibly the
middle cut of a six-cycle. The cut index is the first surviving genetic rank. -/
theorem interior_cut_excluded {n : ℕ} (hn : 6 ≤ n) (cut : Fin n)
    (hlo : 2 ≤ cut.val) (hhi : cut.val ≤ n - 2) (hne : n ≠ 6 ∨ cut.val ≠ 3) :
    ¬ edgeDeletedCycleProfile cut ⊆ cycleSupport n := by
  let a : Fin n := ⟨cut.val + 1, by omega⟩
  let b : Fin n := ⟨if 4 ≤ cut.val then cut.val - 2 else cut.val + 2, by split <;> omega⟩
  let c : Fin n := ⟨if 4 ≤ cut.val then cut.val - 1 else cut.val + 3, by split <;> omega⟩
  let d := cut
  let q : Quartet n := ⟨![a,b,c,d], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp [a, b, c, d, Fin.ext_iff] at hij
    all_goals split_ifs at hij <;> omega⟩
  have e0 : q 0 = a := rfl
  have e1 : q 1 = b := rfl
  have e2 : q 2 = c := rfl
  have e3 : q 3 = d := rfl
  have ha : 2 ≤ a.val := by simp only [a]; omega
  have hb : 2 ≤ b.val := by simp only [b]; split <;> omega
  have hc : 2 ≤ c.val := by simp only [c]; split <;> omega
  have hd : 2 ≤ d.val := hlo
  have miss : q ∉ cycleSupport n := by
    apply ordinary_not_supported
    all_goals simp only [e0, e1, e2, e3, a, b, c, d, Fin.lt_def]; (try split_ifs) <;> omega
  intro h
  apply miss
  apply h
  simp only [edgeDeletedCycleProfile, caterpillar, Set.mem_ofPred_eq, e0, e1, e2, e3,
    rotated_rank cut a ha, rotated_rank cut b hb, rotated_rank cut c hc, rotated_rank cut d hd]
  left
  simp only [a, b, c, d]
  split_ifs <;> omega

private theorem rotation_at_zero {n : ℕ} (c : Fin n) :
    (0 + n - c.val) % n = if c.val = 0 then 0 else n - c.val := by
  rw [Nat.zero_add]
  split
  · next hc => simp [hc]
  · exact Nat.mod_eq_of_lt (by omega)

/-- No interior bottom cherry is obtainable by deleting an unmarked cycle edge. -/
theorem interior_cherry_obstruction {n : ℕ} (p : Placement n)
    (hc : p.cherry = true) (hl : 2 ≤ p.leftGap) (hr : p.leftGap ≤ n - 4)
    (cut : Fin n) : placementProfile p ≠ edgeDeletedCycleProfile cut := by
  have hn : 6 ≤ n := by omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let u : Fin n := ⟨2, by omega⟩
  let v : Fin n := ⟨3, by omega⟩
  let w : Fin n := ⟨n-2, by omega⟩
  let z : Fin n := ⟨n-1, by omega⟩
  have ha : geneticRank a = 0 := rfl
  have hb : geneticRank b = n - 1 := rfl
  have hu : 2 ≤ u.val := le_rfl
  have hv : 2 ≤ v.val := by change 2 ≤ 3; decide
  have hw : 2 ≤ w.val := by simp only [w]; omega
  have hz : 2 ≤ z.val := by simp only [z]; omega
  have pa : placementRank p a = 3*p.leftGap+1 := rfl
  have pu : placementRank p u = 3 := rfl
  have pv : placementRank p v = 6 := rfl
  have pw : placementRank p w = 3*(n-2-1) := by
    simp only [placementRank, w]
    split_ifs <;> omega
  have pz : placementRank p z = 3*(n-1-1) := by
    simp only [placementRank, z]
    split_ifs <;> omega
  intro he
  by_cases h1 : cut.val = 1
  · let q : Quartet n := ⟨![a,u,w,z], by
      intro i j h
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals simp [a,u,w,z,Fin.ext_iff] at h
      all_goals omega⟩
    have hq : q ∈ placementProfile p := by
      have hnot : ¬ bothBottom q := by
        rintro ⟨_, i, hi⟩
        fin_cases i
        · exact Nat.zero_ne_one hi
        · exact (Nat.ne_of_gt hu) hi
        · exact (Nat.ne_of_gt hw) hi
        · exact (Nat.ne_of_gt hz) hi
      simp only [placementProfile, Set.mem_ofPred_eq, hnot, and_false, ite_false,
        caterpillar]
      left
      change max (placementRank p a) (placementRank p u) < min (placementRank p w) (placementRank p z)
      rw [pa, pu, pw, pz]
      omega
    rw [he] at hq
    change max ((geneticRank a+n-cut.val)%n) ((geneticRank u+n-cut.val)%n) <
        min ((geneticRank w+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) ∨
      max ((geneticRank w+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) <
        min ((geneticRank a+n-cut.val)%n) ((geneticRank u+n-cut.val)%n) at hq
    rw [ha, rotation_at_zero cut, rotated_rank cut u hu,
      rotated_rank cut w hw, rotated_rank cut z hz] at hq
    simp only [u,w,z] at hq
    split_ifs at hq <;> omega
  by_cases h2 : cut.val = n-1
  · let q : Quartet n := ⟨![a,z,u,v], by
      intro i j h
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals simp [a,z,u,v,Fin.ext_iff] at h
      all_goals omega⟩
    have hq : q ∈ placementProfile p := by
      have hnot : ¬ bothBottom q := by
        rintro ⟨_, i, hi⟩
        fin_cases i
        · exact Nat.zero_ne_one hi
        · exact (Nat.ne_of_gt hz) hi
        · exact (Nat.ne_of_gt hu) hi
        · exact (Nat.ne_of_gt hv) hi
      simp only [placementProfile, Set.mem_ofPred_eq, hnot, and_false, ite_false,
        caterpillar]
      right
      change max (placementRank p u) (placementRank p v) < min (placementRank p a) (placementRank p z)
      rw [pa, pu, pv, pz]
      omega
    rw [he] at hq
    change max ((geneticRank a+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) <
        min ((geneticRank u+n-cut.val)%n) ((geneticRank v+n-cut.val)%n) ∨
      max ((geneticRank u+n-cut.val)%n) ((geneticRank v+n-cut.val)%n) <
        min ((geneticRank a+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) at hq
    rw [ha, rotation_at_zero cut, rotated_rank cut u hu,
      rotated_rank cut v hv, rotated_rank cut z hz] at hq
    simp only [u,v,z] at hq
    split_ifs at hq <;> omega
  let q : Quartet n := ⟨![a,b,u,z], by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp [a,b,u,z,Fin.ext_iff] at h
    all_goals omega⟩
  have hq : q ∈ placementProfile p := by
    have hbq : bothBottom q := ⟨⟨0,rfl⟩, ⟨1,rfl⟩⟩
    simp only [placementProfile, Set.mem_ofPred_eq, hc, hbq, and_self, ↓reduceIte]
    exact .inl ⟨Nat.zero_lt_succ _, Nat.lt_succ_self 1⟩
  rw [he] at hq
  change max ((geneticRank a+n-cut.val)%n) ((geneticRank b+n-cut.val)%n) <
      min ((geneticRank u+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) ∨
    max ((geneticRank u+n-cut.val)%n) ((geneticRank z+n-cut.val)%n) <
      min ((geneticRank a+n-cut.val)%n) ((geneticRank b+n-cut.val)%n) at hq
  rw [ha, hb, rotation_at_zero cut, rotated_rank cut u hu,
    rotated_rank cut z hz, Nat.mod_eq_sub_mod (show n ≤ n-1+n-cut.val by omega),
    Nat.mod_eq_of_lt (show n-1+n-cut.val-n < n by omega)] at hq
  simp only [u,z] at hq
  split_ifs at hq <;> omega

end WernQuartets
