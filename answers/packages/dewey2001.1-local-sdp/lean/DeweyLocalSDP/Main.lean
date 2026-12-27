import DeweyLocalSDP.Defs

open scoped BigOperators
open DeweyLocalSDP

namespace DeweyLocalSDPChallenge

variable {n m : ℕ}

private theorem legal_isChain {path : List (Point n m)} :
    Legal path ↔ path.IsChain Step := by
  simp [Legal, List.isChain_iff_getElem]

private theorem legal_length {path : List (Point n m)} (h : Legal path) :
    path.length ≤ min n m := by
  have bounds (i : ℕ) (hi : i < path.length) :
      i ≤ (path[i].1).val ∧ i ≤ (path[i].2).val := by
    induction i with
    | zero => simp
    | succ i ih =>
        have hi' : i < path.length := by omega
        have hstep := h i hi
        have hiBounds := ih hi'
        have hfirst : (path[i].1).val < (path[i+1].1).val := hstep.1
        have hsecond : (path[i].2).val < (path[i+1].2).val := hstep.2.1
        exact ⟨by omega, by omega⟩
  by_cases hz : path.length = 0
  · simp [hz]
  let i := path.length - 1
  have hi : i < path.length := by dsimp [i]; omega
  have ⟨h₁, h₂⟩ := bounds i hi
  have hn := (path[i].1).isLt
  have hm := (path[i].2).isLt
  dsimp [i] at *
  omega

theorem pool_membership (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (path : List (Point n m)) :
    path ∈ pool p v k ↔ path ≠ [] ∧ Legal path ∧
      (∃ u ∈ p.starts, path.head? = some u) ∧ path.getLast? = some v ∧
      min path.length p.minimum = k := by
  classical
  simp only [pool, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨path.length, Finset.mem_range.mpr (by have := legal_length h.2.1; omega), ?_⟩
  exact Finset.mem_image.mpr ⟨path.get, Finset.mem_univ _, List.ofFn_get path⟩

private theorem legal_append {path : List (Point n m)} {u v : Point n m}
    (hlast : path.getLast? = some u) :
    Legal (path ++ [v]) ↔ Legal path ∧ Step u v := by
  rw [legal_isChain, legal_isChain, List.isChain_append]
  simp [hlast]

private theorem weight_append (p : LocalProblem n m) {path : List (Point n m)}
    {u v : Point n m} (hlast : path.getLast? = some u) :
    weight p (path ++ [v]) = p.pair v * p.gap u v * weight p path := by
  induction path with
  | nil => simp at hlast
  | cons a path ih =>
      cases path with
      | nil =>
          obtain rfl : a = u := by simpa using hlast
          simp [weight]
          ring
      | cons b path =>
          have ht : (b :: path).getLast? = some u := by simpa using hlast
          have hb := ih ht
          simp only [weight] at hb ⊢
          simp only [List.cons_append, List.head?_cons, Option.map_some, Option.getD_some,
            List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.map_cons, List.prod_cons] at hb ⊢
          calc
            _ = p.pair a * p.gap a b * (p.pair b *
                (List.map (fun (q, r) => p.gap q r * p.pair r)
                  ((b :: (path ++ [v])).zip (path ++ [v]))).prod) := by ring
            _ = _ := by rw [hb]; ring

private theorem singleton_pool (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    [v] ∈ pool p v k ↔ StartOK p v k := by
  have hm : min 1 p.minimum = 1 := min_eq_left p.minimum_positive
  rw [pool_membership, legal_isChain]
  simp [StartOK, hm, eq_comm, and_comm]

private theorem predecessor_iff (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (u : Point n m) (j : ℕ) :
    (u, j) ∈ predecessorStates p v k ↔
      (1 ≤ j ∧ j ≤ p.minimum) ∧ Step u v ∧ min (j + 1) p.minimum = k := by
  classical
  simp [predecessorStates]

private theorem pool_append (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (path : List (Point n m)) (h : path ≠ []) :
    path ++ [v] ∈ pool p v k ↔
      ∃ u j, (u, j) ∈ predecessorStates p v k ∧ path ∈ pool p u j := by
  obtain ⟨u, hu⟩ : ∃ u, path.getLast? = some u := by
    cases he : path.getLast? with
    | none => exact False.elim (h (List.getLast?_eq_none_iff.mp he))
    | some u => exact ⟨u, rfl⟩
  have hlen : 0 < path.length := List.length_pos_iff.mpr h
  have hcap : min (min path.length p.minimum + 1) p.minimum =
      min (path.length + 1) p.minimum := by omega
  have hne : path ++ [v] ≠ [] := by simp
  have hhead : (path ++ [v]).head? = path.head? := List.head?_append_of_ne_nil _ h
  have hlast : (path ++ [v]).getLast? = some v := by simp
  rw [pool_membership, legal_append hu, hhead, hlast, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨_, ⟨hLegal, hstep⟩, hstart, _, hk⟩
    refine ⟨u, min path.length p.minimum, ?_, ?_⟩
    · have hm := p.minimum_positive
      exact (predecessor_iff _ _ _ _ _).mpr ⟨⟨by omega, by omega⟩, hstep, hcap.trans hk⟩
    · exact (pool_membership _ _ _ _).mpr ⟨h, hLegal, hstart, hu, rfl⟩
  · rintro ⟨u', j, hz, hp⟩
    obtain ⟨_, hLegal, hstart, hu', hj⟩ := (pool_membership _ _ _ _).mp hp
    obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hu)
    obtain ⟨_, hstep, hk⟩ := (predecessor_iff _ _ _ _ _).mp hz
    exact ⟨hne, ⟨hLegal, hstep⟩, hstart, rfl, hcap.symm.trans (hj ▸ hk)⟩

private noncomputable def starter (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : Finset (List (Point n m)) := by
  classical
  exact if StartOK p v k then {[v]} else ∅

private def snocEmbedding (v : Point n m) :
    List (Point n m) ↪ List (Point n m) :=
  ⟨fun path => path ++ [v], fun _ _ h => List.append_cancel_right h⟩

private noncomputable def appendPool (p : LocalProblem n m) (v : Point n m)
    (z : State n m) : Finset (List (Point n m)) :=
  (pool p z.1 z.2).map (snocEmbedding v)

private theorem mem_appendPool (p : LocalProblem n m) (v : Point n m)
    (z : State n m) (path : List (Point n m)) :
    path ∈ appendPool p v z ↔ ∃ priorPath ∈ pool p z.1 z.2, priorPath ++ [v] = path := by
  exact Finset.mem_map

private theorem pool_partition (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    pool p v k = starter p v k ∪ (predecessorStates p v k).biUnion (appendPool p v) := by
  classical
  ext path
  rw [Finset.mem_union, Finset.mem_biUnion]
  induction path using List.reverseRecOn with
  | nil =>
      by_cases hs : StartOK p v k <;> simp [pool_membership, starter, mem_appendPool, hs]
  | append_singleton path w ih =>
      by_cases hv : w = v
      · subst w
        cases path with
        | nil =>
            simp only [List.nil_append, singleton_pool]
            have hEmpty : ¬ ∃ z ∈ predecessorStates p v k, [v] ∈ appendPool p v z := by
              rintro ⟨z, _, hz⟩
              obtain ⟨priorPath, hp, he⟩ := (mem_appendPool _ _ _ _).mp hz
              have hne := (pool_membership _ _ _ _).mp hp |>.1
              have hlen := congrArg List.length he
              simp at hlen
              exact hne hlen
            by_cases hs : StartOK p v k <;> simp [starter, hEmpty, hs]
        | cons a path =>
            rw [pool_append p v k _ (List.cons_ne_nil _ _)]
            have hNot : (a :: path) ++ [v] ∉ starter p v k := by
              by_cases hs : StartOK p v k <;> simp [starter, hs]
            rw [or_iff_right hNot]
            simp only [mem_appendPool]
            constructor
            · rintro ⟨u, j, hz, hp⟩
              exact ⟨(u, j), hz, a :: path, hp, rfl⟩
            · rintro ⟨⟨u, j⟩, hz, priorPath, hp, he⟩
              obtain rfl : priorPath = a :: path := List.append_cancel_right he
              exact ⟨u, j, hz, hp⟩
      · have hNoLeft : path ++ [w] ∉ pool p v k := by
          intro hp
          exact hv (by simpa using (pool_membership _ _ _ _).mp hp |>.2.2.2.1)
        have hNoStarter : path ++ [w] ∉ starter p v k := by
          by_cases h : StartOK p v k
          · intro hp
            have he : path ++ [w] = [v] := by simpa [starter, h] using hp
            have hl := congrArg List.getLast? he
            exact hv (by simpa using hl)
          · simp [starter, h]
        have hNoExtend : ¬ ∃ z ∈ predecessorStates p v k, path ++ [w] ∈ appendPool p v z := by
          rintro ⟨z, _, hz⟩
          obtain ⟨priorPath, _, he⟩ := (mem_appendPool _ _ _ _).mp hz
          have hl := congrArg List.getLast? he
          exact hv (by simpa using hl.symm)
        simp [hNoLeft, hNoStarter, hNoExtend]

private theorem starter_disjoint (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    Disjoint (starter p v k) ((predecessorStates p v k).biUnion (appendPool p v)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro path hs he
  have hst : StartOK p v k := by
    by_contra h
    simp [starter, h] at hs
  have heq : path = [v] := by simpa [starter, hst] using hs
  obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp he
  obtain ⟨priorPath, hp, he⟩ := (mem_appendPool _ _ _ _).mp hz
  have hlen := congrArg List.length (he.trans heq)
  simp at hlen
  exact ((pool_membership _ _ _ _).mp hp).1 hlen

private theorem append_pools_disjoint (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    ((predecessorStates p v k : Finset (State n m)) : Set (State n m)).PairwiseDisjoint
      (appendPool p v) := by
  intro z _ z' _ hne
  apply Finset.disjoint_left.mpr
  intro path h1 h2
  obtain ⟨p1, hp1, he1⟩ := (mem_appendPool _ _ _ _).mp h1
  obtain ⟨p2, hp2, he2⟩ := (mem_appendPool _ _ _ _).mp h2
  obtain rfl : p1 = p2 := List.append_cancel_right (he1.trans he2.symm)
  have hm1 := (pool_membership _ _ _ _).mp hp1
  have hm2 := (pool_membership _ _ _ _).mp hp2
  exact hne (Prod.ext (Option.some.inj (hm1.2.2.2.1.symm.trans hm2.2.2.2.1))
    (hm1.2.2.2.2.symm.trans hm2.2.2.2.2))

set_option linter.unusedVariables false in
theorem partition_count (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    count p v k = bases p v k +
      ∑ z ∈ predecessorStates p v k, count p z.1 z.2 := by
  classical
  unfold count
  rw [pool_partition, Finset.card_union_of_disjoint (starter_disjoint p v k),
    Finset.card_biUnion (append_pools_disjoint p v k)]
  by_cases h : StartOK p v k <;> simp [starter, bases, appendPool, h]

private theorem weighted_appendPool (p : LocalProblem n m) (v : Point n m) (z : State n m) :
    (∑ path ∈ appendPool p v z, weight p path) =
      p.pair v * p.gap z.1 v * total p z.1 z.2 := by
  unfold appendPool total
  rw [Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro path hp
  exact weight_append p ((pool_membership _ _ _ _).mp hp).2.2.2.1

set_option linter.unusedVariables false in
theorem partition_sum (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    total p v k = p.pair v * ((bases p v k : ℝ) +
      ∑ z ∈ predecessorStates p v k, p.gap z.1 v * total p z.1 z.2) := by
  classical
  conv_lhs => unfold total
  rw [pool_partition, Finset.sum_union (starter_disjoint p v k),
    Finset.sum_biUnion (append_pools_disjoint p v k)]
  simp_rw [weighted_appendPool, mul_assoc, ← Finset.mul_sum, mul_add]
  by_cases h : StartOK p v k <;> simp [starter, bases, weight, h]

private def someEmbedding : State n m ↪ Option (State n m) :=
  ⟨some, fun _ _ h => Option.some.inj h⟩

private noncomputable def allBranches (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    Finset (Option (State n m)) := by
  classical
  exact insert none ((predecessorStates p v k).map someEmbedding)

private noncomputable def branchCount (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    Option (State n m) → ℕ
  | none => bases p v k
  | some (u, j) => count p u j

private theorem branch_iff (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (b : Option (State n m)) :
    BranchOK p v k b ↔ b ∈ allBranches p v k ∧ 0 < branchCount p v k b := by
  classical
  cases b with
  | none =>
      by_cases hs : StartOK p v k <;> simp [BranchOK, allBranches, branchCount, bases, hs]
  | some z =>
      rcases z with ⟨u, j⟩
      have hm : some (u, j) ∈ allBranches p v k ↔ (u, j) ∈ predecessorStates p v k := by
        simp only [allBranches, Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_map]
        constructor
        · rintro ⟨z, hz, he⟩
          have he' : z = (u, j) := Option.some.inj he
          simpa [he'] using hz
        · exact fun hz => ⟨(u, j), hz, rfl⟩
      simp [BranchOK, branchCount, hm]

private theorem sum_branches {α : Type} [AddCommMonoid α]
    (p : LocalProblem n m) (v : Point n m) (k : ℕ) (f : Option (State n m) → α) :
    (∑ b ∈ allBranches p v k, f b) = f none + ∑ z ∈ predecessorStates p v k, f (some z) := by
  classical
  have hn : none ∉ (predecessorStates p v k).map someEmbedding := by
    simp [someEmbedding]
  unfold allBranches
  rw [Finset.sum_insert hn, Finset.sum_map]
  rfl

private theorem branch_count_sum (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    (∑ b ∈ allBranches p v k, branchCount p v k b) = count p v k := by
  rw [sum_branches, partition_count p v k hk]
  rfl

private theorem count_mul_mean (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    (count p v k : ℝ) * mean p v k = total p v k := by
  by_cases hc : count p v k = 0
  · have hPool : pool p v k = ∅ := Finset.card_eq_zero.mp hc
    simp [hc, total, hPool]
  · have hn : (count p v k : ℝ) ≠ 0 := by exact_mod_cast hc
    simp only [mean]
    field_simp

private theorem branch_weight_sum (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) :
    (∑ b ∈ allBranches p v k, (branchCount p v k b : ℝ) * branchMean p v b) =
      total p v k := by
  rw [sum_branches, partition_sum p v k hk]
  simp only [branchCount, branchMean, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro ⟨u, j⟩ _
    rw [← count_mul_mean p u j]
    ring

theorem best_branch_ge_mean (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) (h : 0 < count p v k) :
    (∃ b, BestBranch p v k b) ∧
      ∀ b, BestBranch p v k b → mean p v k ≤ branchMean p v b := by
  classical
  let active := (allBranches p v k).filter (fun b => 0 < branchCount p v k b)
  have hNonempty : active.Nonempty := by
    by_contra he
    have hz := branch_count_sum p v k hk
    have hs : (∑ b ∈ allBranches p v k, branchCount p v k b) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_contra hne
      exact he ⟨b, Finset.mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero hne⟩⟩
    omega
  have hActive (b : Option (State n m)) : b ∈ active ↔ BranchOK p v k b :=
    (Finset.mem_filter.trans (branch_iff p v k b).symm)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image active (branchMean p v) hNonempty
  refine ⟨⟨b, (hActive b).mp hb, fun a ha => hmax a ((hActive a).mpr ha)⟩, ?_⟩
  intro a ha
  have hPos : 0 < (count p v k : ℝ) := by exact_mod_cast h
  rw [mean, div_le_iff₀ hPos, ← branch_weight_sum p v k hk]
  calc
    _ ≤ ∑ z ∈ allBranches p v k, (branchCount p v k z : ℝ) * branchMean p v a := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hp : 0 < branchCount p v k z
      · exact mul_le_mul_of_nonneg_left (ha.2 z ((branch_iff p v k z).mpr ⟨hz, hp⟩))
          (Nat.cast_nonneg _)
      · have he : branchCount p v k z = 0 := Nat.eq_zero_of_not_pos hp
        simp [he]
    _ = _ := by
      rw [← Finset.sum_mul]
      have hc : (∑ z ∈ allBranches p v k, (branchCount p v k z : ℝ)) = (count p v k : ℝ) := by
        exact_mod_cast branch_count_sum p v k hk
      rw [hc]
      ring

private theorem pool_valid_layer (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) {path : List (Point n m)} (hp : path ∈ pool p v k) :
    k ∈ Finset.Icc 1 p.minimum := by
  have hm := (pool_membership _ _ _ _).mp hp
  have hs := List.length_pos_iff.mpr hm.1
  have hMin := p.minimum_positive
  simp only [Finset.mem_Icc]
  omega

private theorem trace_sound (p : LocalProblem n m) {v : Point n m} {k : ℕ}
    {path : List (Point n m)} (ht : Trace p v k path) :
    path ∈ pool p v k ∧ mean p v k ≤ weight p path := by
  induction ht with
  | start hb =>
      have hp := (singleton_pool p _ _).mpr hb.1
      have hC : 0 < count p _ _ := Finset.card_pos.mpr ⟨_, hp⟩
      have hMean := (best_branch_ge_mean p _ _ (pool_valid_layer p _ _ hp) hC).2 _ hb
      exact ⟨hp, by simpa [branchMean, weight] using hMean⟩
  | @extend u v j k path ht hb ih =>
      have hprefix := (pool_membership _ _ _ _).mp ih.1
      have hp := (pool_append p v k path hprefix.1).mpr ⟨u, j, hb.1.1, ih.1⟩
      have hC : 0 < count p v k := Finset.card_pos.mpr ⟨_, hp⟩
      have hMean := (best_branch_ge_mean p _ _ (pool_valid_layer p _ _ hp) hC).2 _ hb
      have hStep := ((predecessor_iff p v k u j).mp hb.1.1).2.1
      refine ⟨hp, hMean.trans ?_⟩
      rw [weight_append p hprefix.2.2.2.1]
      exact mul_le_mul_of_nonneg_left ih.2 (mul_nonneg (p.pair_nonneg v) (p.gap_nonneg u v hStep))

private theorem trace_exists (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) (h : 0 < count p v k) :
    ∃ path, Trace p v k path := by
  generalize vr : v.1.val = r
  induction r using Nat.strong_induction_on generalizing v k with
  | ind r ih =>
      obtain ⟨b, hb⟩ := (best_branch_ge_mean p v k hk h).1
      cases b with
      | none => exact ⟨[v], .start hb⟩
      | some z =>
          obtain ⟨u, j⟩ := z
          obtain ⟨hj, hstep, _⟩ := (predecessor_iff p v k u j).mp hb.1.1
          have hlt : u.1.val < r := vr ▸ hstep.1
          obtain ⟨path, hpath⟩ := ih u.1.val hlt u j (Finset.mem_Icc.mpr hj) hb.1.2 rfl
          exact ⟨path ++ [v], .extend hpath hb⟩

theorem trace_reaches_mean (p : LocalProblem n m) (v : Point n m) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 p.minimum) (h : 0 < count p v k) :
    (∃ path, Trace p v k path) ∧
      ∀ path, Trace p v k path → path ∈ pool p v k ∧ mean p v k ≤ weight p path :=
  ⟨trace_exists p v k hk h, fun _ ht => trace_sound p ht⟩

theorem local_threshold (p : LocalProblem n m) (threshold : Option ℝ) :
    (¬ ∃ v, Accepted p threshold v) ∨
      ∃ v path, Accepted p threshold v ∧ BestEndpoint p v ∧
        Trace p v p.minimum path ∧ path ∈ pool p v p.minimum ∧
        mean p v p.minimum ≤ weight p path := by
  classical
  by_cases hAccepted : ∃ v, Accepted p threshold v
  · obtain ⟨w, hw⟩ := hAccepted
    let candidates := Finset.univ.filter (Eligible p)
    have hNonempty : candidates.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩⟩
    obtain ⟨v, hv, hBest⟩ := Finset.exists_max_image candidates (fun v => mean p v p.minimum) hNonempty
    have hEligibility : Eligible p v := (Finset.mem_filter.mp hv).2
    have hEndpoint : BestEndpoint p v :=
      ⟨hEligibility, fun u he => hBest u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
    have hPass : Accepted p threshold v :=
      ⟨hEligibility, fun r hr => (hw.2 r hr).trans_le (hEndpoint.2 w hw.1)⟩
    have hBounds : p.minimum ∈ Finset.Icc 1 p.minimum :=
      Finset.mem_Icc.mpr ⟨p.minimum_positive, le_rfl⟩
    obtain ⟨⟨path, ht⟩, hCorrect⟩ := trace_reaches_mean p v p.minimum hBounds hEligibility.2
    exact Or.inr ⟨v, path, hPass, hEndpoint, ht, hCorrect path ht⟩
  · exact Or.inl hAccepted

theorem direct_arithmetic_bound (ell : ℕ) (he : 0 < ell)
    (hn : 0 < n) (hm : 0 < m) :
    ell * n * m * (2 * (n + m) + 1) + n * m + 2 * min n m * (n + m)
      ≤ 7 * ell * n * m * (n + m) := by
  let cells := ell * n * m
  let span := n + m
  have hrw : 7 * ell * n * m * (n + m) = 7 * cells * span := by dsimp [cells, span]; ring
  rw [hrw]
  change cells * (2 * span + 1) + n * m + 2 * min n m * span ≤ 7 * cells * span
  have hs : 1 ≤ span := by dsimp [span]; omega
  have hnm : n * m ≤ cells := by
    dsimp [cells]
    exact Nat.mul_le_mul_right m (by simpa using Nat.mul_le_mul_right n he)
  have hmin : min n m ≤ n * m :=
    (min_le_left n m).trans (by simpa using Nat.mul_le_mul_left n hm)
  calc
    _ ≤ cells * (3 * span) + cells * span + 2 * cells * span := by
      apply Nat.add_le_add
      · exact Nat.add_le_add (Nat.mul_le_mul_left cells (by omega))
          (hnm.trans (by simpa using Nat.mul_le_mul_left cells hs))
      · exact Nat.mul_le_mul_right span (Nat.mul_le_mul_left 2 (hmin.trans hnm))
    _ ≤ _ := by
      have h : cells * (3 * span) + cells * span + 2 * cells * span = 6 * cells * span := by ring
      rw [h]
      exact Nat.mul_le_mul_right span (Nat.mul_le_mul_right cells (by decide))

private theorem split_bounds (fuel a c : ℕ) {x y z : ℕ}
    (h : (x, y, z) ∈ splits fuel a c) :
    a ≤ x ∧ x < y ∧ y < z ∧ z ≤ c := by
  induction fuel generalizing a c with
  | zero => simp [splits] at h
  | succ fuel ih =>
      rw [splits] at h
      split at h
      · simp at h
      · rename_i hac
        rcases List.mem_cons.mp h with he | he
        · have hh : x = a ∧ y = (a + c) / 2 ∧ z = c := by simpa using he
          omega
        · rcases List.mem_append.mp he with hleft | hright
          · have ht := ih a ((a + c) / 2) hleft
            omega
          · have ht := ih ((a + c) / 2) c hright
            omega

private theorem splits_outside (kernel input : ℕ → ℝ) (fuel a c row : ℕ)
    (hout : row < a ∨ c ≤ row) :
    ((splits fuel a c).map (blockContribution kernel input row)).sum = 0 := by
  have hz : ∀ block ∈ splits fuel a c, blockContribution kernel input row block = 0 := by
    rintro ⟨x, y, z⟩ hmem
    have hb := split_bounds fuel a c hmem
    have hc : ¬ (y ≤ row ∧ row < z) := by
      intro hr
      rcases hout with ha | hc <;> omega
    simp [blockContribution, hc]
  have he : (splits fuel a c).map (blockContribution kernel input row) =
      (splits fuel a c).map (fun _ => (0 : ℝ)) := List.map_congr_left hz
  rw [he]
  simp

private theorem row_split_range (kernel input : ℕ → ℝ) (fuel a c row : ℕ)
    (ha : a ≤ row) (hc : row < c) (hf : c - a ≤ 2 ^ fuel) :
    ((splits fuel a c).map (blockContribution kernel input row)).sum =
      ∑ r ∈ Finset.Ico a row, kernel (row - r) * input r := by
  induction fuel generalizing a c with
  | zero =>
      have h : row = a := by simp at hf; omega
      simp [splits, h]
  | succ fuel ih =>
      by_cases hshort : c ≤ a + 1
      · have h : row = a := by omega
        simp [splits, hshort, h]
      · let b := (a + c) / 2
        have hab : a < b := by dsimp [b]; omega
        have hbc : b < c := by dsimp [b]; omega
        have hpow : c - a ≤ 2 * (2 ^ fuel) := by simpa [pow_succ'] using hf
        have hleft : b - a ≤ 2 ^ fuel := by dsimp [b]; omega
        have hright : c - b ≤ 2 ^ fuel := by dsimp [b]; omega
        rw [splits, ite_eq_right hshort]
        change (( (a, b, c) :: (splits fuel a b ++ splits fuel b c)).map
          (blockContribution kernel input row)).sum = _
        rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        by_cases hr : row < b
        · rw [splits_outside kernel input fuel b c row (Or.inl hr),
            ih a b ha hr hleft]
          simp [blockContribution, not_le.mpr hr]
        · have hbr : b ≤ row := Nat.le_of_not_gt hr
          rw [splits_outside kernel input fuel a b row (Or.inr hbr),
            ih b c hbr hc hright]
          simp only [blockContribution, hbr, hc, and_self, ite_true, zero_add]
          exact Finset.sum_Ico_consecutive _ hab.le hbr

set_option linter.unusedVariables false in
theorem row_split_convolution (kernel input : ℕ → ℝ) (length fuel row : ℕ)
    (hrow : row < length) (hfuel : length ≤ 2 ^ fuel)
    (h0 : kernel 0 = 0) (h1 : kernel 1 = 0) :
    ((splits fuel 0 length).map (blockContribution kernel input row)).sum =
      shiftedSum kernel input row := by
  classical
  rw [row_split_range kernel input fuel 0 length row (Nat.zero_le _) hrow (by simpa using hfuel)]
  have h : (∑ r ∈ Finset.Ico 0 row, kernel (row - r) * input r) =
      ∑ d ∈ Finset.Icc 1 row, kernel d * input (row - d) := by
    refine Finset.sum_bij' (fun r _ => row - r) (fun d _ => row - d) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢
      omega
    · intro d hd
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      omega
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      have he : row - (row - r) = r := by omega
      rw [he]
  rw [h]
  unfold shiftedSum
  symm
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    omega
  · intro d hd hd'
    simp only [Finset.mem_Icc] at hd hd'
    have he : d = 1 := by omega
    subst d
    simp [h1]

theorem predecessor_convolution (p : LocalProblem n m) (x y : ℕ → ℝ)
    (h : LengthKernels p x y) (v : Point n m) (j : ℕ) :
    (∑ u ∈ (Finset.univ : Finset (Point n m)).filter (fun u =>
        u.1.val < v.1.val ∧ u.2.val < v.2.val ∧
        (v.1.val = u.1.val + 1 ∨ v.2.val = u.2.val + 1)),
        p.gap u v * total p u j) =
      (if v.1.val = 0 ∨ v.2.val = 0 then 0 else
        atCell (total p) (v.1.val - 1) (v.2.val - 1) j +
        shiftedSum x (fun i => atCell (total p) i (v.2.val - 1) j) v.1.val +
        shiftedSum y (fun i => atCell (total p) (v.1.val - 1) i j) v.2.val) := by
  classical
  by_cases hz : v.1.val = 0 ∨ v.2.val = 0
  · rw [ite_eq_left hz]
    apply Finset.sum_eq_zero
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    omega
  rw [ite_eq_right hz]
  let a := v.1.val
  let b := v.2.val
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have han : a < n := v.1.isLt
  have hbm : b < m := v.2.isLt
  let pt (d e : ℕ) : Point n m :=
    (⟨a - d, by omega⟩, ⟨b - e, by omega⟩)
  let dx : Finset ℕ := Finset.Icc 2 a
  let dy : Finset ℕ := Finset.Icc 2 b
  let xs := dx.image (fun d => pt d 1)
  let ys := dy.image (fun e => pt 1 e)
  have hSet :
      (Finset.univ : Finset (Point n m)).filter (fun u =>
        u.1.val < a ∧ u.2.val < b ∧ (a = u.1.val + 1 ∨ b = u.2.val + 1)) =
      ({pt 1 1} : Finset (Point n m)) ∪ xs ∪ ys := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, xs, ys, Finset.mem_image, dx, dy, Finset.mem_Icc]
    constructor
    · rintro ⟨h₁, h₂, hA | hB⟩
      · by_cases he : b = u.2.val + 1
        · left
          left
          apply Prod.ext <;> apply Fin.ext <;> dsimp [pt] <;> omega
        · right
          refine ⟨b - u.2.val, ⟨by omega, by omega⟩, ?_⟩
          apply Prod.ext <;> apply Fin.ext <;> dsimp [pt] <;> omega
      · by_cases he : a = u.1.val + 1
        · left
          left
          apply Prod.ext <;> apply Fin.ext <;> dsimp [pt] <;> omega
        · left
          right
          refine ⟨a - u.1.val, ⟨by omega, by omega⟩, ?_⟩
          apply Prod.ext <;> apply Fin.ext <;> dsimp [pt] <;> omega
    · rintro ((rfl | ⟨d, ⟨hd, hda⟩, rfl⟩) | ⟨e, ⟨he, heb⟩, rfl⟩) <;> dsimp [pt] <;> omega
  have hDis₁ : Disjoint ({pt 1 1} : Finset (Point n m)) xs := by
    apply Finset.disjoint_left.mpr
    intro u hc hx
    have he : u = pt 1 1 := Finset.mem_singleton.mp hc
    obtain ⟨d, hd, he'⟩ := Finset.mem_image.mp hx
    have h1 := congrArg (fun u : Point n m => u.1.val) (he'.trans he)
    simp only [dx, Finset.mem_Icc] at hd
    dsimp [pt] at h1
    omega
  have hDis₂ : Disjoint (({pt 1 1} : Finset (Point n m)) ∪ xs) ys := by
    apply Finset.disjoint_left.mpr
    intro u hx hy
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hy
    have h2 := congrArg (fun u : Point n m => u.2.val) he
    simp only [dy, Finset.mem_Icc] at hd
    rcases Finset.mem_union.mp hx with hc | hx
    · have h1 := congrArg (fun u : Point n m => u.2.val) (Finset.mem_singleton.mp hc)
      dsimp [pt] at h1 h2
      omega
    · obtain ⟨e, _, he'⟩ := Finset.mem_image.mp hx
      have h1 := congrArg (fun u : Point n m => u.2.val) he'
      dsimp [pt] at h1 h2
      omega
  change (∑ u ∈ (Finset.univ : Finset (Point n m)).filter (fun u =>
    u.1.val < a ∧ u.2.val < b ∧ (a = u.1.val + 1 ∨ b = u.2.val + 1)),
    p.gap u v * total p u j) = _
  rw [hSet, Finset.sum_union hDis₂, Finset.sum_union hDis₁, Finset.sum_singleton]
  have hDiag : p.gap (pt 1 1) v = 1 :=
    p.gap_paired _ _ (by change a = a - 1 + 1; omega) (by change b = b - 1 + 1; omega)
  have hAt (d e : ℕ) : atCell (total p) (a - d) (b - e) j = total p (pt d e) j := by
    unfold atCell
    rw [dite_eq_left (show a - d < n ∧ b - e < m by omega)]
  rw [hDiag, one_mul, hAt 1 1]
  have hX : (∑ u ∈ xs, p.gap u v * total p u j) =
      shiftedSum x (fun i => atCell (total p) i (b - 1) j) a := by
    unfold xs shiftedSum
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [dx, Finset.mem_Icc] at hd
      have hstep : Step (pt d 1) v := by
        change a - d < a ∧ b - 1 < b ∧ (a = a - d + 1 ∨ b = b - 1 + 1)
        omega
      have hgap := h.2.2.2.2.1 (pt d 1) v hstep (show a - d + 1 < a by omega)
      change p.gap (pt d 1) v = x (a - (a - d)) at hgap
      rw [hgap, show a - (a - d) = d by omega]
      exact congrArg (fun z => x d * z) (hAt d 1).symm
    · intro i hi k hk he
      have h1 := congrArg (fun u : Point n m => u.1.val) he
      change i ∈ dx at hi
      change k ∈ dx at hk
      simp only [dx, Finset.mem_Icc] at hi hk
      change a - i = a - k at h1
      omega
  have hY : (∑ u ∈ ys, p.gap u v * total p u j) =
      shiftedSum y (fun i => atCell (total p) (a - 1) i j) b := by
    unfold ys shiftedSum
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro e he
      simp only [dy, Finset.mem_Icc] at he
      have hstep : Step (pt 1 e) v := by
        change a - 1 < a ∧ b - e < b ∧ (a = a - 1 + 1 ∨ b = b - e + 1)
        omega
      have hgap := h.2.2.2.2.2 (pt 1 e) v hstep (show b - e + 1 < b by omega)
      change p.gap (pt 1 e) v = y (b - (b - e)) at hgap
      rw [hgap, show b - (b - e) = e by omega]
      exact congrArg (fun z => y e * z) (hAt 1 e).symm
    · intro i hi k hk he
      have h2 := congrArg (fun u : Point n m => u.2.val) he
      change i ∈ dy at hi
      change k ∈ dy at hk
      simp only [dy, Finset.mem_Icc] at hi hk
      change b - i = b - k at h2
      omega
  rw [hX, hY]

private def splitBudget (mulCost : ℕ → ℕ) (fuel width : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (fuel + 1), 2 ^ r * mulCost (width ⌈/⌉ 2 ^ r)

private theorem split_work_interval (mulCost : ℕ → ℕ) (hmono : Monotone mulCost)
    (fuel a c : ℕ) (hac : a ≤ c) :
    ((splits fuel a c).map (fun block : ℕ × ℕ × ℕ => mulCost (block.2.2 - block.1))).sum ≤
      splitBudget mulCost fuel (c - a) := by
  induction fuel generalizing a c with
  | zero => simp [splits]
  | succ fuel ih =>
      by_cases hsmall : c ≤ a + 1
      · simp [splits, hsmall]
      · let b := (a + c) / 2
        have hab : a ≤ b := by dsimp [b]; omega
        have hbc : b ≤ c := by dsimp [b]; omega
        rw [splits, ite_eq_right hsmall]
        change (( (a,b,c) :: (splits fuel a b ++ splits fuel b c)).map
          (fun block : ℕ × ℕ × ℕ => mulCost (block.2.2 - block.1))).sum ≤ _
        rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        let remaining : ℕ := ∑ r ∈ Finset.range (fuel + 1),
          2 ^ r * mulCost ((c - a) ⌈/⌉ 2 ^ (r + 1))
        have hSizes (r : ℕ) :
            (b - a) ⌈/⌉ 2 ^ r ≤ (c - a) ⌈/⌉ 2 ^ (r + 1) ∧
            (c - b) ⌈/⌉ 2 ^ r ≤ (c - a) ⌈/⌉ 2 ^ (r + 1) := by
          have hd : 0 < (2 : ℕ) ^ r := by positivity
          have hD : 0 < (2 : ℕ) ^ (r + 1) := by positivity
          have hh : c - a ≤ 2 ^ (r + 1) * ((c - a) ⌈/⌉ 2 ^ (r + 1)) :=
            (ceilDiv_le_iff_le_mul hD).mp le_rfl
          let z := (c - a) ⌈/⌉ 2 ^ (r + 1)
          change c - a ≤ 2 ^ (r + 1) * z at hh
          rw [show (2 : ℕ) ^ (r + 1) * z = 2 * (2 ^ r * z) by rw [pow_succ', Nat.mul_assoc]] at hh
          change (b - a) ⌈/⌉ 2 ^ r ≤ z ∧ (c - b) ⌈/⌉ 2 ^ r ≤ z
          constructor <;> apply (ceilDiv_le_iff_le_mul hd).mpr <;> dsimp [b] <;> omega
        have hLeft : splitBudget mulCost fuel (b - a) ≤ remaining := by
          apply Finset.sum_le_sum
          intro r _
          exact Nat.mul_le_mul_left _ (hmono (hSizes r).1)
        have hRight : splitBudget mulCost fuel (c - b) ≤ remaining := by
          apply Finset.sum_le_sum
          intro r _
          exact Nat.mul_le_mul_left _ (hmono (hSizes r).2)
        calc
          _ ≤ mulCost (c - a) + (remaining + remaining) := by
            exact Nat.add_le_add_left (Nat.add_le_add ((ih a b hab).trans hLeft)
              ((ih b c hbc).trans hRight)) _
          _ = splitBudget mulCost (fuel + 1) (c - a) := by
            unfold splitBudget
            rw [Finset.sum_range_succ']
            simp only [pow_zero, ceilDiv_one, one_mul, pow_succ' (2 : ℕ), Nat.mul_assoc,
              ← Finset.mul_sum]
            dsimp [remaining]
            simp only [pow_succ' (2 : ℕ)]
            omega

set_option linter.unusedVariables false in
theorem split_work_bound (mulCost : ℕ → ℕ) (hmono : Monotone mulCost)
    (fuel : ℕ) (hn : 0 < n) (hfuel : n ≤ 2 ^ fuel) :
    ((splits fuel 0 n).map (fun (a, _, c) => mulCost (c - a))).sum ≤
      ∑ r ∈ Finset.range (fuel + 1), 2 ^ r * mulCost ((n + 2 ^ r - 1) / 2 ^ r) := by
  have he : ((fun (a, _, c) => mulCost (c - a)) : ℕ × ℕ × ℕ → ℕ) =
      (fun block : ℕ × ℕ × ℕ => mulCost (block.2.2 - block.1)) := by
    funext ⟨a, b, c⟩
    rfl
  rw [he]
  simpa [splitBudget, Nat.ceilDiv_eq_add_pred_div] using
    split_work_interval mulCost hmono fuel 0 n (Nat.zero_le _)

end DeweyLocalSDPChallenge
