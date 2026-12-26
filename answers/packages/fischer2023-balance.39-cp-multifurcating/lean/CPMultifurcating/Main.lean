module
public import CPMultifurcating.Defs
import all CPMultifurcating.Defs
public noncomputable section
namespace CPMultifurcating

open Finset

private theorem allowed_node (k d : ℕ) (f : Fin d → Tree) :
    allowed k (.node d f) ↔ (d = 0 ∨ (2 ≤ d ∧ d ≤ k)) ∧ ∀ i, allowed k (f i) := Iff.rfl

private theorem unaryFree_node (d : ℕ) (f : Fin d → Tree) :
    unaryFree (.node d f) ↔ d ≠ 1 ∧ ∀ i, unaryFree (f i) := Iff.rfl

private theorem leaves_node (d : ℕ) (f : Fin d → Tree) :
    leaves (.node d f) = if d = 0 then 1 else (List.ofFn fun i => leaves (f i)).sum := rfl

private theorem rank_node (s : Scheme) (k d : ℕ) (f : Fin d → Tree) :
    rank s k (.node d f) = combine s k (List.ofFn fun i => rank s k (f i)) := rfl

private theorem steps_node (k d : ℕ) (f : Fin d → Tree) :
    binomialSteps k (.node d f) =
      ((List.range d).map (fun j => k - j)).sum +
      (List.ofFn fun i => binomialSteps k (f i)).sum := rfl

private theorem caterpillar_one : caterpillar 1 = leaf := rfl

private theorem caterpillar_step (n : ℕ) :
    caterpillar (n + 2) = .node 2 (fun i => if i.val = 0 then caterpillar (n + 1) else leaf) := rfl

private theorem balancedFuel_zero (k n : ℕ) : balancedFuel k 0 n = leaf := rfl

private theorem balancedFuel_step (k fuel n : ℕ) :
    balancedFuel k (fuel + 1) n = if n < 2 then leaf else
      let d := min k n
      .node d (fun i => balancedFuel k fuel (n / d + if i.val < n % d then 1 else 0)) := rfl

private theorem splitting_sum (n d : ℕ) (hd : 0 < d) :
    (∑ i : Fin d, (n/d + if i.val < n%d then 1 else 0)) = n := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < n%d then (1 : ℕ) else 0) d]
  have hRange : ((Finset.range d).filter fun i => i < n%d) = Finset.range (n%d) := by
    ext i
    have hMod := Nat.mod_lt n hd
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hRange]
  simpa only [Finset.sum_const, smul_eq_mul, Finset.card_range, mul_one, Nat.mul_comm d]
    using Nat.div_add_mod n d

private theorem balanced_facts (k fuel n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hf : n ≤ fuel) :
    allowed k (balancedFuel k fuel n) ∧ leaves (balancedFuel k fuel n) = n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases hs : n < 2
    · have heq : n = 1 := by omega
      subst n
      simp [balancedFuel_step, leaf, allowed_node, leaves_node]
    simp only [balancedFuel_step, hs, ite_false]
    let d := min k n
    have hd2 : 2 ≤ d := le_min hk (by omega)
    have hdk : d ≤ k := min_le_left _ _
    have hdn : d ≤ n := min_le_right _ _
    have hpos : 0 < d := by omega
    let part (i : Fin d) := n/d + if i.val < n%d then 1 else 0
    have hpartLo (i : Fin d) : 1 ≤ part i :=
      (Nat.succ_le_of_lt (Nat.div_pos hdn hpos)).trans (Nat.le_add_right _ _)
    have hpartHi (i : Fin d) : part i < n := by
      have hdiv : n/d ≤ n/2 := Nat.div_le_div_left hd2 (by decide : 0 < 2)
      by_cases hn2 : n = 2
      · have hd : d = 2 := by omega
        simp [part, hn2, hd]
      · simp only [part]
        split <;> omega
    have hchild (i : Fin d) := ih (part i) (hpartLo i) (by have := hpartHi i; omega)
    refine ⟨⟨Or.inr ⟨hd2,hdk⟩, fun i => (hchild i).1⟩, ?_⟩
    change leaves (Tree.node d (fun i => balancedFuel k fuel (part i))) = n
    rw [leaves_node, ite_eq_right (Nat.ne_of_gt hpos), List.sum_ofFn]
    simp_rw [(hchild _).2]
    exact splitting_sum n d hpos

private theorem caterpillar_facts (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    allowed k (caterpillar n) ∧ leaves (caterpillar n) = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [caterpillar_one, allowed_node, leaves_node, leaf]
    | succ n =>
      have hPrev := ih (by omega)
      simp only [caterpillar_step, allowed_node, leaves_node, Nat.succ_ne_zero, ite_false, List.sum_ofFn,
        Fin.sum_univ_two]
      have hLeaf : allowed k leaf ∧ leaves leaf = 1 := by simp [allowed_node, leaves_node, leaf]
      refine ⟨⟨Or.inr ⟨le_rfl,hk⟩, ?_⟩, ?_⟩
      · intro i
        split <;> first | exact hPrev.1 | exact hLeaf.1
      · simp [hPrev.2,hLeaf.2]

theorem extremizersAdmissible (k n : ℕ) (hk : 2≤k) (hn : 1≤n) : allowed k (balanced k n) ∧ leaves (balanced k n)=n ∧ allowed k (caterpillar n) ∧ leaves (caterpillar n)=n := by
  obtain ⟨hbA,hbL⟩ := balanced_facts k n n hk hn le_rfl
  obtain ⟨hcA,hcL⟩ := caterpillar_facts k n hk hn
  exact ⟨hbA,hbL,hcA,hcL⟩

private theorem balancedFuel_leaf (k fuel : ℕ) : balancedFuel k fuel 1 = leaf := by
  cases fuel <;> simp [balancedFuel_zero, balancedFuel_step]

private theorem balancedFuel_small (k n : ℕ) (hn : 1 ≤ n) (h : n ≤ k) :
    balanced k n = star n := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases hsmall : n+1 < 2
    · have : n = 0 := by omega
      subst n
      simp [balanced, balancedFuel_step, star]
    have hpos : 0 < n+1 := by omega
    simp only [balanced, balancedFuel_step, star, hsmall, ite_false]
    generalize hd : min k (n+1) = d
    have heq : d = n+1 := hd.symm.trans (min_eq_right h)
    clear hd
    subst d
    simp [Nat.div_self hpos, Nat.mod_self, balancedFuel_leaf]

private theorem same_self (t : Tree) : Same t t := by
  induction t with
  | node d f ih => exact .node (Equiv.refl _) ih

private theorem rank_leaf (s : Scheme) (k : ℕ) : rank s k leaf = 1 := by
  simp [rank_node, leaf, combine, sortedRanks]

private theorem rank_star (s : Scheme) (k n : ℕ) (hn : 1 ≤ n) : rank s k (star n) = n := by
  by_cases hsmall : n < 2
  · have : n = 1 := by omega
    subst n
    exact rank_leaf s k
  have sorted : sortedRanks (List.replicate n 1) = List.replicate n 1 := by
    apply List.mergeSort_eq_self
    simp
  have mapped : (List.range n).map (fun j =>
      (((List.replicate n 1)[j]?.getD 0)+k-1-j).choose (k-j)) =
      (List.range n).map (fun _ => 1) := by
    apply List.map_congr_left
    intro j hj
    have hlt := List.mem_range.mp hj
    simp [hlt, Nat.add_comm 1 k]
  simp only [star, hsmall, ite_false, rank_node, rank_leaf, List.ofFn_const,
    combine, sorted, List.isEmpty_replicate, List.length_replicate, mapped]
  cases s <;> cases n <;> simp_all [List.replicate_succ, Nat.add_comm]

theorem unrestrictedStar (s : Scheme) (k n : ℕ) (hn : 1≤n) (h : n≤k) : Same (balanced k n) (star n) ∧ rank s k (star n)=n := by
  rw [balancedFuel_small k n hn h]
  exact ⟨same_self _,rank_star s k n hn⟩

private theorem steps_with_credit (k : ℕ) (t : Tree) (ha : allowed k t) :
    binomialSteps k t + 2*k ≤ (2*leaves t)*k := by
  induction t with
  | node d f ih =>
    by_cases hz : d = 0
    · subst d
      simp [steps_node, leaves_node]
    obtain ⟨hdeg, hallowed⟩ := ha
    have hd : 2 ≤ d := (hdeg.resolve_left hz).1
    have local_bound (indices : List ℕ) : (indices.map (fun j => k-j)).sum ≤ indices.length*k := by
      induction indices with
      | nil => simp
      | cons j rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := Nat.sub_le k j
        omega
    have hlocal : ((List.range d).map (fun j => k-j)).sum ≤ d*k := by
      simpa only [List.length_range] using local_bound (List.range d)
    have hchild := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      ih i (hallowed i))
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin] at hchild
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hchild
    simp only [leaves_node, hz, ite_false, steps_node, List.sum_ofFn]
    have hroom : d*k + 2*k ≤ d*(2*k) := by
      rw [← Nat.add_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem binomialCost (k : ℕ) (t : Tree) (ha : allowed k t) : binomialSteps k t ≤ (2*leaves t-2)*k := by
  rw [Nat.sub_mul]
  have h := steps_with_credit k t ha
  omega

private theorem ordinal_node (d : ℕ) (f : Fin d → Tree) :
    ordinal (.node d f) =
      let a := (List.ofFn fun i => ordinal (f i)).mergeSort (fun i j => decide (j ≤ i))
      (a.map (fun a => Ordinal.omega0 ^ a)).foldl (· + ·) 0 := rfl

private theorem ord_leaf : ordinal leaf = 0 := by simp [ordinal_node, leaf]

private theorem fold_ones (m : ℕ) (a : Ordinal.{0}) :
    (List.replicate m (1 : Ordinal.{0})).foldl (· + ·) a = a + m := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, add_assoc]
    congr 1
    norm_cast
    omega

private theorem ordinal_star (m : ℕ) (hm : 2 ≤ m) : ordinal (star m) = m := by
  have hsort : (List.replicate m (0 : Ordinal.{0})).mergeSort
      (fun i j => decide (j ≤ i)) = List.replicate m 0 := by
    apply List.mergeSort_eq_self
    simp
  simp [star, Nat.not_lt.mpr hm, ordinal_node, ord_leaf, List.ofFn_const,
    hsort, fold_ones]

private theorem star_unaryFree (m : ℕ) (hm : 2 ≤ m) : unaryFree (star m) := by
  simp [star, Nat.not_lt.mpr hm, unaryFree_node, leaf, show m ≠ 1 by omega]

private theorem cherry_eq_star : caterpillar 2 = star 2 := by simp [caterpillar_step, caterpillar_one, star]

private theorem ordinal_caterpillar_three :
    ordinal (caterpillar 3) = Ordinal.omega0 ^ (2 : Ordinal.{0}) + 1 := by
  have hCherry : ordinal (caterpillar 2) = 2 := by
    rw [cherry_eq_star, ordinal_star 2 (by decide)]
    norm_num
  change ordinal (.node 2 (fun i => if i.val = 0 then caterpillar 2 else leaf)) = _
  rw [ordinal_node]
  have hchildren : (List.ofFn fun i : Fin 2 =>
      ordinal (if i.val = 0 then caterpillar 2 else leaf)) = [2,0] := by
    simp [List.ofFn_succ, hCherry, ord_leaf]
  have hsort : ([2,0] : List Ordinal.{0}).mergeSort
      (fun i j => decide (j ≤ i)) = [2,0] := by
    apply List.mergeSort_eq_self
    simp
  rw [hchildren, hsort]
  simp [Ordinal.opow_zero]

private theorem cat_three_unaryFree : unaryFree (caterpillar 3) := by
  change unaryFree (.node 2 (fun i => if i.val = 0 then caterpillar 2 else leaf))
  refine ⟨by decide, ?_⟩
  intro i
  change unaryFree (if i.val = 0 then caterpillar 2 else leaf)
  split
  · rw [cherry_eq_star]
    exact star_unaryFree _ (by decide)
  · simp [leaf, unaryFree_node]

theorem noIntegerOrder : ¬∃ f : Tree → ℤ, ∀ t u, unaryFree t → unaryFree u → (ordinal t<ordinal u ↔ f t<f u) := by
  rintro ⟨f, hf⟩
  have hinc (n : ℕ) : f (star (n+2)) < f (star (n+1+2)) := by
    apply (hf _ _ (star_unaryFree _ (by omega)) (star_unaryFree _ (by omega))).mp
    rw [ordinal_star _ (by omega), ordinal_star _ (by omega)]
    exact_mod_cast (show n+2 < n+1+2 by omega)
  have hbound (n : ℕ) : f (star (n+2)) < f (caterpillar 3) := by
    apply (hf _ _ (star_unaryFree _ (by omega)) cat_three_unaryFree).mp
    rw [ordinal_star _ (by omega), ordinal_caterpillar_three]
    apply (Ordinal.natCast_lt_omega0 _).trans_le
    apply (Ordinal.left_le_opow _ (by simp : 0 < (2 : Ordinal))).trans
    simp
  have hstep (n : ℕ) : f (star 2) + (n : ℤ) ≤ f (star (n+2)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hinc n
      omega
  let n := (f (caterpillar 3) - f (star 2)).toNat
  have hstart : f (star 2) < f (caterpillar 3) := hbound 0
  have hn : (n : ℤ) = f (caterpillar 3) - f (star 2) := Int.toNat_of_nonneg (by omega)
  have := hstep n
  have := hbound n
  omega


open scoped Ordinal

theorem ordinal_below_epsilon_zero (t : Tree) : ordinal t < epsilonZero := by
  have hEq : epsilonZero = Ordinal.epsilon 0 := by
    rw [epsilonZero, Ordinal.epsilon_zero_eq_nfp, Ordinal.iSup_iterate_eq_nfp]
  rw [hEq]
  have hpos : 0 < Ordinal.epsilon 0 :=
    Ordinal.omega0_pos.trans (Ordinal.omega0_lt_and_isPrincipal_opow_iff.mpr
      (Ordinal.omega0_opow_epsilon 0)).1
  have hadd : Ordinal.IsPrincipal (· + ·) (Ordinal.epsilon 0) := by
    rw [← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.isPrincipal_add_omega0_opow _
  have fold_lt (xs : List Ordinal.{0}) (a : Ordinal.{0}) (ha : a < Ordinal.epsilon 0)
      (hx : ∀ x ∈ xs, x < Ordinal.epsilon 0) :
      (xs.map (fun x => Ordinal.omega0 ^ x)).foldl (· + ·) a < Ordinal.epsilon 0 := by
    induction xs generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      have hp : Ordinal.omega0 ^ x < Ordinal.epsilon 0 := calc
        Ordinal.omega0 ^ x < Ordinal.omega0 ^ Ordinal.epsilon 0 :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (hx x List.mem_cons_self)
        _ = _ := Ordinal.omega0_opow_epsilon _
      exact ih _ (hadd ha hp)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  induction t with
  | node d f ih =>
    rw [ordinal_node]
    refine fold_lt _ 0 hpos ?_
    intro x hx
    change x ∈ (List.ofFn fun i => ordinal (f i)).mergeSort _ at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((List.mem_mergeSort).mp hx)
    exact ih i

theorem example_ranks_differ :
    rank .original 3 (caterpillar 3) = 5 ∧ rank .compressed 3 (caterpillar 3) = 4 := by
  simp [caterpillar_step, caterpillar_one, rank_node, List.ofFn_succ, rank_leaf, combine, sortedRanks]
  decide +kernel

end CPMultifurcating
