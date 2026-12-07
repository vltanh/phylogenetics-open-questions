import LocalPairMatrices.Defs

open scoped BigOperators

namespace LocalPairMatrices

theorem equal_input_identity {α : Type} [Fintype α] [DecidableEq α]
    (p : α → ℚ) (η : ℚ) (hp : (∑ a, p a) = 1) :
    ∑ a, equalInput p η a a = η + (1 - η) * ∑ a, (p a)^2 := by
  have he (a : α) : equalInput p η a a = (1 - η) * (p a)^2 + η * p a := by
    simp only [equalInput, ite_true, mul_one]
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one, add_comm]

private theorem terminalForward_eq_sum_counts {R : ℕ} (s : Shape)
    (p : Parameters R) (β : ℕ → ℚ) :
    terminalForward s p β =
      ∑ k : Fin (s.cap + 1), β k.val * terminalForward s p (fun j => if j = k.val then 1 else 0) := by
  unfold terminalForward
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  let term (l : Fin (s.cap + 1)) :=
    (([Move.C, .D, .R].map (fun op =>
      ((labels R).map (forward p ⟨s.n, s.m, l.val, op⟩)).sum)).sum)
  change term k = ∑ l : Fin (s.cap + 1), (if l.val = k.val then 1 else 0) * term l
  have same (l : Fin (s.cap + 1)) : l.val = k.val ↔ l = k := Fin.ext_iff.symm
  simp only [same, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem block_prior_is_normalized (s : Shape) (prior : ℕ → ℚ)
    (hSupport : ∀ k : Fin (s.cap + 1), blockCount s k.val = 0 → prior k.val = 0)
    (hTotal : (∑ k : Fin (s.cap + 1), prior k.val) = 1) :
    terminalForward s countParameters (terminalPrior s prior) = 1 := by
  calc
    _ = ∑ k : Fin (s.cap + 1), prior k.val := by
      rw [terminalForward_eq_sum_counts]
      apply Finset.sum_congr rfl
      intro k _
      change prior k.val / blockCount s k.val * blockCount s k.val = prior k.val
      by_cases h : blockCount s k.val = 0
      · simp [hSupport k h]
      · field_simp
    _ = 1 := hTotal

private theorem background_split {α : Type} {n : ℕ} {l : List (Fin n)}
    (hn : l.Nodup) (p : α → ℚ) (x : Fin n → α) :
    (∏ i : Fin n, p (x i)) =
      (∏ i : Fin n, if i ∈ l then 1 else p (x i)) * (l.map fun i => p (x i)).prod := by
  classical
  have hp := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := (· ∈ l)) (f := fun i => p (x i))
  rw [← hp, mul_comm]
  congr 1
  · rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ l <;> simp [h]
  · have hfin : Finset.univ.filter (· ∈ l) = l.toFinset := by
      ext i
      simp
    rw [hfin, List.prod_toFinset (fun i => p (x i)) hn]

theorem likelihood_eq_background_mul_odds {α : Type} {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m)) (x : Fin n → α) (y : Fin m → α)
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b) :
    likelihood p q emission matching x y =
      background p q x y *
        (matching.map (fun (i,j) => emission i j (x i) (y j) / (p (x i) * q (y j)))).prod := by
  unfold likelihood background
  rw [background_split hLeft p x, background_split hRight q y]
  have h_prod :
      (matching.map (fun ij => p (x ij.1))).prod *
        (matching.map (fun ij => q (y ij.2))).prod *
        (matching.map (fun ij => emission ij.1 ij.2 (x ij.1) (y ij.2) /
          (p (x ij.1) * q (y ij.2)))).prod =
      (matching.map (fun ij => emission ij.1 ij.2 (x ij.1) (y ij.2))).prod := by
    rw [← List.prod_map_mul, ← List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_inj_left.mpr
    rintro ⟨i,j⟩ _
    field_simp [ne_of_gt (hp _), ne_of_gt (hq _)]
  simp only [List.map_map, Function.comp_def]
  change _ * (matching.map (fun ij => emission ij.1 ij.2 (x ij.1) (y ij.2))).prod =
    _ * (matching.map (fun ij => emission ij.1 ij.2 (x ij.1) (y ij.2) /
      (p (x ij.1) * q (y ij.2)))).prod
  rw [← h_prod]
  ring

private theorem labels_sum {R : ℕ} (f : Label R → ℚ) :
    ((labels R).map f).sum = ∑ r : Label R, f r := by
  unfold labels
  rw [List.map_cons, List.sum_cons, List.map_map, Fintype.sum_option]
  change f none + ((List.finRange R).map fun r => f (some r)).sum = _
  rw [← List.sum_toFinset (fun r => f (some r)) (List.nodup_finRange R), List.toFinset_finRange]

private def matchWeight {R : ℕ} (odds labelPrior : ℕ → ℕ → Fin R → ℚ) (v : Node) : ℚ :=
  if v.last = .C then mixtureOdds odds labelPrior v.i v.j else 1

private theorem independent_edge_row {R : ℕ} (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (v : Node) (old : Label R) :
    (∑ r : Label R, edgeValue (independent odds labelPrior) v old r) =
      matchWeight odds labelPrior v := by
  by_cases h : v.last = .C
  · simp [edgeValue, h, matchWeight, Fintype.sum_option, independent, mixtureOdds]
  · simp [edgeValue, h, matchWeight, Finset.sum_ite_eq]

private theorem collapsed_edge_row {R : ℕ} (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (v : Node) (old : Label 1) :
    (∑ r : Label 1, edgeValue (collapsed odds labelPrior) v old r) =
      matchWeight odds labelPrior v := by
  by_cases h : v.last = .C
  · simp [edgeValue, h, matchWeight, Fintype.sum_option, collapsed]
  · simp [edgeValue, h, matchWeight, Finset.sum_ite_eq]

private theorem forward_sum_step {R : ℕ} (p : Parameters R) (W : Node → ℚ)
    (hrow : ∀ v old, (∑ r : Label R, edgeValue p v old r) = W v)
    (fuel : ℕ) (v : Node) (h : v ≠ start) :
    (∑ r : Label R, forwardRaw p (fuel+1) v r) =
      W v * ((predecessors v).map (fun u => ∑ old : Label R, forwardRaw p fuel u old)).sum := by
  simp only [forwardRaw, ite_eq_right h, labels_sum]
  have hswap {X : Type} (nodes : List X) (f : Label R → X → ℚ) :
      (∑ r : Label R, (nodes.map (f r)).sum) =
        (nodes.map (fun u => ∑ r : Label R, f r u)).sum := by
    induction nodes with
    | nil => simp
    | cons a tail ih => simp [Finset.sum_add_distrib, ih]
  rw [hswap, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hrow]
  rw [← Finset.sum_mul, mul_comm]

private theorem forward_collapse_raw {R : ℕ} (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (fuel : ℕ) (v : Node) :
    (∑ r : Label R, forwardRaw (independent odds labelPrior) fuel v r) =
      ∑ r : Label 1, forwardRaw (collapsed odds labelPrior) fuel v r := by
  induction fuel generalizing v with
  | zero => simp [forwardRaw]
  | succ fuel ih =>
    by_cases h : v = start
    · subst v
      simp [forwardRaw]
    · rw [forward_sum_step _ _ (independent_edge_row odds labelPrior) fuel v h,
        forward_sum_step _ _ (collapsed_edge_row odds labelPrior) fuel v h]
      simp only [ih]

theorem independent_total_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds labelPrior : ℕ → ℕ → Fin R → ℚ) :
    terminalForward s (independent odds labelPrior) β =
      terminalForward s (collapsed odds labelPrior) β := by
  simp only [terminalForward, labels_sum, forward, forward_collapse_raw]

private theorem backward_collapse_raw {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (fuel : ℕ) (v : Node) (old : Label R) (old' : Label 1) :
    backwardRaw s (independent odds labelPrior) β fuel v old =
      backwardRaw s (collapsed odds labelPrior) β fuel v old' := by
  induction fuel generalizing v old old' with
  | zero => rfl
  | succ fuel ih =>
    simp only [backwardRaw]
    by_cases h : v.i = s.n ∧ v.j = s.m
    · simp [h]
    · simp only [ite_eq_right h]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro u _
      simp only [labels_sum]
      have hab (new : Label R) := ih u new none
      have hbc (new : Label 1) :
          backwardRaw s (collapsed odds labelPrior) β fuel u new =
            backwardRaw s (collapsed odds labelPrior) β fuel u none :=
        (ih u none new).symm.trans (ih u none none)
      simp only [hab, hbc, ← Finset.sum_mul, independent_edge_row, collapsed_edge_row]

private theorem forward_match_factor {R : ℕ} (p : Parameters R) (fuel : ℕ) (v : Node)
    (oldIndependent : ∀ old, p.transition v.i v.j old = p.transition v.i v.j none)
    (r : Fin R) (h : v.last = .C) :
    forwardRaw p (fuel+1) v (some r) =
      ((predecessors v).map (fun u => ∑ old : Label R, forwardRaw p fuel u old)).sum *
        (p.transition v.i v.j none r * p.odds v.i v.j r) := by
  have hv : v ≠ start := by
    intro he
    subst v
    cases h
  simp only [forwardRaw, ite_eq_right hv, labels_sum, edgeValue, h, ite_true, Option.elim_some,
    oldIndependent, List.sum_map_mul_right]

theorem local_label_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (i j : ℕ) (_hi : 0 < i ∧ i ≤ s.n) (_hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    mixtureOdds odds labelPrior i j * matchMass s (independent odds labelPrior) β i j r =
      labelPrior i j r * odds i j r * matchMass s (collapsed odds labelPrior) β i j 0 := by
  unfold matchMass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let v : Node := ⟨i, j, k.val, .C⟩
  have hB : backward s (independent odds labelPrior) β v (some r) =
      backward s (collapsed odds labelPrior) β v (some 0) :=
    backward_collapse_raw s β odds labelPrior _ v _ _
  change mixtureOdds odds labelPrior i j *
      (forward (independent odds labelPrior) v (some r) *
        backward s (independent odds labelPrior) β v (some r)) =
    labelPrior i j r * odds i j r *
      (forward (collapsed odds labelPrior) v (some 0) *
        backward s (collapsed odds labelPrior) β v (some 0))
  rw [hB]
  unfold forward
  rw [forward_match_factor _ _ _ (fun _ => rfl) r rfl,
    forward_match_factor _ _ _ (fun _ => rfl) 0 rfl]
  simp only [forward_collapse_raw]
  simp only [independent, collapsed, one_mul]
  change _ * (_ * (labelPrior i j r * odds i j r) * _) =
    _ * _ * (_ * mixtureOdds odds labelPrior i j * _)
  ring

private theorem sum_map_flatMap {A B : Type} (xs : List A) (f : A → List B)
    (g : B → ℚ) : ((xs.flatMap f).map g).sum =
      (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem enumerate_nonempty {R : ℕ} (s : Shape) (p : Parameters R)
    (fuel : ℕ) (v : Node) (r : Label R) (entry : Path R × ℚ)
    (he : entry ∈ enumerate s p fuel v r) : entry.1 ≠ [] := by
  cases fuel with
  | zero => simp [enumerate] at he
  | succ k =>
    simp only [enumerate] at he
    split at he
    · simp only [List.mem_singleton] at he
      subst entry
      simp
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp he
      obtain ⟨new, _, hn⟩ := List.mem_flatMap.mp hu
      obtain ⟨tail, _, rfl⟩ := List.mem_map.mp hn
      simp

private theorem backward_enumerates {R : ℕ} (s : Shape) (p : Parameters R)
    (β : ℕ → ℚ) (fuel : ℕ) (v : Node) (r : Label R) :
    backwardRaw s p β fuel v r =
      ((enumerate s p fuel v r).map
        (fun (path, mass) => mass * terminalFactor β path)).sum := by
  induction fuel generalizing v r with
  | zero => rfl
  | succ fuel ih =>
    simp only [backwardRaw, enumerate]
    by_cases h : v.i = s.n ∧ v.j = s.m
    · simp [h, terminalFactor]
    · simp only [ite_eq_right h, sum_map_flatMap, List.map_map]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro u _
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro new _
      rw [ih u new, ← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      rintro ⟨path, mass⟩ hentry
      have hn : path ≠ [] := enumerate_nonempty s p fuel u new _ hentry
      cases path with
      | nil => exact (hn rfl).elim
      | cons head tail =>
        simp [terminalFactor, mul_assoc]

theorem backward_total {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) :
    backward s p β start none = enumeratedTotal s p β := by
  simpa [start, backward, enumeratedTotal, fullPaths] using
    backward_enumerates s p β (s.n + s.m + 1) start none

private noncomputable def splitAssignments {J I A : Type} (f : J → I)
    (hf : Function.Injective f) :
    (I → A) ≃ (J → A) × ({i : I // i ∉ Set.range f} → A) := by
  classical
  refine Equiv.ofBijective (fun x => (x ∘ f, fun i => x i.val)) ⟨?_, ?_⟩
  · intro x y h
    funext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun (congrArg Prod.fst h) j
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
  · rintro ⟨x,y⟩
    let w (i : I) : A := if hi : i ∈ Set.range f then x (Classical.choose hi) else y ⟨i,hi⟩
    refine ⟨w, Prod.ext ?_ ?_⟩
    · funext j
      have hj : f j ∈ Set.range f := ⟨j,rfl⟩
      have he : Classical.choose hj = j := hf (Classical.choose_spec hj)
      exact (dite_eq_left hj).trans (congrArg x he)
    · funext i
      exact dite_eq_right i.property

private theorem list_product_by_index {I : Type} (xs : List I) (f : I → ℚ) :
    (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
  have he : List.ofFn (fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
    change List.ofFn (f ∘ xs.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← he, List.prod_ofFn]

private theorem one_side_normalized {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p : A → ℚ) (hp : ∑ a, p a = 1) :
    (∑ x : I → A, ∏ i, p (x i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hp]

theorem likelihood_normalized {α : Type} [Fintype α] {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m))
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : (∑ a, p a) = 1) (hq : (∑ b, q b) = 1)
    (hPair : ∀ i j, (∑ a, ∑ b, emission i j a b) = 1) :
    ∑ x : Fin n → α, ∑ y : Fin m → α, likelihood p q emission matching x y = 1 := by
  classical
  let Pair := Fin matching.length
  let left (i : Pair) := (matching.get i).1
  let right (i : Pair) := (matching.get i).2
  have hiL : Function.Injective left := by
    intro a b h
    let a' : Fin (matching.map Prod.fst).length := ⟨a.val, by simp [Pair]⟩
    let b' : Fin (matching.map Prod.fst).length := ⟨b.val, by simp [Pair]⟩
    have hh : (matching.map Prod.fst).get a' = (matching.map Prod.fst).get b' := by
      simpa [a', b', List.get_eq_getElem, left] using h
    have hab := (List.nodup_iff_injective_get.mp hLeft) hh
    exact Fin.ext (congrArg (fun i => i.val) hab)
  have hiR : Function.Injective right := by
    intro a b h
    let a' : Fin (matching.map Prod.snd).length := ⟨a.val, by simp [Pair]⟩
    let b' : Fin (matching.map Prod.snd).length := ⟨b.val, by simp [Pair]⟩
    have hh : (matching.map Prod.snd).get a' = (matching.map Prod.snd).get b' := by
      simpa [a', b', List.get_eq_getElem, right] using h
    have hab := (List.nodup_iff_injective_get.mp hRight) hh
    exact Fin.ext (congrArg (fun i => i.val) hab)
  let L := {i : Fin n // i ∉ Set.range left}
  let R := {i : Fin m // i ∉ Set.range right}
  let : Fintype L := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let split : ((Fin n → α) × (Fin m → α)) ≃
      (((Pair → α) × (L → α)) × ((Pair → α) × (R → α))) :=
    (splitAssignments (A := α) left hiL).prodCongr (splitAssignments (A := α) right hiR)
  let LWeight (x : L → α) := ∏ i, p (x i)
  let RWeight (y : R → α) := ∏ j, q (y j)
  let Matches (x y : Pair → α) := ∏ k, emission (left k) (right k) (x k) (y k)
  have hmL (i : Fin n) : i ∈ matching.map Prod.fst ↔ i ∈ Set.range left := by
    simp only [List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨matching.get k, matching.get_mem k, rfl⟩
  have hmR (i : Fin m) : i ∈ matching.map Prod.snd ↔ i ∈ Set.range right := by
    simp only [List.mem_map, Set.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨matching.get k, matching.get_mem k, rfl⟩
  let partitioned (z : (((Pair → α) × (L → α)) × ((Pair → α) × (R → α)))) :=
    LWeight z.1.2 * (RWeight z.2.2 * Matches z.1.1 z.2.1)
  have hw (z : (Fin n → α) × (Fin m → α)) :
      likelihood p q emission matching z.1 z.2 = partitioned (split z) := by
    show _ = (∏ i : L, p (z.1 i.val)) *
      ((∏ j : R, q (z.2 j.val)) *
        ∏ k : Pair, emission (left k) (right k) (z.1 (left k)) (z.2 (right k)))
    have hL : (∏ i : Fin n, if i ∈ matching.map Prod.fst then 1 else p (z.1 i)) =
        ∏ i : L, p (z.1 i.val) := by
      simp_rw [hmL]
      rw [← Finset.prod_subtype (Finset.univ.filter (fun i => i ∉ Set.range left))
        (fun i => by simp) (fun i => p (z.1 i)), Finset.prod_filter]
      exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ Set.range left <;> simp [h]
    have hR : (∏ j : Fin m, if j ∈ matching.map Prod.snd then 1 else q (z.2 j)) =
        ∏ j : R, q (z.2 j.val) := by
      simp_rw [hmR]
      rw [← Finset.prod_subtype (Finset.univ.filter (fun j => j ∉ Set.range right))
        (fun j => by simp) (fun j => q (z.2 j)), Finset.prod_filter]
      exact Finset.prod_congr rfl fun j _ => by by_cases h : j ∈ Set.range right <;> simp [h]
    rw [likelihood, hL, hR, list_product_by_index]
    exact mul_assoc _ _ _
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv split _ partitioned hw]
  have hr (x y : Pair → α) (u : L → α) :
      (∑ v : R → α, LWeight u * (RWeight v * Matches x y)) =
        LWeight u * Matches x y := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, one_side_normalized q hq, one_mul]
  have hl (x y : Pair → α) :
      (∑ u : L → α, LWeight u * Matches x y) = Matches x y := by
    rw [← Finset.sum_mul, one_side_normalized p hp, one_mul]
  have hswap (x : Pair → α) :
      (∑ u : L → α, ∑ y : Pair → α, LWeight u * Matches x y) =
        ∑ y : Pair → α, ∑ u : L → α, LWeight u * Matches x y := Finset.sum_comm
  simp only [Fintype.sum_prod_type, partitioned]
  change (∑ x : Pair → α, ∑ u : L → α, ∑ y : Pair → α, ∑ v : R → α,
    LWeight u * (RWeight v * Matches x y)) = 1
  simp_rw [hr, hswap, hl]
  simp_rw [Matches, ← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun (i : Pair) a => ∑ b, emission (left i) (right i) a b)]
  simp only [hPair, Finset.prod_const_one]

end LocalPairMatrices
