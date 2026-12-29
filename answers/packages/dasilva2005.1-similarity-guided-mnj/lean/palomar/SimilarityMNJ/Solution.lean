module

public import SimilarityMNJ.Defs

public section

open scoped BigOperators

namespace SimilarityMNJ

private def DisjointRoots {n : ℕ} (roots : Forest n) : Prop :=
  ∀ a ∈ roots, ∀ b ∈ roots, a ≠ b → Disjoint a.leaves b.leaves

private theorem leaves_nonempty {n : ℕ} (a : Node n) : a.leaves.Nonempty := by
  induction a with
  | tip x => exact ⟨x, by simp [Node.leaves]⟩
  | join a b ha _ =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, Finset.mem_union_left _ hx⟩

private theorem join_fresh {n : ℕ} {roots : Forest n} {a b : Node n}
    (hd : DisjointRoots roots) (ha : a ∈ roots) (hb : b ∈ roots) (hab : a ≠ b) :
    Node.join a b ∉ roots := by
  obtain ⟨x, hx⟩ := leaves_nonempty a
  obtain ⟨y, hy⟩ := leaves_nonempty b
  have dec : Node.join a b ≠ a := by
    intro e
    have yes : y ∈ (Node.join a b).leaves := Finset.mem_union_right _ hy
    exact Finset.disjoint_left.mp (hd a ha b hb hab) (e ▸ yes) hy
  intro h
  exact Finset.disjoint_left.mp (hd (Node.join a b) h a ha dec)
    (Finset.mem_union_left _ hx) hx

private theorem disjoint_reduced {n : ℕ} {s : State n} {a b : Node n}
    (h : DisjointRoots s.roots) (ha : a ∈ s.roots) (hb : b ∈ s.roots) :
    DisjointRoots (reduced s a b).roots := by
  have against (x : Node n) (hx : x ∈ (s.roots.erase a).erase b) :
      Disjoint (Node.join a b).leaves x.leaves := by
    obtain ⟨xb, xa, xin⟩ := by simpa only [Finset.mem_erase] using hx
    exact Finset.disjoint_union_left.mpr
      ⟨h a ha x xin (Ne.symm xa), h b hb x xin (Ne.symm xb)⟩
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rcases Finset.mem_insert.mp hy with he | hy
    · exact False.elim (ne he.symm)
    · exact against y hy
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (against x hx).symm
    · exact h x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) ne

private theorem cross_join {n : ℕ} (d : Matrix n) (a b c : Node n) :
    cross d (.join a b) c = (cross d a c + cross d b c) / 2 := by
  unfold cross
  simp only [Node.weight, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem cross_symm {n : ℕ} {d : Matrix n} (hd : Coherent d) (a b : Node n) :
    cross d a b = cross d b a := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [hd.2 y x]
  ring

private theorem sum_reduced_roots {n : ℕ} {s : State n} {a b : Node n}
    (ha : a ∈ s.roots) (hb : b ∈ s.roots) (hab : a ≠ b) (fresh : Node.join a b ∉ s.roots)
    (f : Node n → ℚ) :
    (∑ x ∈ (reduced s a b).roots, f x) =
      (∑ x ∈ s.roots, f x) - f a - f b + f (Node.join a b) := by
  have hb' : b ∈ s.roots.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h₁ := Finset.sum_erase_add _ f ha
  have h₂ := Finset.sum_erase_add _ f hb'
  have absent : Node.join a b ∉ (s.roots.erase a).erase b :=
    fun hm => fresh (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  simp only [reduced, Finset.sum_insert absent]
  linarith

private theorem reachable_invariants {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) :
    DisjointRoots s.roots ∧
      (∀ a ∈ s.roots, ∀ b ∈ s.roots, a ≠ b →
        s.dist a b = cross d a b - offset d a - offset d b) ∧
      s.settled = ∑ a ∈ s.roots, settledNode d a := by
  induction h with
  | refl =>
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb ne
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      simpa [Node.leaves] using fun e : x = y => ne (congrArg Node.tip e)
    · intro a ha b hb _
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      unfold cross
      simp [Node.weight, initial, offset]
    · symm
      refine Finset.sum_eq_zero ?_
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      rfl
  | @next u a b _ available ih =>
    obtain ⟨_, ha, hb, ne⟩ := available
    obtain ⟨disjoint, distances, settled⟩ := ih
    have fresh := join_fresh disjoint ha hb ne
    have child_eq (c : Node n) (hc : c ∈ (u.roots.erase a).erase b) :
        (u.dist a c + u.dist b c - u.dist a b) / 2 =
          cross d (Node.join a b) c - offset d (Node.join a b) - offset d c := by
      obtain ⟨cb, ca, hin⟩ := by simpa only [Finset.mem_erase] using hc
      rw [distances a ha c hin ca.symm, distances b hb c hin cb.symm, distances a ha b hb ne]
      rw [cross_join]
      simp [offset]
      ring
    refine ⟨disjoint_reduced disjoint ha hb, ?_, ?_⟩
    · intro x hx y hy xy
      by_cases hxa : x = Node.join a b
      · subst x
        have hy' : y ∈ (u.roots.erase a).erase b :=
          (Finset.mem_insert.mp hy).resolve_left xy.symm
        simpa [reduced, xy] using child_eq y hy'
      · have hx' : x ∈ (u.roots.erase a).erase b :=
          (Finset.mem_insert.mp hx).resolve_left hxa
        by_cases hya : y = Node.join a b
        · subst y
          rw [cross_symm hd x (Node.join a b)]
          have h := child_eq x hx'
          simp [reduced, xy]
          linarith
        · have hy' : y ∈ (u.roots.erase a).erase b :=
            (Finset.mem_insert.mp hy).resolve_left hya
          simpa [reduced, xy, hxa, hya] using
            distances x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx'))
              y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy')) xy
    · rw [sum_reduced_roots ha hb ne fresh]
      simp only [reduced]
      rw [settled, distances a ha b hb ne]
      simp only [settledNode]
      ring

theorem history_invariants {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) :
    (∀ a ∈ s.roots, ∀ b ∈ s.roots, a ≠ b →
        s.dist a b = cross d a b - offset d a - offset d b) ∧
      s.settled = ∑ a ∈ s.roots, settledNode d a := by
  exact (reachable_invariants d s hd h).2

private theorem reduced_symm {n : ℕ} {s : State n} (sym : ∀ x y, s.dist x y = s.dist y x)
    (a b x y : Node n) : (reduced s a b).dist x y = (reduced s a b).dist y x := by
  by_cases xy : x = y
  · subst y
    rfl
  · by_cases hx : x = Node.join a b <;> by_cases hy : y = Node.join a b
    · exact False.elim (xy (hx.trans hy.symm))
    · simp only [reduced, ite_eq_right xy, ite_eq_right (Ne.symm xy), ite_eq_left hx, ite_eq_right hy]
    · simp only [reduced, ite_eq_right xy, ite_eq_right (Ne.symm xy), ite_eq_left hy, ite_eq_right hx]
    · simpa [reduced, xy, Ne.symm xy, hx, hy] using sym x y

private theorem reachable_symm {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) : ∀ x y, s.dist x y = s.dist y x := by
  induction h with
  | refl =>
    intro x y
    cases x <;> cases y <;> simp [initial, hd.2]
  | next _ _ ih => exact reduced_symm ih _ _

private theorem reachable_diagonal {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) : ∀ x, s.dist x x = 0 := by
  cases h with
  | refl =>
    intro x
    cases x <;> simp [initial, hd.1]
  | next => simp [reduced]

private theorem total_all {n : ℕ} (s : State n) (zero : ∀ x, s.dist x x = 0) :
    total s = (∑ x ∈ s.roots, ∑ y ∈ s.roots, s.dist x y) / 2 := by
  unfold total
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simpa [zero] using Finset.sum_erase_add s.roots (s.dist x) hx

private theorem block_insert {α : Type*} [DecidableEq α] (d : α → α → ℚ)
    (zero : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x) (r : Finset α)
    (x : α) (fresh : x ∉ r) :
    (∑ a ∈ insert x r, ∑ b ∈ insert x r, d a b) =
      (∑ a ∈ r, ∑ b ∈ r, d a b) + 2 * (∑ a ∈ r, d x a) := by
  simp only [Finset.sum_insert fresh, zero, zero_add, Finset.sum_add_distrib]
  have hs : (∑ a ∈ r, d a x) = ∑ a ∈ r, d x a :=
    Finset.sum_congr rfl fun a _ => sym a x
  rw [hs]
  ring

/-- All next-join costs are expressed in the current total and the NJ row sums. -/
theorem joined_score {n : ℕ} (d : Matrix n) (s : State n) (a b : Node n)
    (hd : Coherent d) (h : Refines (initial d) s) (hp : pairAvailable s a b) :
    score (reduced s a b) =
      s.settled + (total s + qScore s a b / 2) / (s.roots.card - 2 : ℚ) := by
  obtain ⟨size, ha, hb, ne⟩ := hp
  let keep := (s.roots.erase a).erase b
  let merged := Node.join a b
  let next := reduced s a b
  have bAbsent : b ∉ keep := Finset.notMem_erase _ _
  have aAbsent : a ∉ keep := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  have bmem : b ∈ s.roots.erase a := Finset.mem_erase.mpr ⟨ne.symm, hb⟩
  have eraseA : insert b keep = s.roots.erase a := Finset.insert_erase bmem
  have eraseB : insert a keep = s.roots.erase b := by
    dsimp [keep]
    rw [Finset.erase_right_comm]
    exact Finset.insert_erase (Finset.mem_erase.mpr ⟨ne, ha⟩)
  have oldroots : insert a (insert b keep) = s.roots := by rw [eraseA, Finset.insert_erase ha]
  have newroots : next.roots = insert merged keep := rfl
  have oldSym := reachable_symm d s hd h
  have zero := reachable_diagonal d s hd h
  have newSym := reduced_symm oldSym a b
  have newZero : ∀ x, next.dist x x = 0 := by intro x; simp [next, reduced]
  have fresh : merged ∉ s.roots := join_fresh (reachable_invariants d s hd h).1 ha hb ne
  have mergedAbsent : merged ∉ keep :=
    fun he => fresh (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
  have aAbsent' : a ∉ insert b keep := by simp [ne, aAbsent]
  have rowA : (∑ x ∈ s.roots.erase a, s.dist a x) = s.dist a b + ∑ x ∈ keep, s.dist a x := by
    rw [← eraseA, Finset.sum_insert bAbsent]
  have rowB : (∑ x ∈ s.roots.erase b, s.dist b x) = s.dist a b + ∑ x ∈ keep, s.dist b x := by
    rw [← eraseB, Finset.sum_insert aAbsent, oldSym b a]
  have keepCard : keep.card + 2 = s.roots.card := by
    dsimp [keep]
    rw [Finset.card_erase_of_mem bmem, Finset.card_erase_of_mem ha]
    omega
  have keepCardQ : (keep.card : ℚ) = (s.roots.card : ℚ) - 2 := by
    have he : (keep.card : ℚ) + 2 = s.roots.card := by exact_mod_cast keepCard
    linarith
  have starDenom : (next.roots.card : ℚ) - 1 = (s.roots.card : ℚ) - 2 := by
    rw [newroots, Finset.card_insert_of_notMem mergedAbsent]
    push_cast
    linarith
  have sameBlock : (∑ x ∈ keep, ∑ y ∈ keep, next.dist x y) =
      ∑ x ∈ keep, ∑ y ∈ keep, s.dist x y := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    have dx : x ≠ merged := fun e => mergedAbsent (e ▸ hx)
    have dy : y ≠ merged := fun e => mergedAbsent (e ▸ hy)
    by_cases eq : x = y
    · subst y
      rw [newZero, zero]
    · simp [next, reduced, eq, dx, dy, merged]
  have newRow : (∑ x ∈ keep, next.dist merged x) =
      ((∑ x ∈ keep, s.dist a x) + (∑ x ∈ keep, s.dist b x) -
        (keep.card : ℚ) * s.dist a b) / 2 := by
    calc
      _ = ∑ x ∈ keep, (s.dist a x + s.dist b x - s.dist a b) / 2 := by
        apply Finset.sum_congr rfl
        intro x hx
        have different : Node.join a b ≠ x := fun e => mergedAbsent ((show merged = x from e).symm ▸ hx)
        simp [next, reduced, different, merged]
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
  have oldTotal : total s =
      ((∑ x ∈ keep, ∑ y ∈ keep, s.dist x y) +
        2 * (∑ x ∈ keep, s.dist b x) +
        2 * (s.dist a b + ∑ x ∈ keep, s.dist a x)) / 2 := by
    rw [total_all s zero, ← oldroots, block_insert s.dist zero oldSym _ a aAbsent',
      block_insert s.dist zero oldSym _ b bAbsent, Finset.sum_insert bAbsent]
  have newTotal : total next =
      ((∑ x ∈ keep, ∑ y ∈ keep, s.dist x y) +
        2 * (((∑ x ∈ keep, s.dist a x) + (∑ x ∈ keep, s.dist b x) -
          (keep.card : ℚ) * s.dist a b) / 2)) / 2 := by
    rw [total_all next newZero, newroots, block_insert next.dist newZero newSym _ _ mergedAbsent,
      sameBlock, newRow]
  change score next = _
  unfold score qScore
  rw [starDenom, newTotal, oldTotal, rowA, rowB, keepCardQ]
  have sizeQ : (4 : ℚ) ≤ s.roots.card := by exact_mod_cast size
  have den : (s.roots.card : ℚ) - 2 ≠ 0 := by linarith
  change s.settled + s.dist a b + _ = _
  field_simp
  ring

private theorem bad_subset_omitted {n : ℕ} {anchor : Taxon n} {p r t : Family n}
    (valid : validSplitSet anchor t) (subset : p ⊆ t) :
    badSplits p r ⊆ r \ t := by
  classical
  intro b hb
  unfold badSplits at hb
  obtain ⟨br, a, ap, incompat⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_sdiff.mpr ⟨br, fun bt => incompat (valid.2 a (subset ap) b bt)⟩

/-- Every incompatible reference split is absent from a compatible completion. -/
theorem reference_lower {n : ℕ} (anchor : Taxon n) (p r t : Family n)
    (valid : validSplitSet anchor t) (subset : p ⊆ t) (equalSize : r.card = t.card) :
    2 * bad p r ≤ rf t r := by
  classical
  have hb : bad p r ≤ (r \ t).card := Finset.card_le_card (bad_subset_omitted valid subset)
  have equalDiff : (r \ t).card = (t \ r).card := Finset.card_sdiff_comm equalSize
  unfold rf
  omega

/-- The lower bound is attained by any equal-sized compatible extension retaining every compatible reference split. -/
theorem reference_eq_of_retained {n : ℕ} (anchor : Taxon n) (p r t : Family n)
    (valid : validSplitSet anchor t) (subset : p ⊆ t) (equalSize : r.card = t.card)
    (retained : ∀ b ∈ r, (∀ a ∈ p, compatible a b) → b ∈ t) :
    rf t r = 2 * bad p r := by
  classical
  have h : r \ t = badSplits p r := by
    apply Finset.Subset.antisymm _ (bad_subset_omitted valid subset)
    intro b hb
    obtain ⟨br, bt⟩ := Finset.mem_sdiff.mp hb
    unfold badSplits
    refine Finset.mem_filter.mpr ⟨br, ?_⟩
    by_contra! no
    exact bt (retained b br no)
  have equalDiff : (r \ t).card = (t \ r).card := Finset.card_sdiff_comm equalSize
  have hb : (r \ t).card = bad p r := congrArg Finset.card h
  unfold rf
  omega

/-- Row-normalized nonnegative coefficients give the BME row-minimum lower bound. -/
theorem completion_score_lower {n : ℕ} (s : State n) (minimum : Node n → ℚ)
    (coeff : Node n → Node n → ℚ)
    (hm : completionLower s minimum)
    (positive : ∀ a ∈ s.roots, ∀ b ∈ s.roots.erase a, 0 ≤ coeff a b)
    (normalized : ∀ a ∈ s.roots, (∑ b ∈ s.roots.erase a, coeff a b) = 1) :
    s.settled + (∑ a ∈ s.roots, minimum a) / 2 ≤
      s.settled + (∑ a ∈ s.roots, ∑ b ∈ s.roots.erase a, coeff a b * s.dist a b) / 2 := by
  gcongr with a ha
  calc
    minimum a = (∑ b ∈ s.roots.erase a, coeff a b) * minimum a := by simp [normalized a ha]
    _ = ∑ b ∈ s.roots.erase a, coeff a b * minimum a := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left ((hm a ha).1 b hb) (positive a ha b hb)

/-- Farthest-first selection attains half the separation of any comparator of the same size. -/
theorem farthest_first_half {n : ℕ} (d : Family n → Family n → ℚ)
    (pool option : Finset (Family n)) (k : ℕ) (selected : ℕ → Finset (Family n))
    (r : ℚ) (_hk : 2 ≤ k) (hsub : option ⊆ pool) (hsize : option.card = k)
    (hsym : ∀ a b, d a b = d b a) (hzero : ∀ a, d a a = 0)
    (hnonneg : ∀ a b, 0 ≤ d a b)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hff : farthestFirst d pool k selected) (hsep : separation d option r) :
    separation d (selected k) (r / 2) := by
  classical
  have each : ∀ i ≤ k, (selected i).card = i ∧ separation d (selected i) (r / 2) := by
    intro i
    induction i with
    | zero => simp [hff.1, separation]
    | succ i ih =>
      intro hi
      obtain ⟨size, previous⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨p, pin, next, largest⟩ := hff.2 i (by omega)
      have pnew := (Finset.mem_sdiff.mp pin).2
      have newsize : (selected (i + 1)).card = i + 1 := by simp [next, pnew, size]
      refine ⟨newsize, ?_⟩
      rcases eq_or_ne i 0 with rfl | i0
      · simp [next, hff.1, separation]
      obtain ⟨radius, lower, maximal⟩ := largest i0
      have nonempty : (selected i).Nonempty := by
        obtain ⟨point, mem, _⟩ := lower.2
        exact ⟨point, mem⟩
      have radius_nonneg : 0 ≤ radius := by
        obtain ⟨point, _, eq⟩ := lower.2
        rw [eq]
        exact hnonneg _ _
      have adequate : r / 2 ≤ radius := by
        by_contra! small
        have cover : ∀ x ∈ option, ∃ c ∈ selected i, d x c ≤ radius := by
          intro x hx
          by_cases inside : x ∈ selected i
          · exact ⟨x, inside, by simpa [hzero] using radius_nonneg⟩
          · obtain ⟨point, mem, minimum⟩ := Finset.exists_min_image (selected i) (d x) nonempty
            have opt : minDistance d (selected i) x (d x point) := ⟨minimum, ⟨point, mem, rfl⟩⟩
            exact ⟨point, mem, maximal x (Finset.mem_sdiff.mpr ⟨hsub hx, inside⟩) _ opt⟩
        let center (x : Family n) :=
          if hx : x ∈ option then (cover x hx).choose else x
        have assigned (x : Family n) (hx : x ∈ option) :
            center x ∈ selected i ∧ d x (center x) ≤ radius := by
          simpa only [center, dite_eq_left hx] using (cover x hx).choose_spec
        have mapsTo : Set.MapsTo center (↑option : Set (Family n)) ↑(selected i) :=
          fun x hx => (assigned x hx).1
        have inj : Set.InjOn center (↑option : Set (Family n)) := by
          intro x hx y hy eq
          by_contra ne
          have apart := hsep x hx y hy ne
          have close₁ := (assigned x hx).2
          have close₂ := (assigned y hy).2
          have triangle := htri x (center x) y
          rw [eq, hsym (center y) y] at triangle
          rw [eq] at close₁
          linarith only [triangle, close₁, close₂, apart, small]
        have impossible := Finset.card_le_card_of_injOn center mapsTo inj
        omega
      intro x hx y hy neq
      rw [next] at hx hy
      rcases Finset.mem_insert.mp hx with sameX | prevX
      · rcases Finset.mem_insert.mp hy with sameY | prevY
        · exact False.elim (neq (sameX.trans sameY.symm))
        · rw [sameX]
          exact adequate.trans (lower.1 y prevY)
      · rcases Finset.mem_insert.mp hy with sameY | prevY
        · rw [sameY, hsym]
          exact adequate.trans (lower.1 x prevX)
        · exact previous x prevX y prevY neq
  exact (each k le_rfl).2

end SimilarityMNJ
