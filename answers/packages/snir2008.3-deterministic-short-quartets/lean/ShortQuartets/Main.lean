module

public import ShortQuartets.Defs

@[expose] public section

open scoped BigOperators NNReal

namespace ShortQuartets

/-- Gate decomposition for Lemma 1. -/
theorem midpoint_max {n : ℕ} (T : Guide n) (p : LeafPair n) (x : T.Point) :
    max (T.dist x (T.leaf p.1)) (T.dist x (T.leaf p.2)) =
      pairRadius T p + T.dist x (guideMidpoint T p) := by
  have ⟨hpath, hu, hv, hm⟩ := T.gate_equations (T.leaf p.1) (T.leaf p.2) x
  change T.dist (T.leaf p.1) (T.leaf p.2) =
    T.dist (T.leaf p.1) (T.gate (T.leaf p.1) (T.leaf p.2) x) +
      T.dist (T.gate (T.leaf p.1) (T.leaf p.2) x) (T.leaf p.2) at hpath
  unfold pairRadius guideMidpoint leafDist
  apply NNReal.coe_injective
  push_cast
  rw [hm]
  rw [T.dist_comm (T.gate (T.leaf p.1) (T.leaf p.2) x) (T.leaf p.1)] at hu
  have hpathR := congrArg (fun q : ℝ≥0 => (q : ℝ)) hpath
  have huR := congrArg (fun q : ℝ≥0 => (q : ℝ)) hu
  have hvR := congrArg (fun q : ℝ≥0 => (q : ℝ)) hv
  push_cast at hpathR huR hvR
  rcases le_total (T.dist x (T.leaf p.1) : ℝ) (T.dist x (T.leaf p.2) : ℝ) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    linarith

/-- Lemma 1, the candidate test for a specified pair. -/
theorem midpoint_ball {n : ℕ} (T : Guide n) (Q : Finset (Fin n)) (p : LeafPair n)
    (ha : p.1 ∈ Q) (hb : p.2 ∈ Q) :
    diameter T Q = leafDist T p.1 p.2 ↔ inBall T (guideMidpoint T p) (pairRadius T p) Q := by
  have pair_le {u v : Fin n} (hu : u ∈ Q) (hv : v ∈ Q) :
      leafDist T u v ≤ diameter T Q :=
    Finset.le_sup (f := fun q : LeafPair n => leafDist T q.1 q.2)
      (b := (u,v)) (Finset.mem_product.mpr ⟨hu, hv⟩)
  constructor
  · intro hd x hx
    have hmax : max (T.dist (T.leaf x) (T.leaf p.1))
        (T.dist (T.leaf x) (T.leaf p.2)) ≤ leafDist T p.1 p.2 :=
      max_le (hd ▸ pair_le hx ha) (hd ▸ pair_le hx hb)
    rw [midpoint_max, T.dist_comm (T.leaf x)] at hmax
    unfold pairRadius at hmax ⊢
    exact_mod_cast (show (T.dist (guideMidpoint T p) (T.leaf x) : ℝ) ≤
      (leafDist T p.1 p.2 : ℝ) / 2 by
      have h : (↑(leafDist T p.1 p.2 / 2 + T.dist (guideMidpoint T p) (T.leaf x)) : ℝ) ≤
          ↑(leafDist T p.1 p.2) := NNReal.coe_le_coe.mpr hmax
      push_cast at h
      linarith)
  · intro h
    apply le_antisymm _ (pair_le ha hb)
    apply Finset.sup_le
    intro q hq
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hq
    calc
      leafDist T q.1 q.2 ≤ T.dist (T.leaf q.1) (guideMidpoint T p) +
          T.dist (guideMidpoint T p) (T.leaf q.2) := T.dist_triangle _ _ _
      _ ≤ pairRadius T p + pairRadius T p := by
        rw [T.dist_comm (T.leaf q.1)]
        exact add_le_add (h _ hu) (h _ hv)
      _ = leafDist T p.1 p.2 := by unfold pairRadius; ring

/-- Section 2, every quartet emits at exactly one pair. -/
theorem unique_emission {n : ℕ} (T : Guide n) (Q : Finset (Fin n))
    (hQ : Q ∈ quartets n) :
    ∃! p : LeafPair n, emits T p Q := by
  classical
  have hcard : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  have hpos : 0 < diameter T Q := by
    have hsub : ¬ Q ⊆ {u} := by
      intro h
      have h' := Finset.card_le_card h
      simp [hcard] at h'
    have hother : ∃ v ∈ Q, v ∉ ({u} : Finset (Fin n)) := by
      by_contra hn
      apply hsub
      intro v hv
      by_contra h
      exact hn ⟨v,hv,h⟩
    obtain ⟨v, hv, hvu⟩ := hother
    have hn : T.leaf u ≠ T.leaf v := by
      intro h
      exact hvu (by simpa using (T.leaf_injective h).symm)
    have hdist : 0 < leafDist T u v :=
      pos_of_ne_zero fun hz => hn (T.dist_separates _ _ hz)
    exact hdist.trans_le (Finset.le_sup
      (f := fun q : LeafPair n => leafDist T q.1 q.2) (b := (u,v))
      (Finset.mem_product.mpr ⟨hu,hv⟩))
  obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup (Q.product Q) (⟨(u,u), Finset.mem_product.mpr ⟨hu,hu⟩⟩)
    (fun q : LeafPair n => leafDist T q.1 q.2)
  obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq
  change diameter T Q = leafDist T q.1 q.2 at hmax
  have hqne : q.1 ≠ q.2 := by
    intro h
    rw [hmax, h, leafDist, T.dist_self] at hpos
    exact (lt_irrefl _ hpos)
  let pairs := (Q.product Q).filter (isDiameterPair T Q)
  have mem_pairs (p : LeafPair n) : p ∈ pairs ↔ isDiameterPair T Q p := by
    simp only [pairs, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_product.mpr ⟨h.2.1,h.2.2.1⟩,h⟩⟩
  have hpair : pairs.Nonempty := by
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · exact ⟨q, (mem_pairs q).mpr ⟨hlt,hqa,hqb,hmax.symm⟩⟩
    · exact ⟨(q.2,q.1), (mem_pairs _).mpr
        ⟨hgt,hqb,hqa,by simpa [leafDist, T.dist_comm (T.leaf q.2)] using hmax.symm⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image pairs toLex hpair
  obtain ⟨hpord,hpa,hpb,hpd⟩ := (mem_pairs p).mp hp
  refine ⟨p, ⟨hQ,hpord,hpa,hpb,(midpoint_ball T Q p hpa hpb).mp hpd.symm,?_⟩, ?_⟩
  · intro r hr hlt
    exact (not_lt_of_ge (hmin r ((mem_pairs r).mpr hr))) (Prod.Lex.toLex_lt_toLex.mpr hlt)
  · intro r hr
    obtain ⟨_,hord,ha,hb,hball,hfirst⟩ := hr
    have hrd := ((midpoint_ball T Q r ha hb).mpr hball).symm
    apply toLex.injective
    apply le_antisymm _ (hmin r ((mem_pairs r).mpr ⟨hord,ha,hb,hrd⟩))
    exact le_of_not_gt fun hlt =>
      hfirst p ⟨hpord,hpa,hpb,hpd⟩ (Prod.Lex.toLex_lt_toLex.mp hlt)

/-- Theorem 1, the threshold operation retains exactly the requested diameters. -/
theorem threshold_exact {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n)))
    (hs : diameterOrdered T stream) (h : ℝ≥0) (Q : Finset (Fin n)) :
    Q ∈ atMost T stream h ↔ Q ∈ quartets n ∧ diameter T Q ≤ h := by
  classical
  constructor
  · intro hmem
    have htake : Q ∈ stream.takeWhile (fun R => decide (diameter T R ≤ h)) := hmem
    exact ⟨(hs.2.1 Q).mp ((List.takeWhile_sublist _).subset htake),
      of_decide_eq_true (List.mem_takeWhile_imp (p := fun R => decide (diameter T R ≤ h)) htake)⟩
  · intro ⟨hQ,hsmall⟩
    have hmem := (hs.2.1 Q).mpr hQ
    have hsort := hs.2.2
    change Q ∈ stream.takeWhile (fun R => decide (diameter T R ≤ h))
    clear hs hQ
    induction stream with
    | nil => simp at hmem
    | cons head tail ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
      have hhead_le : diameter T head ≤ h := by
        rcases List.mem_cons.mp hmem with heq | htailmem
        · exact heq ▸ hsmall
        · exact (hhead _ htailmem).trans hsmall
      rw [List.takeWhile_cons, ite_eq_left (decide_eq_true hhead_le)]
      rcases List.mem_cons.mp hmem with heq | htailmem
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr (ih htailmem htail))

/-- Theorem 1, the size-constrained objective with a mandatory set. -/
theorem budget_optimum {n : ℕ} (T : Guide n) (stream : List (Finset (Fin n)))
    (hs : diameterOrdered T stream) (F : Finset (Finset (Fin n))) (B : ℕ)
    (hF : F ⊆ quartets n) (hlo : F.card ≤ B) (hhi : B ≤ (quartets n).card)
    (f : ℝ≥0 → ℝ) (hm : Monotone f) :
    let S := withBudget stream F B
    F ⊆ S ∧ S ⊆ quartets n ∧ S.card = B ∧
      ∀ U : Finset (Finset (Fin n)), F ⊆ U → U ⊆ quartets n → U.card = B →
        (∑ Q ∈ S, f (diameter T Q)) ≤ ∑ Q ∈ U, f (diameter T Q) := by
  classical
  let rest := stream.filter (fun Q => decide (Q ∉ F))
  let chosen := (rest.take (B - F.card)).toFinset
  let selected := F ∪ chosen
  change F ⊆ selected ∧ selected ⊆ quartets n ∧ selected.card = B ∧ _
  have mem_rest (Q : Finset (Fin n)) : Q ∈ rest ↔ Q ∈ quartets n ∧ Q ∉ F := by
    simp [rest, hs.2.1 Q]
  have rest_set : rest.toFinset = quartets n \ F := by
    ext Q
    rw [List.mem_toFinset, mem_rest, Finset.mem_sdiff]
  have hrest := hs.1.filter (fun Q => decide (Q ∉ F))
  have rest_size : rest.length = (quartets n).card - F.card := by
    rw [← List.toFinset_card_of_nodup hrest, rest_set, Finset.card_sdiff_of_subset hF]
  have chosen_rest {Q : Finset (Fin n)} (hQ : Q ∈ chosen) : Q ∈ rest :=
    (List.take_sublist _ _).subset (List.mem_toFinset.mp hQ)
  have hdisj : Disjoint F chosen := by
    rw [Finset.disjoint_left]
    exact fun Q hq hchosen => ((mem_rest Q).mp (chosen_rest hchosen)).2 hq
  have hFselected : F ⊆ selected := Finset.subset_union_left
  have hselected : selected ⊆ quartets n := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with h | h
    · exact hF h
    · exact ((mem_rest Q).mp (chosen_rest h)).1
  have hsize : selected.card = B := by
    change (F ∪ chosen).card = B
    rw [Finset.card_union_of_disjoint hdisj]
    change F.card + (rest.take (B - F.card)).toFinset.card = B
    rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hrest),
      List.length_take, rest_size, min_eq_left (by omega)]
    omega
  refine ⟨hFselected,hselected,hsize,?_⟩
  intro U hFU hU hUsize
  let common := selected ∩ U
  let left := selected \ common
  let right := U \ common
  have hcommon_left : common ⊆ selected := Finset.inter_subset_left
  have hcommon_right : common ⊆ U := Finset.inter_subset_right
  have same_size : left.card = right.card := by
    dsimp [left,right]
    rw [Finset.card_sdiff_of_subset hcommon_left, Finset.card_sdiff_of_subset hcommon_right,
      hsize, hUsize]
  let cost := fun Q => f (diameter T Q)
  have cost_order {x y : Finset (Fin n)} (hx : x ∈ left) (hy : y ∈ right) : cost x ≤ cost y := by
    obtain ⟨hxs,hxc⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyu,hyc⟩ := Finset.mem_sdiff.mp hy
    have hxnot : x ∉ U := fun h => hxc (Finset.mem_inter.mpr ⟨hxs,h⟩)
    have hynot : y ∉ selected := fun h => hyc (Finset.mem_inter.mpr ⟨h,hyu⟩)
    have hxtake : x ∈ rest.take (B - F.card) := by
      rcases Finset.mem_union.mp hxs with hxF | hxchosen
      · exact (hxnot (hFU hxF)).elim
      · exact List.mem_toFinset.mp hxchosen
    have hyrest := (mem_rest y).mpr ⟨hU hyu, fun h => hynot (hFselected h)⟩
    have hydrop : y ∈ rest.drop (B - F.card) := by
      have h := hyrest
      rw [← List.take_append_drop (B - F.card) rest, List.mem_append] at h
      exact h.resolve_left fun htake => hynot (Finset.mem_union_right _ (List.mem_toFinset.mpr htake))
    have hrsort := hs.2.2.filter (fun Q => decide (Q ∉ F))
    exact hm (hrsort.rel_of_mem_take_of_mem_drop hxtake hydrop)
  have hsum : ∑ x ∈ left, cost x ≤ ∑ y ∈ right, cost y := by
    by_cases hright : right.Nonempty
    · obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image right cost hright
      calc
        ∑ x ∈ left, cost x ≤ ∑ _x ∈ left, cost y :=
          Finset.sum_le_sum fun _ hx => cost_order hx hy
        _ = ∑ _x ∈ right, cost y := by simp only [Finset.sum_const, same_size]
        _ ≤ ∑ x ∈ right, cost x := Finset.sum_le_sum hmin
    · have hr : right = ∅ := Finset.not_nonempty_iff_eq_empty.mp hright
      have hl : left = ∅ := Finset.card_eq_zero.mp (by simp [same_size,hr])
      simp [hl,hr]
  have hsleft := Finset.sum_sdiff (f := cost) hcommon_left
  have hsright := Finset.sum_sdiff (f := cost) hcommon_right
  change (∑ Q ∈ selected, cost Q) ≤ ∑ Q ∈ U, cost Q
  rw [← hsleft, ← hsright]
  exact add_le_add_left hsum _

/-- Theorem 2, all diameter pairs of a quartet share a midpoint. -/
theorem center_unique {n : ℕ} (T : Guide n) (Q : Finset (Fin n))
    (p q : LeafPair n) (hp : isDiameterPair T Q p) (hq : isDiameterPair T Q q) :
    guideMidpoint T p = guideMidpoint T q := by
  have hball := (midpoint_ball T Q p hp.2.1 hp.2.2.1).mp hp.2.2.2.symm
  have ha := hball q.1 hq.2.1
  have hb := hball q.2 hq.2.2.1
  have heq : leafDist T q.1 q.2 = leafDist T p.1 p.2 :=
    hq.2.2.2.trans hp.2.2.2.symm
  have htri := T.dist_triangle (T.leaf q.1) (guideMidpoint T p) (T.leaf q.2)
  rw [T.dist_comm (T.leaf q.1) (guideMidpoint T p)] at htri
  change leafDist T q.1 q.2 ≤
    T.dist (guideMidpoint T p) (T.leaf q.1) + T.dist (guideMidpoint T p) (T.leaf q.2)
    at htri
  unfold pairRadius at ha hb
  apply T.midpoint_unique
  · rw [T.dist_comm (T.leaf q.1)]
    apply NNReal.coe_injective
    have haR := NNReal.coe_le_coe.mpr ha
    have hbR := NNReal.coe_le_coe.mpr hb
    have htR := NNReal.coe_le_coe.mpr htri
    change (leafDist T q.1 q.2 : ℝ≥0) = _ at heq
    have heR := congrArg (fun z : ℝ≥0 => (z : ℝ)) heq
    push_cast at haR hbR htR ⊢
    change _ = (leafDist T q.1 q.2 : ℝ) / 2
    linarith
  · rw [T.dist_comm (T.leaf q.2)]
    apply NNReal.coe_injective
    have haR := NNReal.coe_le_coe.mpr ha
    have hbR := NNReal.coe_le_coe.mpr hb
    have htR := NNReal.coe_le_coe.mpr htri
    have heR := congrArg (fun z : ℝ≥0 => (z : ℝ)) heq
    push_cast at haR hbR htR ⊢
    change _ = (leafDist T q.1 q.2 : ℝ) / 2
    linarith

private theorem center_iff {n : ℕ} (T : Guide n) (Q : Finset (Fin n))
    (m : T.Point) (r : ℝ≥0) (hr : 0 < r) :
    hasCenter T Q m r ↔ inBall T m r Q ∧
      ∃ a ∈ Q, ∃ b ∈ Q, T.dist m (T.leaf a) = r ∧ T.dist m (T.leaf b) = r ∧
        T.branch m (T.leaf a) ≠ T.branch m (T.leaf b) := by
  have away_from_center {a : Fin n} (h : T.dist m (T.leaf a) = r) : T.leaf a ≠ m := by
    intro he
    rw [he, T.dist_self] at h
    exact (ne_of_gt hr) h.symm
  constructor
  · rintro ⟨p,hp,hmid,hrad⟩
    have ha : T.dist m (T.leaf p.1) = r := by
      rw [← hmid, T.dist_comm, guideMidpoint, T.midpoint_left, ← hrad]
      rfl
    have hb : T.dist m (T.leaf p.2) = r := by
      rw [← hmid, T.dist_comm, guideMidpoint, T.midpoint_right, ← hrad]
      rfl
    have hsum : leafDist T p.1 p.2 = r + r := by
      rw [← hrad]
      unfold pairRadius
      ring
    have hbranch := (T.different_branches m _ _ (away_from_center ha)
      (away_from_center hb)).mp (by rw [ha,hb]; exact hsum)
    exact ⟨by simpa only [hmid, hrad] using
      (midpoint_ball T Q p hp.2.1 hp.2.2.1).mp hp.2.2.2.symm,
      p.1,hp.2.1,p.2,hp.2.2.1,ha,hb,hbranch⟩
  · rintro ⟨hball,a,ha,b,hb,har,hbr,hbranches⟩
    have of_order {u v : Fin n} (hu : u ∈ Q) (hv : v ∈ Q) (huv : u < v)
        (hur : T.dist m (T.leaf u) = r) (hvr : T.dist m (T.leaf v) = r)
        (hbranches : T.branch m (T.leaf u) ≠ T.branch m (T.leaf v)) :
        hasCenter T Q m r := by
      let p : LeafPair n := (u,v)
      have hsum : leafDist T u v = r + r := by
        change T.dist (T.leaf u) (T.leaf v) = r + r
        rw [(T.different_branches m _ _ (away_from_center hur)
          (away_from_center hvr)).mpr hbranches, hur, hvr]
      have hrad : pairRadius T p = r := by
        change leafDist T u v / 2 = r
        rw [hsum]
        ring
      have hmid : guideMidpoint T p = m := by
        symm
        apply T.midpoint_unique
        · rw [T.dist_comm,hur]
          exact hrad.symm
        · rw [T.dist_comm,hvr]
          exact hrad.symm
      have hball' : inBall T (guideMidpoint T p) (pairRadius T p) Q := by
        simpa only [hmid, hrad] using hball
      have hdiam := (midpoint_ball T Q p hu hv).mpr hball'
      exact ⟨p,⟨huv,hu,hv,hdiam.symm⟩,hmid,hrad⟩
    have hab : a ≠ b := by
      intro he
      exact hbranches (by rw [he])
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact of_order ha hb hab har hbr hbranches
    · exact of_order hb ha hba hbr har hbranches.symm

/-- Theorem 2, finite counting with empty directional slots. -/
theorem count_at_center {n : ℕ} (T : Guide n) (m : T.Point) (r : ℝ≥0) (hr : 0 < r) :
    ((quartetsAtCenter T m r).card : ℤ) =
      spanningCount (insideCount T m r) (boundaryCount T m r) := by
  classical
  let distance := fun x : Fin n => T.dist m (T.leaf x)
  let branch := fun x : Fin n => T.branch m (T.leaf x)
  let inside := (Finset.univ.filter fun x => distance x < r)
  let boundary := (Finset.univ.filter fun x => distance x = r)
  let ball := (Finset.univ.filter fun x => distance x ≤ r)
  let side := fun j : Fin 3 => (Finset.univ.filter fun x => distance x < r ∨
    (distance x = r ∧ branch x = j))
  let boundaryAt := fun j : Fin 3 => boundary.filter fun x => branch x = j
  have ball_eq : ball = inside ∪ boundary := by
    ext x
    simp [ball, inside, boundary, le_iff_lt_or_eq]
  have disjoint_boundary : Disjoint inside boundary := by
    rw [Finset.disjoint_left]
    intro x hx hb
    exact (ne_of_lt (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hb).2
  have side_eq (j : Fin 3) : side j = inside ∪ boundaryAt j := by
    ext x
    simp [side,inside,boundaryAt,boundary]
  have boundary_card : boundary.card = ∑ j : Fin 3, (boundaryAt j).card := by
    symm
    simpa only [boundaryAt, Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter boundary Finset.univ branch
  have ball_card : ball.card = inside.card + ∑ j : Fin 3, (boundaryAt j).card := by
    rw [ball_eq, Finset.card_union_of_disjoint disjoint_boundary, boundary_card]
  have side_card (j : Fin 3) : (side j).card = inside.card + (boundaryAt j).card := by
    rw [side_eq,Finset.card_union_of_disjoint]
    exact disjoint_boundary.mono_right (Finset.filter_subset _ _)
  let inner := inside.powersetCard 4
  let single := fun j => (side j).powersetCard 4
  let singleOnly := fun j => single j \ inner
  let centered := quartetsAtCenter T m r
  have inner_single (j : Fin 3) : inner ⊆ single j := by
    apply Finset.powersetCard_mono
    rw [side_eq]
    exact Finset.subset_union_left
  have ball_sub (j : Fin 3) : side j ⊆ ball := by
    intro x hx
    simp only [side,ball,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact hx.elim le_of_lt (fun h => le_of_eq h.1)
  have side_boundary {Q : Finset (Fin n)} {j : Fin 3} (hQ : Q ∈ singleOnly j) :
      ∃ x ∈ Q, distance x = r ∧ branch x = j := by
    obtain ⟨hside,hinner⟩ := Finset.mem_sdiff.mp hQ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hside
    have hni : ¬ Q ⊆ inside := fun h => hinner (Finset.mem_powersetCard.mpr ⟨h,hc⟩)
    by_contra hn
    apply hni
    intro x hx
    have h := hs hx
    simp only [side,Finset.mem_filter,Finset.mem_univ,true_and] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.resolve_right fun hrx => hn ⟨x,hx,hrx⟩⟩
  have pairwise : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint singleOnly := by
    intro j _ k _ hjk
    change Disjoint (singleOnly j) (singleOnly k)
    rw [Finset.disjoint_left]
    intro Q hj hk
    obtain ⟨x,hx,hrx,hjx⟩ := side_boundary hj
    have h := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hk).1).1 hx
    simp only [side,Finset.mem_filter,Finset.mem_univ,true_and] at h
    have hkx := (h.resolve_left (fun hlt => (ne_of_lt hlt) hrx)).2
    exact hjk (hjx.symm.trans hkx)
  let bad := Finset.univ.biUnion singleOnly
  have inner_bad : Disjoint inner bad := by
    rw [Finset.disjoint_left]
    intro Q hi hbad
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hbad
    exact (Finset.mem_sdiff.mp hj).2 hi
  have center_mem {Q : Finset (Fin n)} (hQ : Q ∈ centered) :
      Q ∈ quartets n ∧ Q ⊆ ball ∧
        ∃ a ∈ Q, ∃ b ∈ Q, distance a = r ∧ distance b = r ∧ branch a ≠ branch b := by
    have ⟨hq,hc⟩ := Finset.mem_filter.mp hQ
    have h := (center_iff T Q m r hr).mp hc
    exact ⟨hq, fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 x hx⟩, h.2⟩
  have center_inner_bad : Disjoint centered (inner ∪ bad) := by
    rw [Finset.disjoint_left]
    intro Q hQ hin
    obtain ⟨_,_,a,ha,b,hb,har,hbr,hne⟩ := center_mem hQ
    rcases Finset.mem_union.mp hin with hi | hbad
    · have ha' := (Finset.mem_powersetCard.mp hi).1 ha
      exact (ne_of_lt (Finset.mem_filter.mp ha').2) har
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hbad
      have hs := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hj).1).1
      have ha' := (Finset.mem_filter.mp (hs ha)).2
      have hb' := (Finset.mem_filter.mp (hs hb)).2
      exact hne ((ha'.resolve_left (fun h => (ne_of_lt h) har)).2.trans
        (hb'.resolve_left (fun h => (ne_of_lt h) hbr)).2.symm)
  have partition : ball.powersetCard 4 = centered ∪ (inner ∪ bad) := by
    ext Q
    constructor
    · intro hQ
      have ⟨hball,hcard⟩ := Finset.mem_powersetCard.mp hQ
      have hquartet : Q ∈ quartets n :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩
      by_cases hi : Q ⊆ inside
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_powersetCard.mpr ⟨hi,hcard⟩))
      by_cases hs : ∃ a ∈ Q, ∃ b ∈ Q, distance a = r ∧ distance b = r ∧ branch a ≠ branch b
      · have hball' : inBall T m r Q := fun x hx => (Finset.mem_filter.mp (hball hx)).2
        exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hquartet, (center_iff T Q m r hr).mpr ⟨hball',hs⟩⟩)
      have hex : ∃ a ∈ Q, a ∉ inside := by
        by_contra hn
        apply hi
        intro a ha
        by_contra ha'
        exact hn ⟨a,ha,ha'⟩
      obtain ⟨a,ha,hai⟩ := hex
      have har : distance a = r := by
        rcases lt_or_eq_of_le (Finset.mem_filter.mp (hball ha)).2 with hlt | he
        · exact (hai (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩)).elim
        · exact he
      have hone : Q ⊆ side (branch a) := by
        intro b hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (lt_or_eq_of_le (Finset.mem_filter.mp (hball hb)).2).imp
          id fun hbr => ⟨hbr,?_⟩⟩
        by_contra hne
        exact hs ⟨b,hb,a,ha,hbr,har,hne⟩
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨branch a,Finset.mem_univ _, Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hone,hcard⟩,
            fun h => hi (Finset.mem_powersetCard.mp h).1⟩⟩))
    · intro hQ
      rcases Finset.mem_union.mp hQ with hc | hbad
      · exact Finset.mem_powersetCard.mpr
          ⟨(center_mem hc).2.1, (Finset.mem_powersetCard.mp (center_mem hc).1).2⟩
      rcases Finset.mem_union.mp hbad with hi | hb
      · have hi_ball : inside ⊆ ball := by
          rw [ball_eq]
          exact Finset.subset_union_left
        exact Finset.powersetCard_mono hi_ball hi
      · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
        exact Finset.powersetCard_mono (ball_sub j) (Finset.mem_sdiff.mp hj).1
  have hparts := congrArg Finset.card partition
  rw [Finset.card_union_of_disjoint center_inner_bad,Finset.card_union_of_disjoint inner_bad,
    Finset.card_biUnion pairwise, Finset.card_powersetCard, ball_card] at hparts
  have hbad (j : Fin 3) : (singleOnly j).card + inner.card = (single j).card :=
    Finset.card_sdiff_add_card_eq_card (inner_single j)
  have hbad_sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hbad j)
  rw [Finset.sum_add_distrib,Finset.sum_const] at hbad_sum
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbad_sum
  have inner_size : inner.card = Nat.choose inside.card 4 := Finset.card_powersetCard _ _
  have single_size (j : Fin 3) : (single j).card = Nat.choose (inside.card + (boundaryAt j).card) 4 := by
    change ((side j).powersetCard 4).card = _
    rw [Finset.card_powersetCard,side_card]
  have boundary_size (j : Fin 3) : (boundaryAt j).card = boundaryCount T m r j := by
    simp [boundaryAt,boundary,distance,branch,boundaryCount,Finset.filter_filter]
  have count_as_int := congrArg (fun k : ℕ => (k : ℤ)) hparts
  have bad_as_int := congrArg (fun k : ℕ => (k : ℤ)) hbad_sum
  push_cast at count_as_int bad_as_int
  simp only [inner_size,single_size,boundary_size] at count_as_int bad_as_int
  change (centered.card : ℤ) = spanningCount inside.card (boundaryCount T m r)
  unfold spanningCount
  linarith

end ShortQuartets
