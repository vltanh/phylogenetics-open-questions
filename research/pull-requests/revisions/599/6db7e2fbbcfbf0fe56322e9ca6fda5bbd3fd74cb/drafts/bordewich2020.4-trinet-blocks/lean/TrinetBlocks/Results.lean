module
public import TrinetBlocks.Defs
public section
noncomputable section
namespace TrinetBlocks

theorem trace_state {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    State (X ∩ Y) (trace Y d) := by
  -- Simultaneous induction on d and its side lists. Keep surviving labels in
  -- their original order; smartFork/smartGall only remove vacant/unary positions.
  sorry

theorem trace_comp (d : Tree) (A B : Finset Nat) :
    trace B (trace A d) = trace (A ∩ B) d := by
  -- A retained vertex branches toward two labels in A∩B precisely when it survives
  -- both prunings. Apply this identity simultaneously to each ordered side.
  sorry

theorem decode_ordinary {X : Finset Nat} {d : Tree} (hd : State X d) : Ordinary X (decode d) := by
  -- A bottomless gall becomes a fork of two side caterpillars on disjoint labels.
  sorry

theorem ordinary_code {X : Finset Nat} {n : Tree} (hn : Ordinary X n) :
    State X n ∧ decode n = n := by
  -- The input already orders its fork children and gall sides. A present bottom
  -- and the arity condition ensure that ordinaryGall keeps each original gall.
  sorry

theorem level_one_grammar (g : DAG) (X : Finset Nat) (hx : X.Nonempty) :
    LevelOne g X ↔ ∃ n, Ordinary X n ∧ Iso (expand n) g := by
  -- For the reverse direction expand the root constructor on disjoint addresses.
  -- In the forward direction the root forks across bridges or begins a unique
  -- split/rejoin cycle. Peel its pendant components and recur on their sizes.
  sorry

theorem network_key {X : Finset Nat} {m n : Tree} (hm : Ordinary X m) (hn : Ordinary X n) :
    key m = key n ↔ Iso (expand m) (expand n) := by
  -- Strip the unique top constructor. An isomorphism permutes the two children
  -- or two gall sides, fixes the bottom and preserves the order along each side.
  sorry

theorem graph_restriction {X Y : Finset Nat} {n : Tree} (hn : Ordinary X n)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand n) Y (expand (restrictOrd Y n)) := by
  -- When the bottom disappears, restriction is a tree on the occupied side
  -- prefixes. With both a side and the bottom present, both routes from the split
  -- survive, and suppression deletes empty attachment positions only.
  sorry

theorem decode_trace {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := by
  -- Use restriction of a side caterpillar = caterpillar of the restricted side.
  sorry

theorem decoded_graph_trace {X Y : Finset Nat} {d : Tree} (hd : State X d)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand (decode d)) Y (expand (decode (trace Y d))) := by
  rw [decode_trace hd Y]
  exact graph_restriction (decode_ordinary hd) hy hsub

theorem amalgamate_exists {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q)
    (hs : trace (X ∩ Y) p = trace (X ∩ Y) q) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  -- Induct on the sum of node counts. Strip a root with one shared-bearing child.
  -- At matched branching roots join the matching children, interleave each pair
  -- of private side gaps, and fork two private bottoms in the common bottom slot.
  sorry

theorem amalgamate_iff {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q) :
    (∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q) ↔
      trace (X ∩ Y) p = trace (X ∩ Y) q := by
  constructor
  · rintro ⟨d, _, rfl, rfl⟩
    rw [trace_comp, trace_comp]
    congr 1
    ext x
    simp [and_left_comm, and_assoc, and_comm]
  · exact amalgamate_exists hp hq

theorem shared_binet : key (restrictOrd {0,1} (attachment 0 1 2)) =
    key (restrictOrd {0,1} (attachment 1 0 3)) := by decide

theorem opposite_orders : ¬ ∃ n, Ordinary {0,1,2,3} n ∧
    key (restrictOrd {0,1,2} n) = key (attachment 0 1 2) ∧
    key (restrictOrd {0,1,3} n) = key (attachment 1 0 3) := by
  -- In any coding the unique tree LCA of 0 and 1 must be the retained gall
  -- for each restriction. Its one occupied side would have both strict orders.
  sorry

theorem bag_optimum (t : Bags) (ht : Valid t) {p : Tree} (hp : State (rootBag t) p) :
    (∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p) ∧
    (∀ d, State (allTaxa t) d → trace (rootBag t) d = p →
      score (allConstraints t) (decode d) ≤ value t p) := by
  -- Induct on the bag tree and its ordered child list. Each compatible child
  -- state is feasible on the separator by fork extension. Integrate its maximizing
  -- witness using amalgamate_iff and ValidChildren's running intersection.
  sorry

theorem state_count (X : Finset Nat) : ∃ states : Finset Tree,
    (∀ d, d ∈ states ↔ State X d) ∧ states.card ≤ stateBound X.card := by
  -- Encode at most 2j-1 vertices by a plane shape, node/edge types and a leaf
  -- permutation; the empty state accounts for the j=0 term.
  sorry

private theorem state_nonempty (X : Finset Nat) : ∃ t, State X t := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨.empty, by simp [State, legal, leaves, taxa]⟩
  | @insert x X hx ih =>
    obtain ⟨t, hl, hd, htax⟩ := ih
    by_cases h : t = .empty
    · subst t
      have hX : X = ∅ := by simpa [taxa, leaves] using htax.symm
      subst X
      exact ⟨.tip x, by simp [State, legal, leaves, taxa]⟩
    · have fresh : x ∉ leaves t := by simpa [← htax, taxa] using hx
      exact ⟨.fork (.tip x) t, by simp [State, legal, h, hl, leaves, fresh, hd, taxa, ← htax]⟩

theorem weighted_witness (t : Bags) (ht : Valid t) :
    ∃ n, Ordinary (allTaxa t) n ∧ score (allConstraints t) n = optimum t ∧
      ∀ m, Ordinary (allTaxa t) m → score (allConstraints t) m ≤ optimum t := by
  classical
  obtain ⟨states, hs, _⟩ := state_count (rootBag t)
  obtain ⟨p₀, hp₀⟩ := state_nonempty (rootBag t)
  let vals := states.image (value t)
  have hne : vals.Nonempty := ⟨_, Finset.mem_image_of_mem _ ((hs p₀).2 hp₀)⟩
  let top := vals.max' hne
  obtain ⟨p, hps, hp⟩ := Finset.mem_image.mp (vals.max'_mem hne)
  have bound (q : Tree) (hq : State (rootBag t) q) : value t q ≤ top :=
    vals.le_max' _ (Finset.mem_image_of_mem _ ((hs q).2 hq))
  have hgreat : IsGreatest {v : Nat | ∃ q, State (rootBag t) q ∧ v = value t q} top := by
    refine ⟨⟨p, (hs p).1 hps, hp.symm⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact bound q hq
  have ho : optimum t = top := hgreat.csSup_eq
  obtain ⟨⟨d, hd, _, hscore⟩, _⟩ := bag_optimum t ht ((hs p).1 hps)
  refine ⟨decode d, decode_ordinary hd, hscore.trans (hp.trans ho.symm), ?_⟩
  intro m hm
  obtain ⟨hsM, hdec⟩ := ordinary_code hm
  have hsubset : rootBag t ⊆ allTaxa t := by cases t; exact Finset.subset_union_left
  have htM := trace_state hsM (rootBag t)
  rw [Finset.inter_eq_right.mpr hsubset] at htM
  have ub := (bag_optimum t ht htM).2 m hsM rfl
  simpa [hdec, ho] using ub.trans (bound _ htM)


theorem edge_comparisons (b : Nat) (sizes : List (Nat × Nat))
    (h : ∀ e ∈ sizes, e.1 ≤ stateBound b ∧ e.2 ≤ stateBound b) :
    (sizes.map (fun e => e.1 * e.2)).sum ≤ comparisonsBound b sizes.length := by
  induction sizes with
  | nil => simp [comparisonsBound]
  | cons edge tail ih =>
    have he := h edge (by simp)
    have htail := ih (fun e he' => h e (by simp [he']))
    have hprod := Nat.mul_le_mul he.1 he.2
    simpa [comparisonsBound, Nat.succ_mul, pow_two, Nat.add_comm, Nat.add_left_comm]
      using Nat.add_le_add hprod htail

theorem incidence_bag_size (scopes : Nat → Finset Nat) (bag : Finset (Nat ⊕ Nat)) (r : Nat)
    (h : ∀ i, Sum.inr i ∈ bag → (scopes i).card ≤ r) :
    (toPrimal scopes bag).card ≤ max 1 r * bag.card := by
  classical
  unfold toPrimal
  calc
    _ ≤ ∑ v ∈ bag, (Sum.elim (fun x : Nat => {x}) scopes v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ bag, max 1 r := by
      apply Finset.sum_le_sum
      intro v hv
      cases v with
      | inl x => simp
      | inr i => exact (h i hv).trans (le_max_right 1 r)
    _ = _ := by simp [Nat.mul_comm]

theorem incidence_decomposition {k : Nat} (parent : Fin k → Fin k)
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    (bag : Fin k → Finset (Nat ⊕ Nat)) (scopes : Nat → Finset Nat)
    (hr : Running parent bag)
    (edge : ∀ j i x, Sum.inr i ∈ bag j → x ∈ scopes i →
      ∃ t, Sum.inr i ∈ bag t ∧ Sum.inl x ∈ bag t) :
    Running parent (fun t => toPrimal scopes (bag t)) ∧
    ∀ j i, Sum.inr i ∈ bag j → scopes i ⊆ toPrimal scopes (bag j) := by
  constructor
  · -- The taxon's original connected occurrence subtree intersects every incident
    -- constraint subtree. Their union, exactly its new occurrence set, is connected.
    sorry
  · intro j i hi x hx
    exact Finset.mem_biUnion.mpr ⟨Sum.inr i, hi, hx⟩

theorem state_growth (b : Nat) : stateBound b ≤ (576 * (b+1))^b := by
  have fac : b.factorial ≤ (b+1)^b := by
    induction b with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ]
      have hpow : (n+1)^n ≤ (n+2)^n := Nat.pow_le_pow_left (by omega) n
      simpa [Nat.mul_comm] using Nat.mul_le_mul (show n+1 ≤ n+2 by omega) (ih.trans hpow)
  unfold stateBound
  rw [pow_mul, mul_pow]
  exact Nat.mul_le_mul_left _ fac

private theorem score_le_total (cs : List Constraint) (n : Tree) :
    score cs n ≤ (cs.map Constraint.weight).sum := by
  induction cs with
  | nil => simp [score]
  | cons c cs ih =>
    change reward c n + score cs n ≤ c.weight + (cs.map Constraint.weight).sum
    have hr : reward c n ≤ c.weight := by
      unfold reward
      split <;> simp
    exact Nat.add_le_add hr ih

private theorem score_full_iff (cs : List Constraint) (n : Tree)
    (hpos : ∀ c ∈ cs, 0 < c.weight) :
    score cs n = (cs.map Constraint.weight).sum ↔
      ∀ c ∈ cs, key (restrictOrd c.scope n) = key c.target := by
  induction cs with
  | nil => simp [score]
  | cons c cs ih =>
    obtain ⟨hcpos, htail⟩ := List.forall_mem_cons.mp hpos
    have hrest := ih htail
    change reward c n + score cs n = c.weight + (cs.map Constraint.weight).sum ↔ _
    rw [List.forall_mem_cons]
    by_cases hc : key (restrictOrd c.scope n) = key c.target
    · simpa [reward, hc] using hrest
    · have hub := score_le_total cs n
      simp only [reward, hc, if_false, Nat.zero_add, false_and, iff_false]
      omega

theorem feasible_iff (t : Bags) (ht : Valid t)
    (hpos : ∀ c ∈ allConstraints t, 0 < c.weight) :
    (∃ n, Ordinary (allTaxa t) n ∧ ∀ c ∈ allConstraints t,
      key (restrictOrd c.scope n) = key c.target) ↔
    optimum t = ((allConstraints t).map Constraint.weight).sum := by
  obtain ⟨m, hm, hscore, hmax⟩ := weighted_witness t ht
  constructor
  · rintro ⟨n, hn, hall⟩
    have heq := (score_full_iff (allConstraints t) n hpos).2 hall
    have hlow := hmax n hn
    have hupp := score_le_total (allConstraints t) m
    omega
  · intro h
    exact ⟨m, hm, (score_full_iff (allConstraints t) m hpos).1 (hscore.trans h)⟩

end TrinetBlocks
