module

public import FoldingGap.Defs

@[expose] public section

namespace FoldingGap
open scoped Classical

variable {V S : Type*}

/-- The adjacency-list metric is exactly graph-theoretic indegree. -/
theorem actual_indegree [Fintype V] [DecidableEq V]
    {N : Graph V S} (hn : Valid N) (v : V) :
    (Finset.univ.filter (fun u => Arc N u v)).card = (N.parents v).length := by
  have h : (Finset.univ.filter (fun u => Arc N u v)) = (N.parents v).toFinset := by
    ext u
    simp [hn.adjacency]
  rw [h,List.toFinset_card_of_nodup (hn.parents_nodup v)]

lemma reach_rank {N : Graph V S} (hn : Valid N) {u v : V} (h : Reach N u v) :
    N.rank u ≤ N.rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih (le_of_lt (hn.increases _ _ h))

lemma reach_rank_strict {N : Graph V S} (hn : Valid N) {u v : V}
    (h : Reach N u v) (hne : u ≠ v) : N.rank u < N.rank v := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail hpath hstep => exact lt_of_le_of_lt (reach_rank hn hpath) (hn.increases _ _ hstep)

lemma fork_reaches {N : Graph V S} {v x y : V} (h : Fork N v x y) :
    Reach N v x ∧ Reach N v y := by
  rcases h with ⟨a,b,hva,hvb,_,hax,hby⟩
  exact ⟨(Relation.ReflTransGen.single hva).trans hax,
    (Relation.ReflTransGen.single hvb).trans hby⟩

lemma fork_strict {N : Graph V S} (hn : Valid N) {v x y : V} (h : Fork N v x y) :
    N.rank v < N.rank x ∧ N.rank v < N.rank y := by
  rcases h with ⟨a,b,hva,hvb,_,hax,hby⟩
  exact ⟨lt_of_lt_of_le (hn.increases _ _ hva) (reach_rank hn hax),
    lt_of_lt_of_le (hn.increases _ _ hvb) (reach_rank hn hby)⟩

lemma speciation_of_fork {N : Graph V S} (hn : Valid N) {v x y : V}
    (h : Fork N v x y) : Speciation N v x y := by
  have hs := fork_strict hn h
  refine ⟨Or.inr (Or.inl h),(fork_reaches h).1,?_,(fork_reaches h).2,?_⟩
  · intro he; subst x; exact (lt_irrefl _) hs.1
  · intro he; subst y; exact (lt_irrefl _) hs.2

lemma realizes_node_of_fork {N : Graph V S} (hn : Valid N)
    {l r : Tree S} {v x y : V} (hl : Realizes N l x) (hr : Realizes N r y)
    (h : Fork N v x y) : Realizes N (.node l r) v :=
  Realizes.node hl hr (speciation_of_fork hn h)

lemma mem_eq_of_length_le_one {A : Type*} {l : List A} {a b : A}
    (hl : l.length ≤ 1) (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at ha
  | cons x xs =>
      cases xs with
      | nil =>
          have ha' : a = x := by simpa using ha
          have hb' : b = x := by simpa using hb
          exact ha'.trans hb'.symm
      | cons y ys => simp only [List.length_cons] at hl; omega

lemma zero_hybrids_unique_parents [Fintype V] [DecidableEq V]
    {N : Graph V S} (hn : Valid N) (hzero : hybridCount N = 0) :
    ∀ a b c, Arc N a c → Arc N b c → a = b := by
  have hempty : (Finset.univ.filter (fun v : V => 2 ≤ (N.parents v).length)) = ∅ :=
    Finset.card_eq_zero.mp hzero
  intro a b c hac hbc
  have hlen : (N.parents c).length ≤ 1 := by
    by_contra h
    have htwo : 2 ≤ (N.parents c).length := by omega
    have hc : c ∈ Finset.univ.filter (fun v : V => 2 ≤ (N.parents v).length) := by
      simp [htwo]
    rw [hempty] at hc
    simp at hc
  exact mem_eq_of_length_le_one hlen ((hn.adjacency _ _).1 hac) ((hn.adjacency _ _).1 hbc)

lemma common_target_comparable {N : Graph V S}
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {p q z : V} (hp : Reach N p z) (hq : Reach N q z) :
    Reach N p q ∨ Reach N q p := by
  induction hp generalizing q with
  | refl => exact Or.inr hq
  | @tail d z hpd hdz ih =>
      cases hq with
      | refl => exact Or.inl (hpd.tail hdz)
      | @tail e z hqe hez =>
          have he : d = e := unique _ _ _ hdz hez
          subst e
          exact ih hqe

lemma reach_into_child {N : Graph V S}
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {p q z : V} (hp : Reach N p z) (hq : Arc N q z) : p = z ∨ Reach N p q := by
  cases hp with
  | refl => exact Or.inl rfl
  | @tail d z hpd hdz =>
      have hd : d = q := unique _ _ _ hdz hq
      subst d
      exact Or.inr hpd

lemma children_incomparable {N : Graph V S} (hn : Valid N)
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {v a b : V} (ha : Arc N v a) (hb : Arc N v b) (hne : a ≠ b) :
    ¬ Reach N a b ∧ ¬ Reach N b a := by
  constructor
  · intro hab
    rcases reach_into_child unique hab hb with h | h
    · exact hne h
    · have := reach_rank hn h
      have := hn.increases _ _ ha
      omega
  · intro hba
    rcases reach_into_child unique hba ha with h | h
    · exact hne h.symm
    · have := reach_rank hn h
      have := hn.increases _ _ hb
      omega

lemma fork_incomparable {N : Graph V S} (hn : Valid N)
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {v x y : V} (h : Fork N v x y) : ¬ Reach N x y ∧ ¬ Reach N y x := by
  rcases h with ⟨a,b,hva,hvb,hab,hax,hby⟩
  have hinc := children_incomparable hn unique hva hvb hab
  constructor
  · intro hxy
    rcases common_target_comparable unique (hax.trans hxy) hby with h | h
    · exact hinc.1 h
    · exact hinc.2 h
  · intro hyx
    rcases common_target_comparable unique hax (hby.trans hyx) with h | h
    · exact hinc.1 h
    · exact hinc.2 h

/-- In a tree there is no self-separation, so the full source Q² condition
    reduces to separation of the two different child images. -/
lemma fork_of_speciation_unique {N : Graph V S} (hn : Valid N)
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {v x y : V} (h : Speciation N v x y) : Fork N v x y := by
  rcases h.1 with hxx | hxy | hyy
  · exact False.elim ((fork_incomparable hn unique hxx).1 Relation.ReflTransGen.refl)
  · exact hxy
  · exact False.elim ((fork_incomparable hn unique hyy).1 Relation.ReflTransGen.refl)

lemma realizes_node_iff {N : Graph V S} {l r : Tree S} {v : V} :
    Realizes N (.node l r) v ↔
      ∃ x y, Realizes N l x ∧ Realizes N r y ∧ Speciation N v x y := by
  constructor
  · intro h
    cases h with
    | node hl hr hs => exact ⟨_,_,hl,hr,hs⟩
  · rintro ⟨x,y,hl,hr,hs⟩
    exact Realizes.node hl hr hs

/-- The incompatible triple obstruction is proved from actual graph paths. -/
theorem incompatible_triples {k : ℕ} {N : Graph V (Species k)} (hn : Valid N)
    (unique : ∀ a b c, Arc N a c → Arc N b c → a = b)
    {x y : V} (h0 : Realizes N (triple false) x) (h1 : Realizes N (triple true) y) : False := by
  change Realizes N (.node (.node (.leaf aTaxon) (.leaf bTaxon)) (.leaf cTaxon)) x at h0
  change Realizes N (.node (.leaf aTaxon) (.node (.leaf bTaxon) (.leaf cTaxon))) y at h1
  obtain ⟨u,c,hab,hc,hroot⟩ := realizes_node_iff.mp h0
  have hroot := fork_of_speciation_unique hn unique hroot
  cases hc
  obtain ⟨a,b,ha,hb,hpair⟩ := realizes_node_iff.mp hab
  have hpair := fork_of_speciation_unique hn unique hpair
  cases ha
  cases hb
  have hua := (fork_reaches hpair).1
  have hub := (fork_reaches hpair).2
  have huc := (fork_incomparable hn unique hroot).1
  obtain ⟨a,v,ha,hbc,hroot'⟩ := realizes_node_iff.mp h1
  have hroot' := fork_of_speciation_unique hn unique hroot'
  cases ha
  obtain ⟨b,c,hb,hc,hpair'⟩ := realizes_node_iff.mp hbc
  have hpair' := fork_of_speciation_unique hn unique hpair'
  cases hb
  cases hc
  have hvb := (fork_reaches hpair').1
  have hvc := (fork_reaches hpair').2
  have hva := (fork_incomparable hn unique hroot').2
  rcases common_target_comparable unique hub hvb with huv | hvu
  · exact huc (huv.trans hvc)
  · exact hva (hvu.trans hua)

lemma realizes_pad_contains {k : ℕ} {N : Graph V (Species k)}
    (t : Tree (Species k)) (j : ℕ) {x : V} (h : Realizes N (pad t j) x) :
    ∃ y, Realizes N t y := by
  by_cases hj : j < k
  · rw [pad, dite_eq_left hj] at h
    cases h with
    | node _ hr _ => exact realizes_pad_contains t (j+1) hr
  · rw [pad, dite_eq_right hj] at h
    exact ⟨x,h⟩
termination_by k-j
decreasing_by omega

theorem positive_lower_bound [Fintype V] [DecidableEq V]
    (k : ℕ) {N : Graph V (Species k)} (hn : Valid N)
    (h : PairReconciles N (copyTree k false) (copyTree k true)) : 1 ≤ hybridCount N := by
  by_contra hlt
  have hz : hybridCount N = 0 := by omega
  obtain ⟨u,v,x,y,_,_,_,hx,hy⟩ := h
  obtain ⟨x',hx'⟩ := realizes_pad_contains (triple false) 0 hx
  obtain ⟨y',hy'⟩ := realizes_pad_contains (triple true) 0 hy
  exact incompatible_triples hn (zero_hybrids_unique_parents hn hz) hx' hy'

/-- Every reticulation with a leaf child owns a different species leaf. -/
theorem terminal_bound [Fintype V] [DecidableEq V] [Fintype S]
    {N : Graph V S} (hn : Valid N) (ht : Terminal N) : hybridCount N ≤ Fintype.card S := by
  classical
  let R := {v : V // 2 ≤ (N.parents v).length}
  let f : R → S := fun v => Classical.choose (ht v.1 v.2)
  have hf : ∀ v : R, N.children v.1 = [N.leaf (f v)] :=
    fun v => Classical.choose_spec (ht v.1 v.2)
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha : Arc N a.1 (N.leaf (f a)) := by simp [Arc,hf a]
    have hb : Arc N b.1 (N.leaf (f a)) := by rw [hab]; simp [Arc,hf b]
    exact mem_eq_of_length_le_one (le_of_eq (hn.leaf_parents (f a)))
      ((hn.adjacency _ _).1 ha) ((hn.adjacency _ _).1 hb)
  calc
    hybridCount N = Fintype.card R := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective f inj

end FoldingGap
