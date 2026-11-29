import Std

/-! Unweighted binary trees in coordinates along the path between two reference leaves.
The equal-length local words encode finite binary tries. Unary trie vertices are
suppressed off the reference path; every vertex on the reference path is occupied. -/

namespace Birooted

def lcp : List Bool → List Bool → Nat
  | a :: as, b :: bs => if a = b then 1 + lcp as bs else 0
  | _, _ => 0

structure Spine (α : Type) where
  last : Nat
  site : α → Nat
  bounded : ∀ a, site a ≤ last
  occupied : ∀ i, i ≤ last → ∃ a, site a = i
  word : α → List Bool
  width : ∀ a b, (word a).length = (word b).length
  separate : ∀ a b, site a = site b → word a = word b → a = b

def Spine.distance (T : Spine α) := T.last + 2

inductive End | x | y deriving DecidableEq, Repr

def rank (T : Spine α) : End → α → Nat
  | .x, a => T.site a
  | .y, a => T.last - T.site a

/-- Depth of the pair's LCA when viewed from the specified reference leaf. -/
def depth (T : Spine α) (o : End) (a b : α) :=
  if T.site a = T.site b then rank T o a + 1 + lcp (T.word a) (T.word b)
  else min (rank T o a) (rank T o b)

/-- A binary route follows the spine, takes the side edge, then follows the local word. -/
def route (k : Nat) (w : List Bool) := List.replicate k true ++ false :: w

theorem route_lcp (i j : Nat) (u v : List Bool) :
    lcp (route i u) (route j v) =
      if i = j then i+1+lcp u v else min i j := by
  induction i generalizing j with
  | zero => cases j <;> simp [route, List.replicate_succ, lcp]
  | succ i ih =>
    cases j with
    | zero => simp [route, List.replicate_succ, lcp]
    | succ j =>
      change 1 + lcp (route i u) (route j v) = _
      rw [ih]
      split <;> split <;> omega

/-- The quartet with split (reference,a) | (b,c). -/
def Displays (T : Spine α) (o : End) (a b c : α) : Prop :=
  depth T o a b < depth T o b c ∧ depth T o a c < depth T o b c

theorem rank_eq_iff (T : Spine α) (o : End) (a b : α) :
    rank T o a = rank T o b ↔ T.site a = T.site b := by
  have := T.bounded a
  have := T.bounded b
  cases o <;> simp only [rank] <;> omega

theorem depth_is_lcp (T : Spine α) (o : End) (a b : α) :
    depth T o a b = lcp (route (rank T o a) (T.word a)) (route (rank T o b) (T.word b)) := by
  simp only [route_lcp, rank_eq_iff, depth]

theorem crossing (T : Spine α) (o : End) (a b c : α) (h : T.site b ≠ T.site c) :
    Displays T o a b c ↔ rank T o a < rank T o b ∧ rank T o a < rank T o c := by
  have hab := rank_eq_iff T o a b
  have hac := rank_eq_iff T o a c
  unfold Displays depth
  simp only [if_neg h]
  split <;> split <;> omega

/-- Two opposing rooted triples force three distinct attachments in order. -/
def Ordered (T : Spine α) (a b c : α) :=
  Displays T .x a b c ∧ Displays T .y c a b

theorem ordered_iff (T : Spine α) (a b c : α) :
    Ordered T a b c ↔ T.site a < T.site b ∧ T.site b < T.site c := by
  have ha := T.bounded a
  have hb := T.bounded b
  have hc := T.bounded c
  by_cases hbc : T.site b = T.site c
  · by_cases hab : T.site a = T.site b
    · have hac := hab.trans hbc
      simp only [Ordered, Displays, depth, if_pos hab, if_pos hac, if_pos hbc,
        if_pos hac.symm, if_pos hbc.symm, rank, hab, hbc]
      -- The unordered pair b,c appears in opposite orders in the two rooted views.
      have symm (u v : List Bool) : lcp u v = lcp v u := by
        induction u generalizing v with
        | nil => cases v <;> rfl
        | cons i us ih =>
          cases v with
          | nil => rfl
          | cons j vs => by_cases h : i = j <;> simp [lcp, h, Ne.symm, ih, eq_comm]
      rw [symm (T.word c) (T.word b)]
      simp only [if_true]
      omega
    · unfold Ordered
      rw [crossing T .y c a b hab]
      simp only [rank]
      omega
  · unfold Ordered
    rw [crossing T .x a b c hbc]
    by_cases hab : T.site a = T.site b
    · simp only [rank]; omega
    · rw [crossing T .y c a b hab]
      simp only [rank]; omega

/-- A pair in the auxiliary subtree is separated from every data leaf at that site. -/
theorem same_site_display (T : Spine α) (o : End) (a b c : α)
    (hbc : T.site b = T.site c)
    (wa : ∃ u, T.word a = false :: u)
    (wb : ∃ u, T.word b = true :: u)
    (wc : ∃ u, T.word c = true :: u) : Displays T o a b c := by
  obtain ⟨u, hu⟩ := wa
  obtain ⟨v, hv⟩ := wb
  obtain ⟨w, hw⟩ := wc
  by_cases hab : T.site a = T.site b
  · have hac := hab.trans hbc
    have hr := (rank_eq_iff T o a b).2 hab
    simp [Displays, depth, hab, hac, hbc, hr, hu, hv, hw, lcp] <;> omega
  · have hac : T.site a ≠ T.site c := fun h => hab (h.trans hbc.symm)
    have hr := (rank_eq_iff T o b c).2 hbc
    simp only [Displays, depth, if_pos hbc, if_neg hab, if_neg hac]
    omega

structure Triple (α : Type) where
  a : α
  b : α
  c : α

def Meets (P : α → Prop) (e : Triple α) := P e.a ∨ P e.b ∨ P e.c

abbrev Hypergraph (n m : Nat) := Fin m → Triple (Fin n)

def Colorable (H : Hypergraph n m) :=
  ∃ color : Fin n → Bool, ∀ j, Meets (fun a => color a = true) (H j) ∧
    Meets (fun a => color a = false) (H j)

inductive Taxon (n m t : Nat)
  | left | right
  | mark (k : Fin (t+1))
  | vertex (i : Fin t) (v : Fin n)
  | wire (i : Fin t) (e : Fin m) (o : End) (second : Bool)
  deriving DecidableEq

def Chain (T : Spine α) (o : End) (a b c p u v q : α) :=
  Displays T o a p u ∧ Displays T o b u v ∧ Displays T o c v q

/-- The first change of position in a chain requires an earlier guard. -/
theorem chain_exit (T : Spine α) (o : End) {a b c p u v q : α}
    (h : Chain T o a b c p u v q) (hpq : T.site p ≠ T.site q) :
    rank T o a < rank T o p ∨ rank T o b < rank T o p ∨ rank T o c < rank T o p := by
  obtain ⟨ha,hb,hc⟩ := h
  by_cases hpu : T.site p = T.site u
  · have ru := (rank_eq_iff T o p u).2 hpu
    by_cases huv : T.site u = T.site v
    · have rv := (rank_eq_iff T o u v).2 huv
      have hvq : T.site v ≠ T.site q := fun e => hpq (hpu.trans (huv.trans e))
      have := ((crossing T o c v q hvq).1 hc).1
      omega
    · have := ((crossing T o b u v huv).1 hb).1
      omega
  · exact Or.inl (((crossing T o a p u hpu).1 ha).1)

def blockChain (H : Hypergraph n m) (T : Spine (Taxon n m t))
    (i : Fin t) (j : Fin m) (o : End) :=
  let e := H j
  let start := match o with | .x => i.succ | .y => i.castSucc
  let finish := match o with | .x => Taxon.right | .y => Taxon.left
  Chain T o (.vertex i e.a) (.vertex i e.b) (.vertex i e.c)
    (.mark start) (.wire i j o false) (.wire i j o true) finish

structure Realizes (H : Hypergraph n m) (T : Spine (Taxon n m t)) : Prop where
  order : ∀ k, Ordered T .left (.mark k) .right
  chains : ∀ i j o, blockChain H T i j o

theorem block_gap (H : Hypergraph n m) (T : Spine (Taxon n m t)) (h : Realizes H T)
    (bad : ¬ Colorable H) (i : Fin t) :
    T.site (.mark i.castSucc) + 2 ≤ T.site (.mark i.succ) := by
  apply Classical.byContradiction
  intro small
  apply bad
  let cut := T.site (.mark i.succ)
  refine ⟨fun v => decide (T.site (.vertex i v) < cut), ?_⟩
  intro j
  have hx := (ordered_iff T ..).1 (h.order i.succ)
  have hy := (ordered_iff T ..).1 (h.order i.castSucc)
  have ex := chain_exit T .x (h.chains i j .x) (Nat.ne_of_lt hx.2)
  have ey := chain_exit T .y (h.chains i j .y) (Ne.symm (Nat.ne_of_lt hy.1))
  have b₁ := T.bounded (.vertex i (H j).a)
  have b₂ := T.bounded (.vertex i (H j).b)
  have b₃ := T.bounded (.vertex i (H j).c)
  have bm := T.bounded (.mark i.castSucc)
  simp only [rank] at ex ey
  simp only [Meets, decide_eq_true_eq, decide_eq_false_iff_not, cut]
  exact ⟨ex, by omega⟩

theorem distance_lower (H : Hypergraph n m) (T : Spine (Taxon n m t))
    (h : Realizes H T) : 4 ≤ T.distance := by
  have := (ordered_iff T ..).1 (h.order (0 : Fin (t+1)))
  have := T.bounded .right
  unfold Spine.distance
  omega

theorem amplified_lower (H : Hypergraph n m) (T : Spine (Taxon n m t))
    (h : Realizes H T) (bad : ¬ Colorable H) : 2*t+4 ≤ T.distance := by
  have growth (k : Nat) (hk : k ≤ t) : 2*k+1 ≤ T.site (.mark ⟨k, by omega⟩) := by
    induction k with
    | zero =>
      change 1 ≤ T.site (.mark 0)
      have := (ordered_iff T ..).1 (h.order (0 : Fin (t+1)))
      omega
    | succ k ih =>
      have prior := ih (by omega)
      have step := block_gap H T h bad (⟨k, by omega⟩ : Fin t)
      change T.site (.mark ⟨k, _⟩) + 2 ≤ T.site (.mark ⟨k+1, _⟩) at step
      omega
  have lower := growth t (by omega)
  have lastOrder := (ordered_iff T ..).1 (h.order (⟨t, by omega⟩ : Fin (t+1)))
  have := T.bounded .right
  unfold Spine.distance
  omega

def allTaxa (n m t : Nat) : List (Taxon n m t) :=
  [.left, .right] ++ (List.ofFn (fun k => Taxon.mark k)) ++
  (List.ofFn (fun i => List.ofFn (fun v => Taxon.vertex i v))).flatten ++
  (List.ofFn (fun i => (List.ofFn (fun j =>
    [Taxon.wire i j .x false, .wire i j .x true,
     .wire i j .y false, .wire i j .y true])).flatten)).flatten

theorem mem_allTaxa (a : Taxon n m t) : a ∈ allTaxa n m t := by
  cases a with
  | left | right => simp [allTaxa]
  | mark k =>
    simp only [allTaxa, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨k,rfl⟩)))
  | vertex i v =>
    simp only [allTaxa, List.mem_append]
    left; right
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_ofFn.mpr ⟨v,rfl⟩⟩
  | wire i j o s =>
    simp only [allTaxa, List.mem_append]
    right
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩⟩
    cases o <;> cases s <;> simp

def auxiliary : Taxon n m t → Bool
  | .vertex .. => false
  | _ => true

/-- All auxiliary leaves at one site share a clade disjoint from the vertex labels.
The finite equal-width suffix gives each taxon a distinct terminal. -/
def codedWord (a : Taxon n m t) :=
  auxiliary a :: (allTaxa n m t).map (fun v => decide (v = a))

def makeTree (cap : Nat) (pos : Taxon n m t → Nat)
    (bound : ∀ a, pos a ≤ cap) (filled : ∀ i, i ≤ cap → ∃ a, pos a = i) :
    Spine (Taxon n m t) where
  last := cap
  site := pos
  bounded := bound
  occupied := filled
  word := codedWord
  width := by intro a b; simp [codedWord]
  separate := by
    intro a b _ h
    have htail := (List.cons.inj h).2
    have hbit := List.map_inj_left.mp htail a (mem_allTaxa a)
    simpa using hbit

/-- A closure rule shared by the two constructive witnesses. -/
private theorem wire_display (T : Spine (Taxon n m t)) (words : T.word = codedWord)
    (o : End) (a b c : Taxon n m t) (wa : auxiliary a = false)
    (wb : auxiliary b = true) (wc : auxiliary c = true)
    (geometry : T.site b = T.site c ∨ rank T o a < rank T o b ∧ rank T o a < rank T o c) :
    Displays T o a b c := by
  by_cases h : T.site b = T.site c
  · apply same_site_display T o a b c h
    all_goals simp [words, codedWord, wa, wb, wc]
  · exact (crossing T o a b c h).2 (geometry.resolve_left h)

def selected (o : End) (red : Bool) := match o with | .x => red | .y => !red
def endpoint (r : Nat) : End → Nat | .x => r+2 | .y => 0

def marker (r : Nat) (k : Fin (t+1)) := min k.val r + 1

def spreadPos (H : Hypergraph n m) (color : Fin n → Bool) (r : Nat) : Taxon n m t → Nat
  | .left => 0
  | .right => r+2
  | .mark k => marker r k
  | .vertex _ v => if color v then 0 else r+2
  | .wire i j o second =>
    if selected o (color (H j).a) || (second && selected o (color (H j).b))
    then endpoint r o else marker r (match o with | .x => i.succ | .y => i.castSucc)

def spreadTree (H : Hypergraph n m) (color : Fin n → Bool) (r t : Nat) (ht : r ≤ t) :
    Spine (Taxon n m t) :=
  makeTree (r+2) (spreadPos H color r) (by
    intro a
    cases a with
    | left | right | mark => simp [spreadPos, marker] <;> omega
    | vertex => simp only [spreadPos]; split <;> omega
    | wire i j o b =>
      cases o <;> simp only [spreadPos] <;> split <;> simp [endpoint, marker] <;> omega)
  (by
    intro k hk
    by_cases h₀ : k = 0
    · exact ⟨.left, h₀.symm⟩
    by_cases hlast : k = r+2
    · exact ⟨.right, hlast.symm⟩
    · exact ⟨.mark ⟨k-1, by omega⟩, by simp [spreadPos, marker]; omega⟩)

private theorem spread_chain (H : Hypergraph n m) (color : Fin n → Bool)
    (good : ∀ j, Meets (fun a => color a = true) (H j) ∧
                 Meets (fun a => color a = false) (H j))
    (r : Nat) (ht : r ≤ t) (i : Fin t) (j : Fin m) (o : End) :
    blockChain H (spreadTree H color r t ht) i j o := by
  have hj := good j
  cases o <;>
    refine ⟨wire_display _ rfl _ _ _ _ rfl rfl rfl ?_,
            wire_display _ rfl _ _ _ _ rfl rfl rfl ?_,
            wire_display _ rfl _ _ _ _ rfl rfl rfl ?_⟩ <;>
    cases ha : color (H j).a <;> cases hb : color (H j).b <;> cases hc : color (H j).c <;>
    simp_all [spreadTree, makeTree, rank, spreadPos, selected, endpoint, marker, Meets] <;> omega

theorem spread_witness (H : Hypergraph n m) (r t : Nat) (ht : r ≤ t) (yes : Colorable H) :
    ∃ T : Spine (Taxon n m t), Realizes H T ∧ T.distance = r+4 := by
  obtain ⟨color, good⟩ := yes
  refine ⟨spreadTree H color r t ht, ⟨?_,spread_chain H color good r ht⟩,rfl⟩
  intro k
  apply (ordered_iff _ ..).2
  change 0 < min k.val r + 1 ∧ min k.val r + 1 < r+2
  omega

theorem short_witness (H : Hypergraph n m) (t : Nat) (yes : Colorable H) :
    ∃ T : Spine (Taxon n m t), Realizes H T ∧ T.distance = 4 :=
  spread_witness H 0 t (Nat.zero_le _) yes

def longPos : Taxon n m t → Nat
  | .left => 0
  | .right => 2*t+2
  | .mark k => 2*k.val+1
  | .vertex i _ => 2*i.val+2
  | .wire i _ .x _ => 2*i.val+3
  | .wire i _ .y _ => 2*i.val+1

def longTree (n m t : Nat) (v₀ : Fin n) : Spine (Taxon n m t) :=
  makeTree (2*t+2) longPos (by
    intro a
    cases a with
    | left | right | mark | vertex => simp [longPos] <;> omega
    | wire i j o b => cases o <;> simp [longPos] <;> omega)
  (by
    intro k hk
    by_cases h₀ : k = 0
    · exact ⟨.left, h₀.symm⟩
    by_cases hlast : k = 2*t+2
    · exact ⟨.right, hlast.symm⟩
    by_cases odd : k % 2 = 1
    · exact ⟨.mark ⟨k/2, by omega⟩, by simp [longPos]; omega⟩
    · exact ⟨.vertex ⟨(k-2)/2, by omega⟩ v₀, by simp [longPos]; omega⟩)

theorem long_witness (H : Hypergraph n m) (t : Nat) (v₀ : Fin n) :
    Realizes H (longTree n m t v₀) := by
  constructor
  · intro k
    apply (ordered_iff _ ..).2
    change 0 < 2*k.val+1 ∧ 2*k.val+1 < 2*t+2
    omega
  · intro i j o
    cases o <;>
      refine ⟨wire_display _ rfl _ _ _ _ rfl rfl rfl ?_,
              wire_display _ rfl _ _ _ _ rfl rfl rfl ?_,
              wire_display _ rfl _ _ _ _ rfl rfl rfl ?_⟩ <;>
      simp [longTree, makeTree, rank, longPos, Fin.succ] <;> omega

def IsMinimum (H : Hypergraph n m) (t d : Nat) :=
  (∃ T : Spine (Taxon n m t), Realizes H T ∧ T.distance = d) ∧
  ∀ T : Spine (Taxon n m t), Realizes H T → d ≤ T.distance

theorem exact_gap (H : Hypergraph n m) (v₀ : Fin n) (t : Nat) :
    (Colorable H → IsMinimum H t 4) ∧ (¬ Colorable H → IsMinimum H t (2*t+4)) := by
  constructor
  · intro yes
    exact ⟨short_witness H t yes, fun T h => distance_lower H T h⟩
  · intro no
    exact ⟨⟨longTree n m t v₀, long_witness H t v₀, by rfl⟩,
      fun T h => amplified_lower H T h no⟩

theorem distance_four_iff (H : Hypergraph n m) :
    (∃ T : Spine (Taxon n m 1), Realizes H T ∧ T.distance = 4) ↔ Colorable H := by
  constructor
  · rintro ⟨T, h, hd⟩
    apply Classical.byContradiction
    intro no
    have := amplified_lower H T h no
    omega
  · exact short_witness H 1

/-- The same compatible input encodes both the exact and the bounded decision problem. -/
theorem fixed_distance_iff (H : Hypergraph n m) (r : Nat) :
    ((∃ T : Spine (Taxon n m (r+1)), Realizes H T ∧ T.distance = r+4) ↔ Colorable H) ∧
    ((∃ T : Spine (Taxon n m (r+1)), Realizes H T ∧ T.distance ≤ r+4) ↔ Colorable H) := by
  have sound (T : Spine (Taxon n m (r+1))) (h : Realizes H T) (hd : T.distance ≤ r+4) :
      Colorable H := by
    apply Classical.byContradiction
    intro no
    have := amplified_lower H T h no
    omega
  exact ⟨⟨fun ⟨T,h,hd⟩ => sound T h (by omega), spread_witness H r (r+1) (by omega)⟩,
    ⟨fun ⟨T,h,hd⟩ => sound T h hd, fun yes => by
      obtain ⟨T,h,hd⟩ := spread_witness H r (r+1) (by omega) yes
      exact ⟨T,h,by omega⟩⟩⟩

/-- Anchors are implicit in the taxon type and explicit in each input quartet. -/
structure Quartet (α : Type) where
  view : End
  outgroup : α
  first : α
  second : α

def Quartet.Holds (T : Spine α) (q : Quartet α) :=
  Displays T q.view q.outgroup q.first q.second

def family (n : Nat) (f : Fin n → List α) := (List.ofFn f).flatten

private theorem family_forall (f : Fin n → List α) (P : α → Prop) :
    (∀ a ∈ family n f, P a) ↔ ∀ i, ∀ a ∈ f i, P a := by
  simp [family, List.forall_mem_flatten, List.mem_ofFn]
  exact ⟨fun h i a => h a i, fun h a i => h i a⟩

private theorem family_size (f : Fin n → List α) (k : Nat) (h : ∀ i, (f i).length = k) :
    (family n f).length = n*k := by
  induction n with
  | zero => simp [family]
  | succ n ih =>
    change ((List.ofFn f).flatten).length = _
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h]
    change k + (family n (fun i => f i.succ)).length = _
    rw [ih _ (fun i => h i.succ), Nat.succ_mul, Nat.add_comm]

def orderInput (k : Fin (t+1)) : List (Quartet (Taxon n m t)) :=
  [⟨.x,.left,.mark k,.right⟩, ⟨.y,.right,.left,.mark k⟩]

def chainInput (H : Hypergraph n m) (i : Fin t) (j : Fin m) (o : End) :
    List (Quartet (Taxon n m t)) :=
  let e := H j
  let p := Taxon.mark (match o with | .x => i.succ | .y => i.castSucc)
  let q := match o with | .x => Taxon.right | .y => Taxon.left
  let u := Taxon.wire i j o false
  let v := Taxon.wire i j o true
  [⟨o,.vertex i e.a,p,u⟩, ⟨o,.vertex i e.b,u,v⟩, ⟨o,.vertex i e.c,v,q⟩]

def quartetInput (H : Hypergraph n m) (t : Nat) : List (Quartet (Taxon n m t)) :=
  family (t+1) orderInput ++ family t (fun i =>
    family m (fun j => chainInput H i j .x ++ chainInput H i j .y))

theorem input_correct (H : Hypergraph n m) (T : Spine (Taxon n m t)) :
    (∀ q ∈ quartetInput H t, Quartet.Holds T q) ↔ Realizes H T := by
  simp only [quartetInput, List.forall_mem_append, family_forall, orderInput, chainInput,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Quartet.Holds]
  constructor
  · rintro ⟨ordering, clauses⟩
    exact ⟨ordering, fun i j o => by cases o
                                     · exact (clauses i j).1
                                     · exact (clauses i j).2⟩
  · intro h
    exact ⟨h.order, fun i j => ⟨h.chains i j .x, h.chains i j .y⟩⟩

theorem quartet_labels_distinct (H : Hypergraph n m) (t : Nat) :
    ∀ q ∈ quartetInput H t, q.outgroup ≠ q.first ∧ q.outgroup ≠ q.second ∧ q.first ≠ q.second := by
  simp only [quartetInput, List.forall_mem_append, family_forall, orderInput, chainInput,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  simp

theorem input_size (H : Hypergraph n m) (t : Nat) :
    (quartetInput H t).length = (t+1)*2 + t*(m*6) := by
  unfold quartetInput
  rw [List.length_append, family_size _ 2 (by intro; rfl), family_size _ (m*6)]
  intro i
  exact family_size _ 6 (by intro; rfl)

theorem leaf_count (n m t : Nat) :
    (allTaxa n m t).length + 2 = 5 + t*(1+n+4*m) := by
  simp only [allTaxa, List.length_append, List.length_ofFn]
  change 2 + (t+1) + (family t _).length + (family t _).length + 2 = _
  rw [family_size _ n (by intro; apply List.length_ofFn), family_size _ (m*4)]
  · simp [Nat.mul_add, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega
  · intro i
    exact family_size _ 4 (by intro; rfl)

/-- Integer form of the approximation gap with exponent h/(h+1). -/
theorem power_gap (N S t h : Nat) (hs : 0 < S) (hN : N ≤ S*t)
    (ht : t = (4*S)^(h+1)) : 4^(h+1) * N^h < (2*t+4)^(h+1) := by
  have coeff : 4^(h+1)*S^h ≤ t := by
    rw [ht, Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by omega))
  calc
    4^(h+1)*N^h ≤ 4^(h+1)*(S*t)^h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
    _ = (4^(h+1)*S^h)*t^h := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ t*t^h := Nat.mul_le_mul_right _ coeff
    _ = t^(h+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < (2*t+4)^(h+1) := Nat.pow_lt_pow_left (by omega) (by omega)

/-- Size separation on the actual leaf count in the generated instance. -/
theorem amplified_size_gap (n m h : Nat) :
    let S := 6+n+4*m
    let t := (4*S)^(h+1)
    4^(h+1) * ((allTaxa n m t).length + 2)^h < (2*t+4)^(h+1) := by
  dsimp only
  let S := 6+n+4*m
  let t := (4*S)^(h+1)
  change 4^(h+1)*((allTaxa n m t).length+2)^h < (2*t+4)^(h+1)
  apply power_gap _ S t h (by dsimp [S]; omega) _ rfl
  rw [leaf_count]
  have ht : 0 < t := Nat.pow_pos (by dsimp [S]; omega)
  have hs : S = (1+n+4*m)+5 := by dsimp [S]; omega
  rw [hs, Nat.add_mul, Nat.mul_comm (1+n+4*m) t]
  omega

end Birooted
