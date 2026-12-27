module

public import SlicedMSA.Defs

@[expose] public section

open scoped BigOperators

namespace SlicedMSAChallenge

private theorem boxPairs_cons_cons {A : Type*} (x y : A) (xs : List A) :
    boxPairs (x :: y :: xs) = (x,y) :: boxPairs (y::xs) := rfl

private theorem rank_mono {k : ℕ} {q r : Grid k} (h : ∀ i, q i ≤ r i) :
    gridRank q ≤ gridRank r := Finset.sum_le_sum (fun i _ => h i)

private theorem rank_progress {k : ℕ} (q : Grid k) (move : Mask k) (hm : nonemptyMask move) :
    gridRank q < gridRank (advance q move) := by
  obtain ⟨i, hi⟩ := hm
  apply Finset.sum_lt_sum
  · intro j _
    simp [advance]
  · exact ⟨i, Finset.mem_univ i, by simp [advance, hi]⟩

private theorem lower_of_later_box {k : ℕ} (head : Grid k) (tail : List (Grid k))
    (h : ∀ box ∈ boxPairs (head::tail), ∀ i, box.1 i ≤ box.2 i) :
    ∀ box ∈ boxPairs (head::tail), ∀ i, head i ≤ box.1 i := by
  induction tail generalizing head with
  | nil =>
    intro box hb
    simp [boxPairs] at hb
  | cons second rest ih =>
    intro box hb i
    rw [boxPairs_cons_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact le_rfl
    · have hl := h (head,second) (by simp [boxPairs_cons_cons]) i
      exact hl.trans (ih second
        (fun other ho => h other (by simp [boxPairs_cons_cons, ho])) box hb i)

private theorem boxes_comparable {k : ℕ} (cuts : List (Grid k))
    (h : ∀ box ∈ boxPairs cuts, ∀ i, box.1 i ≤ box.2 i)
    (a b : Grid k × Grid k) (ha : a ∈ boxPairs cuts) (hb : b ∈ boxPairs cuts) :
    a = b ∨ (∀ i, a.2 i ≤ b.1 i) ∨ (∀ i, b.2 i ≤ a.1 i) := by
  induction cuts with
  | nil => simp [boxPairs] at ha
  | cons x tail ih =>
    cases tail with
    | nil => simp [boxPairs] at ha
    | cons y ys =>
      have htail (box : Grid k × Grid k) (hb : box ∈ boxPairs (y::ys)) :
          ∀ i, box.1 i ≤ box.2 i := h _ (by simp [boxPairs_cons_cons, hb])
      rw [boxPairs_cons_cons, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (lower_of_later_box y ys htail b hb))
      · exact Or.inr (Or.inr (lower_of_later_box y ys htail a ha))
      · exact ih htail ha hb

theorem active_box_edge_cap {k : ℕ} (n : Grid k) (cuts : List (Grid k)) (ordered : chain n cuts)
    (box : Grid k × Grid k) (available : box ∈ boxPairs cuts)
    (q : Grid k) (move : Mask k) (here : inBox box q)
    (beforeCut : gridRank q < gridRank box.2) (moves : nonemptyMask move) :
    edgeBox cuts q (advance q move) ↔ ∀ i, advance q move i ≤ box.2 i := by
  constructor
  · rintro ⟨other, allowed, hq, hr⟩
    rcases boxes_comparable cuts (fun y hy => (ordered.2.2 y hy).1)
      box other available allowed with rfl | later | earlier
    · exact fun i => (hr i).2
    · have he := rank_mono (fun i => (later i).trans (hq i).1)
      omega
    · have he := rank_mono (fun i => (hr i).2.trans ((earlier i).trans (here i).1))
      have hstrict := rank_progress q move moves
      omega
  · intro cap
    exact ⟨box, available, here, fun i => ⟨(here i).1.trans (by simp [advance]), cap i⟩⟩

theorem face_no_pruning {k : ℕ} (cuts : List (Grid k)) (q r : Grid k) (i j : Fin k)
    (inside : edgeBox cuts q r) :
    pairFace cuts i j (q i) (q j) ∧ pairFace cuts i j (r i) (r j) := by
  obtain ⟨box, member, hq, hr⟩ := inside
  exact ⟨⟨box, member, (hq i).1, (hq i).2, (hq j).1, (hq j).2⟩,
    ⟨box, member, (hr i).1, (hr i).2, (hr j).1, (hr j).2⟩⟩

private theorem lastMask_cons {k : ℕ} (v incoming : Mask k) (rest : Path k) :
    (v :: rest).getLast?.getD incoming = rest.getLast?.getD v := by
  cases rest with
  | nil => rfl
  | cons u tail =>
    simp only [List.getLast?_cons_cons]
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp : u::tail ≠ [])]
    rfl

theorem score_preserves_boundary_mask {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k)
    (incoming : Mask k) (left right : Path k) :
    scoreFrom m q incoming (left ++ right) =
      scoreFrom m q incoming left +
        scoreFrom m (endsAt q left) (left.getLast?.getD incoming) right := by
  induction left generalizing q incoming with
  | nil => simp [scoreFrom, endsAt]
  | cons v rest ih =>
    simp only [List.cons_append, scoreFrom, ih, lastMask_cons, endsAt, List.foldl_cons,
      Nat.add_assoc]

theorem prefix_cost_le {α : Type*} {k : ℕ} (m : Model α k) (path : Path k) (i : ℕ) :
    score m (path.take i) ≤ score m path := by
  conv_rhs => rw [← List.take_append_drop i path]
  unfold score
  rw [score_preserves_boundary_mask]
  exact Nat.le_add_right _ _

theorem cross_cut_example :
    validPath (lengths cutExample) (firstSide ++ lastSide) ∧
    visitsAll [pairCut] (firstSide ++ lastSide) ∧
    score cutExample (firstSide ++ lastSide) = 7 ∧
    score cutExample firstSide + scoreFrom cutExample pairCut (fun _ => true) lastSide = 12 := by
  constructor
  · constructor
    · funext i
      fin_cases i <;> decide
    · intro move hm
      simp [firstSide, lastSide] at hm
      rcases hm with rfl | rfl | rfl
      all_goals exact ⟨0, rfl⟩
  constructor
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    have hp : advance (advance (fun _ => 0) (fun _ => true)) (fun i : Fin 2 => i.val == 0) = pairCut := by
      funext i
      fin_cases i <;> decide
    simp [firstSide, lastSide, vertices, hp]
  · decide

private theorem edge_endpoints {A : Type*} (items : List A) (p : A × A)
    (hp : p ∈ boxPairs items) : p.1 ∈ items ∧ p.2 ∈ items := by
  induction items with
  | nil => simp [boxPairs] at hp
  | cons x tail ih =>
    cases tail with
    | nil => simp [boxPairs] at hp
    | cons y ys =>
      rw [boxPairs_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih hp).1, List.mem_cons_of_mem _ (ih hp).2⟩

private theorem lower_cut {k : ℕ} (head : Grid k) (tail : List (Grid k)) (c : Grid k)
    (hc : c ∈ head::tail) (monotone : ∀ b ∈ boxPairs (head::tail), ∀ i, b.1 i ≤ b.2 i) :
    ∀ i, head i ≤ c i := by
  induction tail generalizing head with
  | nil =>
    simp at hc
    subst c
    exact fun _ => le_rfl
  | cons second rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact fun _ => le_rfl
    · intro i
      have hstep := monotone (head,second) (by simp [boxPairs_cons_cons]) i
      exact hstep.trans (ih second hc (fun b hb => monotone b (by simp [boxPairs_cons_cons, hb])) i)

private theorem upper_cut {k : ℕ} (head : Grid k) (tail : List (Grid k)) (c last : Grid k)
    (hc : c ∈ head::tail) (hlast : (head::tail).getLast? = some last)
    (monotone : ∀ b ∈ boxPairs (head::tail), ∀ i, b.1 i ≤ b.2 i) :
    ∀ i, c i ≤ last i := by
  induction tail generalizing head c with
  | nil =>
    simp at hc hlast
    subst c
    subst last
    exact fun _ => le_rfl
  | cons second rest ih =>
    have ht : (second::rest).getLast? = some last := by simpa using hlast
    have hm (b : Grid k × Grid k) (hb : b ∈ boxPairs (second::rest)) :
        ∀ i, b.1 i ≤ b.2 i := monotone b (by simp [boxPairs_cons_cons, hb])
    rcases List.mem_cons.mp hc with rfl | hc
    · intro i
      exact (monotone (c,second) (by simp [boxPairs_cons_cons]) i).trans
        (ih second second (List.mem_cons_self ..) ht hm i)
    · exact ih second c hc ht hm

private theorem cut_side {k : ℕ} (cuts : List (Grid k)) (box : Grid k × Grid k) (c : Grid k)
    (hc : c ∈ cuts) (hb : box ∈ boxPairs cuts)
    (monotone : ∀ b ∈ boxPairs cuts, ∀ i, b.1 i ≤ b.2 i) :
    (∀ i, c i ≤ box.1 i) ∨ (∀ i, box.2 i ≤ c i) := by
  induction cuts with
  | nil => simp at hc
  | cons x tail ih =>
    cases tail with
    | nil => simp [boxPairs] at hb
    | cons y ys =>
      have htail (b : Grid k × Grid k) (hb : b ∈ boxPairs (y::ys)) :
          ∀ i, b.1 i ≤ b.2 i := monotone b (by simp [boxPairs_cons_cons, hb])
      rw [boxPairs_cons_cons, List.mem_cons] at hb
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl (lower_of_later_box c (y::ys) monotone box
          (by simpa [boxPairs_cons_cons] using List.mem_cons.mpr hb))
      · rcases hb with rfl | hb
        · exact Or.inr (lower_cut y ys c hc htail)
        · exact ih hc hb htail

private theorem vertex_first {k : ℕ} (q : Grid k) (p : Path k) : q ∈ vertices q p := by
  cases p <;> simp [vertices]

private theorem vertex_last_opt {k : ℕ} (q : Grid k) (p : Path k) :
    (vertices q p).getLast? = some (endsAt q p) := by
  induction p generalizing q with
  | nil => rfl
  | cons m p ih =>
    have hne : vertices (advance q m) p ≠ [] :=
      List.ne_nil_of_mem (vertex_first _ _)
    change ([q] ++ vertices (advance q m) p).getLast? = some (endsAt (advance q m) p)
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact ih (advance q m)

private theorem vertex_first_opt {k : ℕ} (q : Grid k) (p : Path k) :
    (vertices q p).head? = some q := by
  cases p <;> rfl

private theorem vertex_steps {k : ℕ} (q : Grid k) (p : Path k) (box : Grid k × Grid k)
    (h : box ∈ boxPairs (vertices q p)) :
    ∃ m ∈ p, box.2 = advance box.1 m := by
  induction p generalizing q with
  | nil => simp [vertices, boxPairs] at h
  | cons m p ih =>
    cases p with
    | nil =>
      simp [vertices, boxPairs] at h
      subst box
      exact ⟨m, List.mem_cons_self .., rfl⟩
    | cons u rest =>
      rw [vertices, vertices, boxPairs_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨m, List.mem_cons_self .., rfl⟩
      · obtain ⟨a, ha, he⟩ := ih (advance q m) h
        exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

private theorem monotone_vertices {k : ℕ} (q : Grid k) (p : Path k) (box : Grid k × Grid k)
    (h : box ∈ boxPairs (vertices q p)) :
    ∀ i, box.1 i ≤ box.2 i := by
  obtain ⟨m, _, h⟩ := vertex_steps q p box h
  simp [h, advance]

private theorem coords_from_ranks {k : ℕ} (q : Grid k) (p : Path k) (a b : Grid k)
    (ha : a ∈ vertices q p) (hb : b ∈ vertices q p)
    (hRank : gridRank a ≤ gridRank b) :
    ∀ i, a i ≤ b i := by
  induction p generalizing q with
  | nil =>
    simp [vertices] at ha hb
    simp [ha, hb]
  | cons m p ih =>
    simp only [vertices, List.mem_cons] at ha hb
    have lower (c : Grid k) (hc : c ∈ q :: vertices (advance q m) p) :
        ∀ i, q i ≤ c i :=
      lower_cut q (vertices (advance q m) p) c hc (monotone_vertices q (m::p))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · subst a
      subst b
      exact fun _ => le_rfl
    · subst a
      exact lower b (List.mem_cons_of_mem _ hb)
    · subst b
      have hl := lower a (List.mem_cons_of_mem _ ha)
      intro i
      by_contra! bad
      have hlt : gridRank q < gridRank a := Finset.sum_lt_sum (fun j _ => hl j)
        ⟨i, Finset.mem_univ _, bad⟩
      omega
    · exact ih (advance q m) ha hb

private theorem path_rank_side {k : ℕ} (q : Grid k) (p : Path k) (box : Grid k × Grid k)
    (hb : box ∈ boxPairs (vertices q p)) (c : Grid k) (hc : c ∈ vertices q p) :
    gridRank c ≤ gridRank box.1 ∨ gridRank box.2 ≤ gridRank c := by
  induction p generalizing q with
  | nil => simp [vertices, boxPairs] at hb
  | cons m p ih =>
    simp only [vertices, List.mem_cons] at hc
    cases p with
    | nil =>
      simp [vertices, boxPairs] at hb
      subst box
      rcases hc with rfl | hc
      · exact Or.inl le_rfl
      · simp [vertices] at hc
        exact Or.inr (hc ▸ le_rfl)
    | cons u rest =>
      rw [vertices, vertices, boxPairs_cons_cons, List.mem_cons] at hb
      rcases hb with rfl | hb
      · rcases hc with rfl | hc
        · exact Or.inl le_rfl
        · exact Or.inr (rank_mono (lower_cut (advance q m)
            (vertices (advance (advance q m) u) rest) c hc
            (monotone_vertices (advance q m) (u::rest))))
      · rcases hc with hc | hc
        · subst c
          have hm := (edge_endpoints _ _ hb).1
          exact Or.inl (rank_mono (lower_cut q (vertices (advance q m) (u::rest)) box.1
            (List.mem_cons_of_mem _ hm) (monotone_vertices q (m::u::rest))))
        · exact ih (advance q m) hb hc

private theorem straddle {A : Type*} (rank : A → ℕ) (head : A) (tail : List A)
    (last : A) (hlast : (head::tail).getLast? = some last) (t : ℕ)
    (lo : rank head ≤ t) (hi : t < rank last) :
    ∃ box ∈ boxPairs (head::tail), rank box.1 ≤ t ∧ t < rank box.2 := by
  induction tail generalizing head with
  | nil =>
    simp at hlast
    subst last
    omega
  | cons mid rest ih =>
    by_cases hm : t < rank mid
    · exact ⟨(head,mid), by simp [boxPairs_cons_cons], lo, hm⟩
    · have ht : (mid::rest).getLast? = some last := by simpa using hlast
      obtain ⟨b, hb, hleft, hright⟩ := ih mid ht (Nat.le_of_not_gt hm)
      exact ⟨b, by simp [boxPairs_cons_cons, hb], hleft, hright⟩

theorem path_cut_equivalence {k : ℕ} (n : Grid k) (cuts : List (Grid k))
    (ordered : chain n cuts) (path : Path k) (complete : validPath n path) :
    visitsAll cuts path ↔ usesBoxEdges cuts path := by
  cases cuts with
  | nil => simp [chain] at ordered
  | cons start tail =>
    have start_eq : start = (fun _ => 0) := by simpa [chain] using ordered.1
    subst start
    let z : Grid k := fun _ => 0
    have hlast := ordered.2.1
    have hcutmono (b : Grid k × Grid k) (hb : b ∈ boxPairs (z::tail)) :
        ∀ i, b.1 i ≤ b.2 i := (ordered.2.2 b hb).1
    have hvlast : (vertices z path).getLast? = some n := by
      rw [vertex_last_opt, complete.1]
    constructor
    · intro visits edge he
      obtain ⟨move, hm, hs⟩ := vertex_steps z path edge he
      have hstrict := rank_progress edge.1 move (complete.2 move hm)
      rw [← hs] at hstrict
      obtain ⟨hq, hr⟩ := edge_endpoints _ _ he
      have split : z :: (vertices z path).drop 1 = vertices z path := by cases path <;> rfl
      have hupper := upper_cut z ((vertices z path).drop 1) edge.2 n
        (by rwa [split]) (by rwa [split])
        (fun b hb => monotone_vertices z path b (by rwa [split] at hb))
      have hrN := rank_mono hupper
      obtain ⟨b, hb, hlow, hupp⟩ :=
        straddle gridRank z tail n hlast (gridRank edge.1) (rank_mono fun _ => Nat.zero_le _) (by omega)
      obtain ⟨hleft, hright⟩ := edge_endpoints _ _ hb
      have hcap := (path_rank_side z path edge he b.2 (visits b.2 hright)).resolve_left (by omega)
      exact ⟨b, hb,
        fun i => ⟨coords_from_ranks z path b.1 edge.1 (visits b.1 hleft) hq hlow i,
          coords_from_ranks z path edge.1 b.2 hq (visits b.2 hright) hupp.le i⟩,
        fun i => ⟨coords_from_ranks z path b.1 edge.2 (visits b.1 hleft) hr (hlow.trans hstrict.le) i,
          coords_from_ranks z path edge.2 b.2 hr (visits b.2 hright) hcap i⟩⟩
    · intro edges c hc
      have upper := upper_cut z tail c n hc hlast hcutmono
      by_cases h : gridRank c < gridRank n
      · have expand : z :: (vertices z path).drop 1 = vertices z path := by cases path <;> rfl
        obtain ⟨edge, he, hq, hr⟩ := straddle gridRank z ((vertices z path).drop 1) n
          (by rwa [expand]) (gridRank c) (rank_mono fun _ => Nat.zero_le _) h
        rw [expand] at he
        obtain ⟨b, hb, hs, ht⟩ := edges edge he
        rcases cut_side (z::tail) b c hc hb hcutmono with lo | hi
        · have hh (i : Fin k) : c i ≤ edge.1 i := (lo i).trans (hs i).1
          have heq : edge.1 = c := by
            funext i
            apply le_antisymm _ (hh i)
            by_contra! counter
            have hlt : gridRank c < gridRank edge.1 := Finset.sum_lt_sum (fun j _ => hh j)
              ⟨i, Finset.mem_univ _, counter⟩
            omega
          exact heq ▸ (edge_endpoints _ _ he).1
        · have hle := rank_mono (fun i => (ht i).2.trans (hi i))
          omega
      · have heq : c = n := by
          funext i
          apply le_antisymm (upper i)
          by_contra! counter
          have hlt : gridRank c < gridRank n := Finset.sum_lt_sum (fun j _ => upper j)
            ⟨i, Finset.mem_univ _, counter⟩
          omega
        subst c
        rw [← complete.1]
        exact List.mem_of_getLast? (vertex_last_opt z path)

theorem nonnegative_incumbent_is_safe {α : Type*} {k : ℕ} (m : Model α k)
    (cuts : List (Grid k)) (ordered : chain (lengths m) cuts) (limit value : ℕ)
    (incumbent : Path k) (feasible : validPath (lengths m) incumbent)
    (cutsMet : visitsAll cuts incumbent) (bounds : score m incumbent ≤ limit) :
    best (score m) (fun path => validPath (lengths m) path ∧ visitsAll cuts path) value ↔
      best (score m) (fun path => validPath (lengths m) path ∧ usesBoxEdges cuts path ∧
        ∀ n, score m (path.take n) ≤ limit) value := by
  have forward (p : Path k) (hp : validPath (lengths m) p) (hv : visitsAll cuts p)
      (hs : score m p ≤ limit) :
      validPath (lengths m) p ∧ usesBoxEdges cuts p ∧ ∀ n, score m (p.take n) ≤ limit :=
    ⟨hp, (path_cut_equivalence _ cuts ordered p hp).mp hv, fun n => (prefix_cost_le m p n).trans hs⟩
  constructor
  · rintro ⟨⟨p, ⟨hp, hv⟩, heq⟩, minimum⟩
    have hlim := (minimum incumbent ⟨feasible, cutsMet⟩).trans bounds
    refine ⟨⟨p, forward p hp hv (heq ▸ hlim), heq⟩, ?_⟩
    intro q ⟨hq, hb, _⟩
    exact minimum q ⟨hq, (path_cut_equivalence _ cuts ordered q hq).mpr hb⟩
  · rintro ⟨⟨p, ⟨hp, hb, _⟩, heq⟩, minimum⟩
    have hlim := (minimum incumbent (forward incumbent feasible cutsMet bounds)).trans bounds
    refine ⟨⟨p, ⟨hp, (path_cut_equivalence _ cuts ordered p hp).mpr hb⟩, heq⟩, ?_⟩
    intro q ⟨hq, hv⟩
    by_cases hqcost : score m q ≤ limit
    · exact minimum q (forward q hq hv hqcost)
    · omega

private theorem face_cons {k : ℕ} (x y : Grid k) (ys : List (Grid k))
    (i j : Fin k) (a b : ℕ) :
    pairFace (x::y::ys) i j a b ↔
      (x i ≤ a ∧ a ≤ y i ∧ x j ≤ b ∧ b ≤ y j) ∨ pairFace (y::ys) i j a b := by
  constructor
  · rintro ⟨box, hm, hl, hu, hb, ht⟩
    rw [boxPairs_cons_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Or.inl ⟨hl, hu, hb, ht⟩
    · exact Or.inr ⟨box, hm, hl, hu, hb, ht⟩
  · rintro (h | ⟨box, hm, hl, hu, hb, ht⟩)
    · exact ⟨(x,y), by simp [boxPairs_cons_cons], h⟩
    · exact ⟨box, by simp [boxPairs_cons_cons, hm], hl, hu, hb, ht⟩

private theorem projected_interval {k : ℕ} (head : Grid k) (tail : List (Grid k))
    (last : Grid k) (hLast : (head::tail).getLast? = some last)
    (monotone : ∀ b ∈ boxPairs (head::tail), ∀ i, b.1 i ≤ b.2 i)
    (nontrivial : (boxPairs (head::tail)).length > 0)
    (i j : Fin k) (a : ℕ) (lower : head i ≤ a) (upper : a ≤ last i) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ ∀ b, pairFace (head::tail) i j a b ↔ lo ≤ b ∧ b ≤ hi := by
  induction tail generalizing head with
  | nil => simp [boxPairs] at nontrivial
  | cons mid rest ih =>
    have hstep (h : Fin k) : head h ≤ mid h :=
      monotone (head,mid) (by simp [boxPairs_cons_cons]) h
    cases rest with
    | nil =>
      simp at hLast
      subst last
      refine ⟨head j, mid j, hstep j, fun b => ?_⟩
      rw [face_cons]
      simp [lower, upper, pairFace, boxPairs]
    | cons second rest =>
      have hl : (mid::second::rest).getLast? = some last := by simpa using hLast
      have hm (b : Grid k × Grid k) (hb : b ∈ boxPairs (mid::second::rest)) :
          ∀ h, b.1 h ≤ b.2 h := monotone b (by
          rw [boxPairs_cons_cons]
          exact List.mem_cons_of_mem _ hb)
      have hmany : (boxPairs (mid::second::rest)).length > 0 := by simp [boxPairs_cons_cons]
      by_cases hbefore : a < mid i
      · refine ⟨head j, mid j, hstep j, fun b => ?_⟩
        rw [face_cons]
        have hnone : ¬ pairFace (mid::second::rest) i j a b := by
          rintro ⟨next, hn, hlo, _, _, _⟩
          have hbound := lower_of_later_box mid (second::rest) hm next hn i
          omega
        simp [lower, hbefore.le, hnone]
      · have hmid : mid i ≤ a := Nat.le_of_not_gt hbefore
        obtain ⟨lo, hi, hRange, hface⟩ := ih mid hl hm hmany hmid
        by_cases hafter : mid i < a
        · exact ⟨lo, hi, hRange, fun b => by rw [face_cons, hface b]; simp [hafter.not_ge]⟩
        · have heq : a = mid i := by omega
          subst a
          have hmidface : pairFace (mid::second::rest) i j (mid i) (mid j) :=
            ⟨(mid,second), by simp [boxPairs_cons_cons], le_rfl,
              hm (mid,second) (by simp [boxPairs_cons_cons]) i, le_rfl, hm (mid,second) (by simp [boxPairs_cons_cons]) j⟩
          have hlower : mid j ≤ lo := by
            obtain ⟨b, hb, _, _, hj, _⟩ := (hface lo).mpr ⟨le_rfl, hRange⟩
            exact (lower_of_later_box mid (second::rest) hm b hb j).trans hj
          have he : lo = mid j := le_antisymm ((hface (mid j)).mp hmidface).1 hlower
          subst lo
          have hHeadJ := hstep j
          refine ⟨head j, hi, hHeadJ.trans hRange, fun b => ?_⟩
          rw [face_cons, hface]
          simp only [hstep i, le_refl, true_and]
          omega

theorem face_row_interval {k : ℕ} (n : Grid k) (cuts : List (Grid k)) (ordered : chain n cuts)
    (boxes : (boxPairs cuts).length > 0) (i j : Fin k) (a : ℕ) (within : a ≤ n i) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ ∀ b, pairFace cuts i j a b ↔ lo ≤ b ∧ b ≤ hi := by
  cases cuts with
  | nil => simp [boxPairs] at boxes
  | cons head tail =>
    have hhead : head = (fun _ => 0) := by simpa using ordered.1
    exact projected_interval head tail n ordered.2.1 (fun b hb => (ordered.2.2 b hb).1)
      boxes i j a (by simp [hhead]) within

end SlicedMSAChallenge
