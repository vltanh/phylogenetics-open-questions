module

public import AllLevelsAPX.Main
public import AllLevelsAPX.PathDefs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {g : Graph} {B C : Finset ℕ} {u v x y k n : ℕ} {N : Network}

theorem height_mono (path : g.anc u v) : height g u ≤ height g v := by
  apply card_le_card
  intro x hx
  obtain ⟨hx, px⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, px.trans path⟩

theorem height_step (rt : rooted g) (arc : g.rel u v) : height g u < height g v := by
  have hv := (rt.2.2.2.1 _ arc).2
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hx, px⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, px.tail arc⟩
  · intro sub
    have p := (mem_filter.mp (sub (mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩))).2
    exact rt.2.2.2.2.2 _ hv (Relation.TransGen.trans_right p (.single arc))

theorem inside_mem {e : ℕ × ℕ} :
    e ∈ inside g B ↔ e ∈ g.arcs ∧ e.1 ∈ B ∧ e.2 ∈ B := by
  simp [inside]

theorem inside_mono (sub : C ⊆ B) : inside g C ⊆ inside g B := by
  intro a ha
  obtain ⟨h, p, q⟩ := inside_mem.mp ha
  exact inside_mem.mpr ⟨h, sub p, sub q⟩

theorem entering_bound (valid : Valid N n k) (hb : block N.toGraph B)
    (A : Arcs) {p : ℕ} (hp : p ∈ B)
    (entries : ∀ e ∈ A, e ∈ N.arcs ∧ e.2 ∈ B ∧ e.2 ≠ p) :
    A.card + 1 ≤ B.card + k := by
  let g := N.toGraph
  obtain ⟨rt, nd, _, level, _, _, bin⟩ := valid
  have bound (v : ℕ) (hv : v ∈ B) :
      (A.filter (fun e => e.2 = v)).card ≤
        (if v ≠ p then 1 else 0) + (if g.indeg v = 2 then 1 else 0) := by
    by_cases eq : v = p
    · subst v
      have none : A.filter (fun e => e.2 = p) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨h, ep⟩ := mem_filter.mp he
        exact (entries e h).2.2 ep
      simp [none]
    · have small : g.indeg v ≤ 2 := by
        by_cases r : v = g.root
        · rw [r, rt.2.1]
          decide
        rcases bin v (hb.2.1 hv) r with hh | hh
        · exact hh.1.le.trans (by decide : 1 ≤ 2)
        · exact hh.1.le
      have limit : (A.filter (fun e => e.2 = v)).card ≤ g.indeg v := by
        unfold Graph.indeg
        rw [← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter]
        apply card_le_card
        intro e he
        obtain ⟨h, ep⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr (entries _ h).1, beq_iff_eq.mpr ep⟩
      split_ifs <;> omega
  have edge := sum_le_sum bound
  rw [sum_card_fiberwise_eq_card_filter A B Prod.snd,
    filter_true_of_mem (fun e he => (entries e he).2.1), sum_add_distrib,
    sum_boole, sum_boole, Nat.cast_id, Nat.cast_id] at edge
  have one : (B.filter (fun v => v ≠ p)).card + 1 = B.card := by
    have eq : B.filter (· ≠ p) = B.erase p := by ext; simp [and_comm]
    rw [eq]
    exact card_erase_add_one hp
  have high : (B.filter fun v => g.indeg v = 2).card ≤ k := level B hb
  dsimp only [g] at high edge
  omega


theorem first_vertex (rt : rooted g) (hb : block g B) :
    ∃ p ∈ B, ∀ e ∈ inside g B, e ∈ g.arcs ∧ e.2 ∈ B ∧ e.2 ≠ p := by
  obtain ⟨p, hp, low⟩ := B.exists_min_image (height g) (card_pos.mp (by have := hb.1; omega))
  refine ⟨p, hp, ?_⟩
  intro e he
  obtain ⟨a, l, r⟩ := inside_mem.mp he
  refine ⟨a, r, fun eq => ?_⟩
  have step := height_step rt (show g.rel e.1 e.2 from a)
  rw [eq] at step
  exact (low _ l).not_gt step

theorem block_bound (valid : Valid N n k) (hb : block N.toGraph B) :
    (inside N.toGraph B).card + 1 ≤ B.card + k := by
  obtain ⟨_, hp, entries⟩ := first_vertex valid.1 hb
  exact entering_bound valid hb _ hp entries

theorem saturated_parent (valid : Valid N n k) (hb : block N.toGraph B)
    (cap : (inside N.toGraph B).card + 1 = B.card + k)
    (e : (u,v) ∈ inside N.toGraph B) (edge : N.toGraph.rel x v) :
    (x,v) ∈ inside N.toGraph B := by
  obtain ⟨p, hp, entries⟩ := first_vertex valid.1 hb
  by_contra no
  have more := entering_bound valid hb (insert (x,v) (inside N.toGraph B)) hp (by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact ⟨edge, (entries _ e).2⟩
    · exact entries _ h)
  rw [card_insert_of_notMem no, Nat.add_assoc] at more
  omega

theorem edge_frontier (hB : connectedOn g B) (hu : u ∈ B) (hc : u ∈ C)
    (hv : v ∈ B) (hn : v ∉ C) :
    ∃ x ∈ B, x ∈ C ∧ ∃ y ∈ B, y ∉ C ∧ (g.rel x y ∨ g.rel y x) := by
  by_contra no
  apply hn
  have path := hB u hu v hv
  clear hv hn
  induction path with
  | refl => exact hc
  | @tail b c _ step ih =>
    by_contra h
    exact no ⟨b, step.1, ih, c, step.2.1, h, step.2.2⟩

theorem extra_edge (hp : x ∈ C) (hq : y ∉ C) (he : g.rel x y ∨ g.rel y x) :
    ∃ e ∈ inside g (insert y C), e ∉ inside g C ∧
      (e = (x,y) ∨ e = (y,x)) := by
  rcases he with e|e
  · exact ⟨(x,y), inside_mem.mpr ⟨e, mem_insert_of_mem hp, mem_insert_self _ _⟩,
      fun h => hq (inside_mem.mp h).2.2, Or.inl rfl⟩
  · exact ⟨(y,x), inside_mem.mpr ⟨e, mem_insert_self _ _, mem_insert_of_mem hp⟩,
      fun h => hq (inside_mem.mp h).2.1, Or.inr rfl⟩

theorem block_strict {C : Finset ℕ} (hb : block g B) (nonempty : C.Nonempty) (sub : C ⊂ B) :
    (inside g C).card + B.card < (inside g B).card + C.card := by
  obtain ⟨u, hu⟩ := nonempty
  obtain ⟨v, hv, hv'⟩ := exists_of_ssubset sub
  obtain ⟨x, hx, hx', y, hy, hy', he⟩ := edge_frontier hb.2.2.1 (sub.1 hu) hu hv hv'
  obtain ⟨e, em, en, ee⟩ := extra_edge hx' hy' he
  have mono : inside g C ⊆ inside g (insert y C) := inside_mono (subset_insert ..)
  have more : (inside g C).card < (inside g (insert y C)).card :=
    card_lt_card ⟨mono, fun b => en (b em)⟩
  have size := card_insert_of_notMem hy'
  have incl : insert y C ⊆ B := insert_subset hy sub.1
  by_cases eq : insert y C = B
  · have bp : 3 ≤ B.card := hb.1
    have distinct : x ≠ y := fun h => hy' (h ▸ hx')
    have rem : y ∈ B.erase x := mem_erase.mpr ⟨Ne.symm distinct, hy⟩
    have another : (C.erase x).Nonempty := by
      apply card_pos.mp
      have := card_erase_add_one hx'
      rw [eq] at size
      omega
    obtain ⟨w, hw⟩ := another
    have aux : w ∈ B.erase x :=
      mem_erase.mpr ⟨(mem_erase.mp hw).1, sub.1 (mem_erase.mp hw).2⟩
    obtain ⟨z, hz, hz', r, hr, hr', hzr⟩ :=
      edge_frontier (hb.2.2.2 x hx) aux (mem_erase.mp hw).2 rem hy'
    have hreq : r = y := (mem_insert.mp (show r ∈ insert y C by
      rw [eq]; exact (mem_erase.mp hr).2)).resolve_right hr'
    subst r
    obtain ⟨f, fm, fn, ff⟩ := extra_edge hz' hy' hzr
    have ef : e ≠ f := by
      have zx := (mem_erase.mp hz).1
      rcases ee with rfl|rfl <;> rcases ff with rfl|rfl <;> simp only [ne_eq, Prod.mk.injEq] <;> tauto
    have two := card_le_card (show insert e (insert f (inside g C)) ⊆ inside g (insert y C)
      from insert_subset em (insert_subset fm mono))
    rw [card_insert_of_notMem (by simp [ef, en]), card_insert_of_notMem fn, eq] at two
    rw [eq] at size
    omega
  · have lt := block_strict hb (insert_nonempty y C) (Finset.ssubset_iff_subset_ne.mpr ⟨incl, eq⟩)
    omega
termination_by B.card - C.card
decreasing_by
  have : (insert y C).card < B.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl, eq⟩)
  omega

end AllLevelsAPX
