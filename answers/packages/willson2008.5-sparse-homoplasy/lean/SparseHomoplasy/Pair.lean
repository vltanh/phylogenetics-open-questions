module

public import SparseHomoplasy.Stage

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Stage

variable (D : Stage N H t e)

lemma triple (ha : u ∈ D.U) (hu : u ∉ D.A) (a : (u, x) ∈ N.arcs)
    (b : (x, y) ∈ N.arcs) (hh : 2 ≤ (parents N y).card) :
    ∃ v ∈ D.A, ∃ w ∈ D.A, v ≠ x ∧ w ≠ x ∧ v ≠ w ∧ Line N u v ∧ Line N u w := by
  have hid := D.hidden _ ha hu
  have enough := (D.branch u hid.1).2 _ _ a b hh
  have hx := mem_children.mpr ⟨a, (D.clock.hybrid _ _ b hh).2.2.1⟩
  have size : 1 < ((normalChildren N u).erase x).card := by
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨p, hp0, q, hq0, pq⟩ := one_lt_card.mp size
  obtain ⟨px, hp⟩ := mem_erase.mp hp0
  obtain ⟨qx, hq⟩ := mem_erase.mp hq0
  obtain ⟨v, hv, lv⟩ := D.witness (hid.2 _ (mem_children.mp hp).1)
  obtain ⟨w, hw, lw⟩ := D.witness (hid.2 _ (mem_children.mp hq).1)
  refine ⟨v, hv, w, hw, ?_, ?_, ?_, .head (mem_children.mp hp) lv,
    .head (mem_children.mp hq) lw⟩
  · rintro rfl
    exact px (line_separate D.clock.acyclic hp hx lv .refl)
  · rintro rfl
    exact qx (line_separate D.clock.acyclic hq hx lw .refl)
  · rintro rfl
    exact pq (line_separate D.clock.acyclic hp hq lv lw)

lemma signal_pass (hx : x ∈ D.A) (sig : Signal H D.S D.A x p 0)
    (a : (x, y) ∈ N.arcs) (hi : i ∈ PairSites H D.S D.A x p) : H.bit i y = true := by
  obtain ⟨si, bx, _, uniq⟩ := mem_filter.mp hi
  have cl := D.clean i si
  rcases parent_cases a with ny|hh
  · exact (cl.2.2.1 _ _ a ny).mpr (.inl bx)
  have nx := (D.clock.hybrid _ _ a hh).2.2.1
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (parents N x).card)
  have ar := mem_parents.mp hu
  rcases (cl.2.2.1 _ _ ar nx).mp bx with bu|o
  · exfalso
    have ux : u ≠ x := ne_of_apply_ne t (ne_of_lt (D.clock.rise _ _ ar))
    have ua := D.up _ _ ar (D.active hx)
    by_cases h : u ∈ D.A
    · have up := (uniq _ h bu).resolve_left ux
      obtain ⟨j, hj⟩ := card_pos.mp sig.2.2.2
      obtain ⟨sj, bp, no⟩ := mem_filter.mp hj
      rw [← up] at bp
      have := ((D.clean j sj).2.2.1 _ _ ar nx).mpr (.inl bp)
      simp [no] at this
    obtain ⟨v, hv, w, hw, vx, wx, vw, lv, lw⟩ := D.triple ua h ar a hh
    exact vw (((uniq _ hv (line_pass cl lv bu)).resolve_left vx).trans
      ((uniq _ hw (line_pass cl lw bu)).resolve_left wx).symm)
  exact origin_child cl o a

lemma signal_target (hx : x ∈ D.A) (sig : Signal H D.S D.A x p 0)
    (a : (x, y) ∈ N.arcs) (hz : z ∈ D.A) (r : Line N y z) : z = p := by
  obtain ⟨i, hi⟩ := card_pos.mp sig.2.2.1
  have by' := D.signal_pass hx sig a hi
  obtain ⟨si, _, _, uniq⟩ := mem_filter.mp hi
  refine (uniq _ hz (line_pass (D.clean _ si) r by')).resolve_left ?_
  rintro rfl
  exact no_return D.clock.acyclic a (line_reach r)

lemma signal_parent (hx : x ∈ D.U) (leaf : Terminal N D.U x)
    (hh : 2 ≤ (parents N x).card) (sig : Signal H D.S D.A x p 0) :
    (p, x) ∈ N.arcs := by
  obtain ⟨i, hi⟩ := card_pos.mp sig.2.2.1
  obtain ⟨si, bx, bp, uniq⟩ := mem_filter.mp hi
  have cl := D.clean i si
  rcases (cl.2.2.2 _ hh).1 bx with o|⟨u, hu, bu⟩
  · exact (sig.2.1 (D.terminal_bit leaf (D.active sig.1) si o bp)).elim
  have a := mem_parents.mp hu
  have ux : u ≠ x := ne_of_apply_ne t (ne_of_lt (D.clock.rise _ _ a))
  have on (z : Fin n) (hz : z ∈ D.A) (r : Line N u z) : z = p := by
    refine (uniq _ hz (line_pass cl r bu)).resolve_left ?_
    rintro rfl
    rcases r.cases_tail with eq|⟨v, _, h⟩
    · exact ux eq.symm
    have := h.2
    omega
  by_cases h : u ∈ D.A
  · rwa [← on _ h .refl]
  obtain ⟨v, hv, w, hw, vw, lv, lw⟩ := D.two_witnesses (D.up _ _ a hx) h
  exact (vw ((on _ hv lv).trans (on _ hw lw).symm)).elim

lemma test_sound (test : Test H D.S D.A x p q 0)
    (none : ∀ v ∈ D.U, Terminal N D.U v → (parents N v).card ≠ 1) :
    Terminal N D.U x ∧ parents N x = {p, q} := by
  obtain ⟨hx, pq, sp, sq⟩ := test
  have leaf : Terminal N D.U x := by
    intro y hy a
    obtain ⟨z, hz, r⟩ := D.witness hy
    exact pq ((D.signal_target hx sp a hz r).symm.trans (D.signal_target hx sq a hz r))
  have hh : 2 ≤ (parents N x).card := by
    rcases root_or_cases D.clock x with hr|nx|hh
    · obtain ⟨i, hi⟩ := card_pos.mp sp.2.2.1
      obtain ⟨si, bx, _⟩ := mem_filter.mp hi
      rw [hr, (D.clean _ si).1] at bx
      contradiction
    · exact (none _ (D.active hx) leaf nx).elim
    exact hh
  have a := D.signal_parent (D.active hx) leaf hh sp
  have b := D.signal_parent (D.active hx) leaf hh sq
  refine ⟨leaf, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset_iff.mpr ⟨mem_parents.mpr a, singleton_subset_iff.mpr (mem_parents.mpr b)⟩
  rw [(D.clock.hybrid _ _ a hh).1]
  simp [pq]

lemma alone (_leaf : Terminal N D.U x) (hh : 2 ≤ (parents N x).card)
    (a : (p, x) ∈ N.arcs) (maximal : ∀ y ∈ D.U, t y ≤ t x)
    (none : ∀ v ∈ D.U, Terminal N D.U v → (parents N v).card ≠ 1)
    (hy : y ∈ D.U) (b : (p, y) ∈ N.arcs) : y = x := by
  have h := D.clock.hybrid _ _ a hh
  rcases parent_cases b with norm|hh'
  · have ht := D.clock.rise _ _ b
    have := h.2.1
    have l : Terminal N D.U y := by
      intro z hz c
      have := maximal _ hz
      have := D.clock.rise _ _ c
      omega
    exact (none _ hy l norm).elim
  exact h.2.2.2 _ b hh'

lemma signal_exists (hx : x ∈ D.U) (leaf : Terminal N D.U x)
    (hh : 2 ≤ (parents N x).card) (a : (p, x) ∈ N.arcs)
    (only : ∀ y ∈ D.U, (p, y) ∈ N.arcs → y = x) : Signal H D.S D.A x p e := by
  have hp := D.up _ _ a hx
  have h := D.clock.hybrid _ _ a hh
  have ha : p ∈ D.A := by
    by_contra no
    have hidden := D.hidden p hp no
    obtain ⟨v, hv, _⟩ := two_children D.branch hidden.1
    have av := mem_children.mp hv
    rw [only v (hidden.2 v av.1) av.1] at av
    have := av.2
    omega
  refine ⟨ha, ne_of_apply_ne t (ne_of_lt (D.clock.rise _ _ a)), ?_,
    D.losses _ _ hx hh (mem_parents.mpr a)⟩
  refine lt_of_lt_of_le (D.markers _ hp h.2.2.1) (card_le_card ?_)
  intro i hi
  obtain ⟨si, o⟩ := mem_filter.mp hi
  have cl := D.clean _ si
  refine mem_filter.mpr ⟨si, origin_child cl o a, cl.2.1 _ o, ?_⟩
  intro y hy by'
  rcases (origin_reach D.clock cl o by').cases_head with eq|⟨v, av, rv⟩
  · exact .inr eq.symm
  rw [only _ (D.up_path rv (D.active hy)) av] at rv
  exact .inl (D.terminal_reach leaf (D.active hy) rv).symm

lemma test_exists (none : ∀ v ∈ D.U, Terminal N D.U v → (parents N v).card ≠ 1)
    (more : ∃ v ∈ D.U, v ≠ N.root) : ∃ x p q, Test H D.S D.A x p q e := by
  obtain ⟨v, hv, nv⟩ := more
  obtain ⟨x, hx, maxx⟩ := (D.U.erase N.root).exists_max_image t
    (show (D.U.erase N.root).Nonempty from ⟨v, mem_erase.mpr ⟨nv, hv⟩⟩)
  obtain ⟨nx, hx⟩ := mem_erase.mp hx
  have leaf : Terminal N D.U x := by
    intro y hy a
    have ne : y ≠ N.root := fun eq => no_root_edge D.clock _ (eq ▸ a)
    exact (not_lt.mpr (maxx _ (mem_erase.mpr ⟨ne, hy⟩))) (D.clock.rise _ _ a)
  have hh := ((root_or_cases D.clock x).resolve_left nx).resolve_left (none _ hx leaf)
  have ma : ∀ y ∈ D.U, t y ≤ t x := by
    obtain ⟨z, hz, mz⟩ := D.U.exists_min_image t ⟨x, hx⟩
    have hr : z = N.root := by
      by_contra ne
      have h := mt (D.clock.source z).mp ne
      obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have ar := mem_parents.mp ha
      exact (not_lt.mpr (mz _ (D.up _ _ ar hz))) (D.clock.rise _ _ ar)
    intro y hy
    by_cases ny : y = N.root
    · rw [ny, ← hr]
      exact mz _ hx
    exact maxx _ (mem_erase.mpr ⟨ny, hy⟩)
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp hh
  have step (z : Fin n) (a : (z, x) ∈ N.arcs) : Signal H D.S D.A x z e :=
    D.signal_exists hx leaf hh a (fun _ hy b => D.alone leaf hh a ma none hy b)
  exact ⟨x, p, q, D.terminal_active hx leaf, pq, step _ (mem_parents.mp hp),
    step _ (mem_parents.mp hq)⟩

end Stage

end SparseHomoplasy
