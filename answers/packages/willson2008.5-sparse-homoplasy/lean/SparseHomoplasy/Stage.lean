module

public import SparseHomoplasy.Origins

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


lemma two_children (b : Branching N) (h : x ∉ N.samples) :
    ∃ y ∈ normalChildren N x, ∃ z ∈ normalChildren N x, y ≠ z :=
  one_lt_card.mp (b x h).1

lemma to_active (c : Clock N t) (B : Finset (Fin n))
    (A : Finset (Fin n))
    (step : ∀ x ∈ B, x ∉ A → ∃ y ∈ B, y ∈ normalChildren N x)
    (hx : x ∈ B) : ∃ z ∈ A, Line N x z := by
  classical
  let D := B.filter fun y => Line N x y
  obtain ⟨v, hv, ma⟩ := D.exists_max_image t
    (show D.Nonempty from ⟨x, mem_filter.mpr ⟨hx, .refl⟩⟩)
  obtain ⟨vb, lv⟩ := mem_filter.mp hv
  refine ⟨v, ?_, lv⟩
  by_contra nv
  obtain ⟨y, yb, hy⟩ := step v vb nv
  have a := mem_children.mp hy
  exact (not_lt.mpr (ma y (mem_filter.mpr ⟨yb, lv.tail a⟩))) (c.rise _ _ a.1)

lemma base_witness (c : Clock N t) (b : Branching N) : HasNormalWitnesses N := by
  intro x
  have step (v : Fin n) (_ : v ∈ univ) (nv : v ∉ N.samples) :
      ∃ y ∈ (univ : Finset (Fin n)), y ∈ normalChildren N v := by
    obtain ⟨y, hy, _⟩ := two_children b nv
    exact ⟨y, mem_univ _, hy⟩
  obtain ⟨y, hy, r⟩ := to_active c univ N.samples step (mem_univ x)
  obtain ⟨ls, p, he⟩ := line_path r
  exact ⟨ls, p, he.symm ▸ hy⟩

namespace Stage

variable (D : Stage N H t e)

lemma up_path (r : Reach N x y) (hy : y ∈ D.U) : x ∈ D.U := by
  induction r with
  | refl => exact hy
  | tail _ a ih => exact ih (D.up _ _ a hy)

lemma forced (hx : x ∈ D.U) (a : (x, y) ∈ N.arcs) (hy : y ∉ D.U) : x ∈ D.A :=
  by_contradiction fun h => hy ((D.hidden _ hx h).2 _ a)

lemma witness (hx : x ∈ D.U) : ∃ z ∈ D.A, Line N x z := by
  refine to_active D.clock D.U D.A ?_ hx
  intro v hv nv
  have hid := D.hidden v hv nv
  obtain ⟨y, hy, _⟩ := two_children D.branch hid.1
  exact ⟨y, hid.2 _ (mem_children.mp hy).1, hy⟩

lemma two_witnesses (hx : x ∈ D.U) (nx : x ∉ D.A) :
    ∃ u ∈ D.A, ∃ v ∈ D.A, u ≠ v ∧ Line N x u ∧ Line N x v := by
  have hid := D.hidden x hx nx
  obtain ⟨a, ha, b, hb, ne⟩ := two_children D.branch hid.1
  obtain ⟨u, hu, ru⟩ := D.witness (hid.2 _ (mem_children.mp ha).1)
  obtain ⟨v, hv, rv⟩ := D.witness (hid.2 _ (mem_children.mp hb).1)
  refine ⟨u, hu, v, hv, ?_, .head (mem_children.mp ha) ru, .head (mem_children.mp hb) rv⟩
  rintro rfl
  exact ne (line_separate D.clock.acyclic ha hb ru rv)

lemma terminal_active (hx : x ∈ D.U) (leaf : Terminal N D.U x) : x ∈ D.A := by
  by_contra nx
  have hid := D.hidden x hx nx
  obtain ⟨a, ha, _⟩ := two_children D.branch hid.1
  have ar := (mem_children.mp ha).1
  exact leaf _ (hid.2 _ ar) ar

lemma terminal_reach (leaf : Terminal N D.U x) (hy : y ∈ D.U) (r : Reach N x y) : x = y := by
  rcases r.cases_head with h|⟨z, a, r'⟩
  · exact h
  exact (leaf _ (D.up_path r' hy) a).elim

lemma terminal_bit (leaf : Terminal N D.U x) (hy : y ∈ D.U) (hi : i ∈ D.S)
    (o : H.origin i = some x) (b : H.bit i y = true) : y = x :=
  (D.terminal_reach leaf hy (origin_reach D.clock (D.clean i hi) o b)).symm

lemma private_sound (hx : x ∈ D.A) (h : i ∈ PrivateSites H D.S D.A x) :
    Terminal N D.U x ∧ H.origin i = some x := by
  obtain ⟨hi, bx, one⟩ := mem_filter.mp h
  have cl := D.clean i hi
  obtain ⟨p, o, r⟩ := origin_above D.clock.acyclic D.clock.source cl bx
  have hp := D.up_path r (D.active hx)
  have px : p = x := by
    by_cases hh : p ∈ D.A
    · exact one _ hh (cl.2.1 _ o)
    obtain ⟨u, hu, v, hv, ne, ru, rv⟩ := D.two_witnesses hp hh
    exact (ne ((one _ hu (line_pass cl ru (cl.2.1 _ o))).trans
      (one _ hv (line_pass cl rv (cl.2.1 _ o))).symm)).elim
  subst p
  refine ⟨?_, o⟩
  intro y hy a
  obtain ⟨z, hz, rz⟩ := D.witness hy
  rw [one _ hz (line_pass cl rz (origin_child cl o a))] at rz
  exact no_return D.clock.acyclic a (line_reach rz)

lemma private_eq (hx : x ∈ D.A) (leaf : Terminal N D.U x) :
    PrivateSites H D.S D.A x = OriginSites H D.S x := by
  ext i
  constructor
  · intro h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, (D.private_sound hx h).2⟩
  · intro h
    obtain ⟨hi, o⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi, (D.clean _ hi).2.1 _ o,
      fun _ hy => D.terminal_bit leaf (D.active hy) hi o⟩

lemma level_gap (hx : x ∈ D.U) (_hy : y ∈ D.U) (ne : x ≠ y) (le : t y ≤ t x)
    (hr : x ≠ N.root) :
    e < (ParentalLossSites H D.S x y).card := by
  have c := D.clock
  have gap (p : Fin n) (hp : p ∈ D.U) (normal : (parents N p).card = 1)
      (pass : ∀ i ∈ D.S, H.origin i = some p → H.bit i x = true)
      (no : ¬ Reach N p y) : e < (ParentalLossSites H D.S x y).card := by
    refine lt_of_lt_of_le (D.markers _ hp normal) (card_le_card ?_)
    intro i hi
    obtain ⟨hi, o⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, pass _ hi o, Bool.eq_false_iff.mpr ?_⟩
    exact fun b => no (origin_reach c (D.clean _ hi) o b)
  rcases (root_or_cases c x).resolve_left hr with norm|hh
  · exact gap x hx norm (fun _ hi o => (D.clean _ hi).2.1 _ o)
      (fun r => (not_lt.mpr le) (time_lt c r ne))
  obtain ⟨p, q, pq, parentsEq⟩ := parents_two c hh
  have ap : (p, x) ∈ N.arcs := mem_parents.mp (by simp [parentsEq])
  have aq : (q, x) ∈ N.arcs := mem_parents.mp (by simp [parentsEq])
  have reach (a : Fin n) (ha : (a, x) ∈ N.arcs) (ng : ¬ e < (ParentalLossSites H D.S x y).card) :
      Reach N a y := by
    by_contra no
    exact ng (gap a (D.up _ _ ha hx) (c.hybrid _ _ ha hh).2.2.1
      (fun _ hi o => origin_child (D.clean _ hi) o ha) no)
  by_contra ng
  have samelevel (a : Fin n) (ha : (a, x) ∈ N.arcs) :
      a = y ∨ (a, y) ∈ N.arcs := by
    obtain eq|⟨z, r, e⟩ := (reach a ha ng).cases_tail
    · exact .inl eq.symm
    have zt := c.rise _ _ e
    have xt := (c.hybrid _ _ ha hh).2.1
    by_cases ez : a = z
    · exact .inr (ez.symm ▸ e)
    have := time_lt c r ez
    omega
  have py : p ≠ y := by
    intro eq
    have lt := time_lt c (reach _ aq ng) (by exact eq ▸ pq.symm)
    have p' := (c.hybrid _ _ ap hh).2.1
    have q' := (c.hybrid _ _ aq hh).2.1
    rw [eq] at p'
    omega
  have qy : q ≠ y := by
    intro eq
    have lt := time_lt c (reach _ ap ng) (by exact eq ▸ pq)
    have p' := (c.hybrid _ _ ap hh).2.1
    have q' := (c.hybrid _ _ aq hh).2.1
    rw [eq] at q'
    omega
  have a := (samelevel _ ap).resolve_left py
  have b := (samelevel _ aq).resolve_left qy
  have hh' : 2 ≤ (parents N y).card :=
    one_lt_card.mpr ⟨p, mem_parents.mpr a, q, mem_parents.mpr b, pq⟩
  exact ne ((c.hybrid _ _ ap hh).2.2.2 _ a hh').symm

lemma gap (hx : x ∈ D.U) (hy : y ∈ D.U) (ne : x ≠ y) :
    e < (ParentalLossSites H D.S x y).card ∨ e < (ParentalLossSites H D.S y x).card := by
  have aux (z : Fin n) (hz : z ∈ D.U) (hr : z ≠ N.root) :
      e < (ParentalLossSites H D.S z N.root).card := by
    have norm : ∃ p ∈ D.U, (parents N p).card = 1 ∧ (p = z ∨ (p, z) ∈ N.arcs) := by
      rcases (root_or_cases D.clock z).resolve_left hr with hn|hh
      · exact ⟨z, hz, hn, .inl rfl⟩
      obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (parents N z).card)
      have a := mem_parents.mp hp
      exact ⟨p, D.up _ _ a hz, (D.clock.hybrid _ _ a hh).2.2.1, .inr a⟩
    obtain ⟨p, hp, hn, a⟩ := norm
    refine lt_of_lt_of_le (D.markers _ hp hn) (card_le_card ?_)
    intro i hi
    obtain ⟨hi, o⟩ := mem_filter.mp hi
    have cl := D.clean i hi
    refine mem_filter.mpr ⟨hi, ?_, cl.1⟩
    rcases a with rfl|a
    · exact cl.2.1 _ o
    exact origin_child cl o a
  by_cases h : x = N.root
  · subst x
    exact .inr (aux _ hy ne.symm)
  by_cases h' : y = N.root
  · subst y
    exact .inl (aux _ hx ne)
  rcases le_total (t x) (t y) with l|l
  · exact .inr (D.level_gap hy hx ne.symm l h')
  exact .inl (D.level_gap hx hy ne l h)

end Stage

end SparseHomoplasy
