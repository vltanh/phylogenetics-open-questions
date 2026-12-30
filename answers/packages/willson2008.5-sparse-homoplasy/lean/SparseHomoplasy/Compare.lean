module

public import SparseHomoplasy.Reduction

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Stage

variable {k : ℕ} {M : Network m k} {J : History k s} {r : Fin k → ℕ}
    {D : Stage N H t e} {E : Stage M J r e} {x' p' q' : Fin k}

def singleRows (A : Finset (Finset (Fin s))) (X : Finset (Fin s)) :=
  X.filter fun i => ∀ Y ∈ A, i ∈ Y → Y = X

def doubleRows (A : Finset (Finset (Fin s))) (X P : Finset (Fin s)) :=
  (X ∩ P).filter fun i => ∀ Y ∈ A, i ∈ Y → Y = X ∨ Y = P

lemma singles (hx : x ∈ D.A) :
    PrivateSites H D.S D.A x = singleRows D.observed (D.row x) := by
  ext i
  simp only [PrivateSites, singleRows, mem_filter, mem_row]
  constructor
  · rintro ⟨si, bx, uniq⟩
    refine ⟨⟨si, bx⟩, ?_⟩
    intro Y hY b
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    exact congrArg D.row (uniq _ hy (D.mem_row.mp b).2)
  · rintro ⟨⟨si, bx⟩, uniq⟩
    exact ⟨si, bx, fun y hy by' => D.distinct (D.active hy) (D.active hx)
      (uniq _ (mem_image_of_mem _ hy) (D.mem_row.mpr ⟨si, by'⟩))⟩

lemma doubles (hx : x ∈ D.A) (hp : p ∈ D.A) :
    PairSites H D.S D.A x p = doubleRows D.observed (D.row x) (D.row p) := by
  ext i
  simp only [PairSites, doubleRows, mem_filter, mem_inter, mem_row]
  constructor
  · rintro ⟨si, bx, bp, uniq⟩
    refine ⟨⟨⟨si, bx⟩, si, bp⟩, ?_⟩
    intro Y hY b
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    exact (uniq _ hy (D.mem_row.mp b).2).imp (congrArg D.row) (congrArg D.row)
  · rintro ⟨⟨⟨si, bx⟩, _, bp⟩, uniq⟩
    refine ⟨si, bx, bp, fun y hy by' => ?_⟩
    exact (uniq _ (mem_image_of_mem _ hy) (D.mem_row.mpr ⟨si, by'⟩)).imp
      (D.distinct (D.active hy) (D.active hx)) (D.distinct (D.active hy) (D.active hp))

lemma loss_row (D : Stage N H t e) (p x : Fin n) :
    ParentalLossSites H D.S p x = D.row p \ D.row x := by
  ext i
  simp only [ParentalLossSites, mem_filter, mem_sdiff, mem_row, ← Bool.not_eq_true]
  tauto

lemma match_signal (eq : D.observed = E.observed) (hx : x ∈ D.A) (hx' : x' ∈ E.A)
    (ex : D.row x = E.row x') (hp' : p' ∈ E.A) (ep : D.row p = E.row p')
    (sg : Signal H D.S D.A x p e) : Signal J E.S E.A x' p' 0 := by
  obtain ⟨hp, px, pair, loss⟩ := sg
  refine ⟨hp', ?_, ?_, ?_⟩
  · rintro rfl
    exact px (D.distinct (D.active hp) (D.active hx) (ep.trans ex.symm))
  · rw [doubles hx hp, eq, ex, ep, ← doubles hx' hp'] at pair
    exact lt_of_le_of_lt (Nat.zero_le _) pair
  rw [D.loss_row p x, ex, ep, ← E.loss_row p' x'] at loss
  exact lt_of_le_of_lt (Nat.zero_le _) loss

lemma match_row (eq : D.observed = E.observed) (hx : x ∈ D.A) :
    ∃ x' ∈ E.A, D.row x = E.row x' := by
  have h : D.row x ∈ D.observed := mem_image_of_mem _ hx
  rw [eq] at h
  obtain ⟨y, hy, r⟩ := mem_image.mp h
  exact ⟨y, hy, r.symm⟩

def Same (D : Stage N H t e) (E : Stage M J r e) :=
  D.nodes = E.nodes ∧ D.edge = E.edge

lemma Same.symm (h : Same D E) : Same E D := ⟨h.1.symm, h.2.symm⟩

lemma match_drop (eq : D.observed = E.observed) (hx : x ∈ D.A) (hx' : x' ∈ E.A)
    (ex : D.row x = E.row x') (lx : Terminal N D.U x) (lx' : Terminal M E.U x')
    (nr : x ≠ N.root) (nr' : x' ≠ M.root) (ins : D.inRows x = E.inRows x')
    (ih : (D.drop hx lx nr).observed = (E.drop hx' lx' nr').observed →
      Same (D.drop hx lx nr) (E.drop hx' lx' nr')) : Same D E := by
  have res := ih (by rw [observed_drop, observed_drop, eq, ex, ins])
  constructor
  · rw [D.nodes_drop hx lx nr, E.nodes_drop hx' lx' nr', res.1, ex]
  funext a b
  apply propext
  rw [D.edge_drop hx lx nr, E.edge_drop hx' lx' nr', res.2, ins, ex]

lemma match_normal (eq : D.observed = E.observed)
    (hx : x ∈ D.U) (lx : Terminal N D.U x) (nx : (parents N x).card = 1)
    (ih : ∀ (F : Stage N H t e) (G : Stage M J r e),
      F.U.card < D.U.card → G.U.card ≤ E.U.card → F.observed = G.observed → Same F G) :
    Same D E := by
  have ax := D.terminal_active hx lx
  obtain ⟨y, ay, ex⟩ := match_row eq ax
  have hy := E.active ay
  have orig : OriginSites H D.S x = PrivateSites J E.S E.A y := by
    rw [← D.private_eq ax lx, singles ax, singles ay, ex, eq]
  have any := D.markers _ hx nx
  rw [orig] at any
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) any)
  obtain ⟨ly, oy⟩ := E.private_sound ay hi
  rw [E.private_eq ay ly] at orig
  have nr : x ≠ N.root := by
    intro h
    rw [(D.clock.source _).mpr h] at nx
    contradiction
  have nr' : y ≠ M.root := by
    intro h
    have cl := E.clean _ (mem_filter.mp hi).1
    have := cl.2.1 _ oy
    rw [h, cl.1] at this
    contradiction
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (parents N x).card)
  have a := mem_parents.mp hp
  have less : (D.drop ax lx nr).U.card < D.U.card := card_erase_lt_of_mem hx
  rcases (root_or_cases E.clock y).resolve_left nr' with ny|hh
  · obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (parents M y).card)
    have b := mem_parents.mp hq
    refine match_drop eq ax ay ex lx ly nr nr' ?_
      (ih _ _ less card_erase_le)
    rw [D.normal_in a nx, E.normal_in b ny, D.normal_row a nx, E.normal_row b ny, ex, orig]
  have roweq : D.row p = (E.strip ly hh).row y := by
    rw [D.normal_row a nx, E.row_strip ly hh, ex, orig]
  have res := ih (D.drop ax lx nr) (E.strip ly hh) less (le_refl _) (by
    rw [D.observed_drop ax lx nr, E.observed_strip ay ly hh, D.normal_in a nx,
      D.normal_row a nx, eq, ex, orig, union_singleton])
  exfalso
  have hpu := D.incoming hx a
  have na : p ∉ D.A := by
    intro pa
    apply E.fresh_strip ay ly hh
    rw [← eq, ← ex, ← roweq, ← D.observed_erase ax]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨(mem_erase.mp hpu).1, pa⟩)
  obtain ⟨v, hv, av⟩ := D.hidden_fork (mem_erase.mp hpu).2 na x
  have h : (D.drop ax lx nr).edge (D.row p) (D.row v) := ⟨p, hpu, v, hv, rfl, rfl, av⟩
  rw [res.2, roweq] at h
  exact E.sink_strip ay ly hh _ h

def NoNormal (D : Stage N H t e) :=
  ∀ v ∈ D.U, Terminal N D.U v → (parents N v).card ≠ 1

lemma match_hybrid (eq : D.observed = E.observed)
    (dn : NoNormal D) (en : NoNormal E) (more : ∃ v ∈ D.U, v ≠ N.root)
    (ih : ∀ (F : Stage N H t e) (G : Stage M J r e),
      F.U.card < D.U.card → G.U.card ≤ E.U.card → F.observed = G.observed → Same F G) :
    Same D E := by
  obtain ⟨x, p, q, hx, pq, sp, sq⟩ := D.test_exists dn more
  obtain ⟨y, hy, ex⟩ := match_row eq hx
  obtain ⟨p', hp', ep⟩ := match_row eq sp.1
  obtain ⟨q', hq', eq'⟩ := match_row eq sq.1
  have tt : Test H D.S D.A x p q 0 :=
    ⟨hx, pq, match_signal rfl hx hx rfl sp.1 rfl sp, match_signal rfl hx hx rfl sq.1 rfl sq⟩
  have tt' : Test J E.S E.A y p' q' 0 := by
    refine ⟨hy, ?_, match_signal eq hx hy ex hp' ep sp, match_signal eq hx hy ex hq' eq' sq⟩
    rintro rfl
    exact pq (D.distinct (D.active sp.1) (D.active sq.1) (ep.trans eq'.symm))
  obtain ⟨lx, px⟩ := D.test_sound tt dn
  obtain ⟨ly, py⟩ := E.test_sound tt' en
  have nx : x ≠ N.root := by
    intro he
    have z := (D.clock.source _).mpr he
    simp [px, pq] at z
  have ny : y ≠ M.root := by
    intro he
    have z := (E.clock.source _).mpr he
    simp [py, tt'.2.1] at z
  refine match_drop eq hx hy ex lx ly nx ny ?_
    (ih _ _ (card_erase_lt_of_mem (D.active hx)) card_erase_le)
  simp [inRows, px, py, ep, eq']

lemma trivial_stage (h : ¬ ∃ v ∈ D.U, v ≠ N.root) :
    D.nodes = {∅} ∧ D.edge = (fun _ _ => False) := by
  have only : ∀ v ∈ D.U, v = N.root := by simpa using h
  have he : D.U = {N.root} := eq_singleton_iff_unique_mem.mpr ⟨D.active D.root, only⟩
  constructor
  · simp [nodes, he]
  funext a b
  simp [edge, he, no_root_edge D.clock]

lemma compare_by_size (l : ℕ)
    (D : Stage N H t e) (E : Stage M J r e) (size : D.U.card + E.U.card ≤ l)
    (eq : D.observed = E.observed) : Same D E := by
  induction l using Nat.strong_induction_on generalizing D E with
  | ind l ih =>
    have fwd (F : Stage N H t e) (G : Stage M J r e) (f : F.U.card < D.U.card)
        (g : G.U.card ≤ E.U.card) : F.observed = G.observed → Same F G :=
      ih (F.U.card + G.U.card) (by omega) F G le_rfl
    have bwd (G : Stage M J r e) (F : Stage N H t e) (g : G.U.card < E.U.card)
        (f : F.U.card ≤ D.U.card) (d : G.observed = F.observed) : Same G F :=
      (ih (F.U.card + G.U.card) (by omega) F G le_rfl d.symm).symm
    by_cases dn : NoNormal D
    · by_cases en : NoNormal E
      · by_cases md : ∃ v ∈ D.U, v ≠ N.root
        · exact match_hybrid eq dn en md fwd
        by_cases me : ∃ v ∈ E.U, v ≠ M.root
        · exact (match_hybrid eq.symm en dn me bwd).symm
        have a := trivial_stage md
        have b := trivial_stage me
        exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
      unfold NoNormal at en
      push Not at en
      obtain ⟨y, hy, ly, ny⟩ := en
      exact (match_normal eq.symm hy ly ny bwd).symm
    unfold NoNormal at dn
    push Not at dn
    obtain ⟨x, hx, lx, nx⟩ := dn
    exact match_normal eq hx lx nx fwd

end Stage

end SparseHomoplasy
