module

public import SparseHomoplasy.Paths

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


lemma reach_antisymm (ac : Acyclic N) (a : Reach N x y) (b : Reach N y x) : x = y := by
  obtain h|⟨z, e, r⟩ := a.cases_head
  · exact h
  exact (no_return ac e (r.trans b)).elim

lemma origin_above (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (h : Clean N H i) (yes : H.bit i x = true) :
    ∃ p, H.origin i = some p ∧ Reach N p x := by
  classical
  let anc (x : Fin n) := univ.filter fun z => Reach N z x
  have less {x y} (a : (x, y) ∈ N.arcs) : (anc x).card < (anc y).card := by
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.tail a⟩, ?_⟩
    intro sub
    have hy : y ∈ anc y := mem_filter.mpr ⟨mem_univ _, .refl⟩
    exact no_return ac a (mem_filter.mp (sub hy)).2
  induction x using (measure (fun x => (anc x).card)).wf.induction with
  | h x ih =>
    by_cases o : H.origin i = some x
    · exact ⟨x, o, .refl⟩
    have prev : ∃ p, (p, x) ∈ N.arcs ∧ H.bit i p = true := by
      by_cases z : (parents N x).card = 0
      · rw [(src _).mp z, h.1] at yes
        contradiction
      obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
      have a := mem_parents.mp hp
      rcases parent_cases a with n|b
      · exact ⟨p, a, ((h.2.2.1 p x a n).mp yes).resolve_right o⟩
      obtain ⟨q, hq, bq⟩ := ((h.2.2.2 x b).1 yes).resolve_left o
      exact ⟨q, mem_parents.mp hq, bq⟩
    obtain ⟨p, a, bp⟩ := prev
    obtain ⟨q, oq, r⟩ := ih p (less a) bp
    exact ⟨q, oq, r.tail a⟩

lemma origin_reach (c : Clock N t) (h : Clean N H i) (o : H.origin i = some p)
    (b : H.bit i x = true) : Reach N p x := by
  obtain ⟨q, eq, r⟩ := origin_above c.acyclic c.source h b
  rw [Option.some.inj (eq.symm.trans o)] at r
  exact r

lemma origin_child (h : Clean N H i) (o : H.origin i = some p)
    (a : (p, x) ∈ N.arcs) : H.bit i x = true := by
  rcases parent_cases a with n|b
  · exact (h.2.2.1 _ _ a n).mpr (.inl (h.2.1 _ o))
  exact (h.2.2.2 x b).2 _ (mem_parents.mpr a) o

lemma line_pass (h : Clean N H i) (r : Line N x y) (b : H.bit i x = true) :
    H.bit i y = true := by
  induction r with
  | refl => exact b
  | tail _ a ih => exact (h.2.2.1 _ _ a.1 a.2).mpr (.inl ih)

lemma line_back (ac : Acyclic N) (h : Clean N H i) (o : H.origin i = some p)
    (rp : Reach N p x) (r : Line N x y) (b : H.bit i y = true) : H.bit i x = true := by
  induction r with
  | refl => exact b
  | @tail u v r a ih =>
    apply ih
    rcases (h.2.2.1 _ _ a.1 a.2).mp b with b'|o'
    · exact b'
    have eq := Option.some.inj (o'.symm.trans o)
    exact (no_return ac a.1 (eq.symm ▸ (rp.trans (line_reach r)) : Reach N v u)).elim

lemma line_witness (hn : HasNormalWitnesses N) (x : Fin n) :
    ∃ y ∈ N.samples, Line N x y := by
  obtain ⟨ls, h, he⟩ := hn x
  exact ⟨_, he, path_line h⟩

lemma common_upper (ac : Acyclic N)
    (short : ∀ a b d, (a, b) ∈ N.arcs → Reach N a d → Reach N d b → a = d ∨ d = b)
    (a : x ∈ normalChildren N v) (b : (v, y) ∈ N.arcs) (ne : x ≠ y)
    (rx : Line N x p) (ry : Line N y q) (rp : Reach N u p) (rq : Reach N u q) :
    Reach N u v := by
  have ax := mem_children.mp a
  have xy : ¬ Reach N x y := fun e =>
    (short _ _ _ b (.single ax.1) e).elim
      (fun h => no_return ac ax.1 (h ▸ ReflTransGen.refl)) ne
  have yx : ¬ Reach N y x := fun e =>
    (short _ _ _ ax.1 (.single b) e).elim
      (fun h => no_return ac b (h ▸ ReflTransGen.refl)) ne.symm
  have l : Reach N u v ∨ Line N x u := by
    rcases line_cut rx rp with r|⟨r, _⟩
    · rcases via_parent ax.2 ax.1 r with rfl|r'
      · exact .inr .refl
      exact .inl r'
    exact .inr r
  rcases l with r|r
  · exact r
  rcases line_cut ry rq with h|⟨h, _⟩
  · exact (xy ((line_reach r).trans h)).elim
  rcases line_cut r (line_reach h) with e|⟨e, _⟩
  · exact (yx e).elim
  exact (xy (line_reach e)).elim

lemma origin_compare {J : History n s} (ac : Acyclic N)
    (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (short : ∀ a b d, (a, b) ∈ N.arcs → Reach N a d → Reach N d b → a = d ∨ d = b)
    (hn : HasNormalWitnesses N)
    (fork : ∀ x ∉ N.samples, ∃ a ∈ normalChildren N x, ∃ b, (x, b) ∈ N.arcs ∧ a ≠ b)
    (h : Clean N H i) (k : Clean N J j) (same : Observation N H i = Observation N J j)
    (o : H.origin i = some x) : ∃ y, J.origin j = some y ∧ Reach N y x := by
  have get (z : Fin n) (hz : z ∈ N.samples) (b : H.bit i z = true) :
      ∃ y, J.origin j = some y ∧ Reach N y z := by
    obtain ⟨d, rfl⟩ := mem_samples.mp hz
    exact origin_above ac src k ((congrFun same d).symm.trans b)
  by_cases hx : x ∈ N.samples
  · exact get _ hx (h.2.1 _ o)
  obtain ⟨a, ha, b, hb, ne⟩ := fork _ hx
  obtain ⟨p, hp, rp⟩ := line_witness hn a
  obtain ⟨q, hq, rq⟩ := line_witness hn b
  obtain ⟨y, oy, ey⟩ := get _ hp (line_pass h rp (origin_child h o (mem_children.mp ha).1))
  obtain ⟨z, oz, ez⟩ := get _ hq (line_pass h rq (origin_child h o hb))
  rw [Option.some.inj (oz.symm.trans oy)] at ez
  exact ⟨y, oy, common_upper ac short ha hb ne rp rq ey ez⟩

namespace Proof

/-- Theorem `thm:pattern`. Clean observations determine the character and its origin. -/
theorem clean_pattern {m n : ℕ} (N : Network m n)
    (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (short : ∀ a b d, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a d →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) d b → a = d ∨ d = b)
    (hn : HasNormalWitnesses N)
    (fork : ∀ x ∉ N.samples, ∃ a ∈ normalChildren N x, ∃ b, (x, b) ∈ N.arcs ∧ a ≠ b) :
    CleanPatternDetermines N := by
  intro s H J i j h k same
  have oh {x} := origin_compare (x := x) ac src short hn fork h k same
  have oj {x} := origin_compare (x := x) ac src short hn fork k h same.symm
  have orig : H.origin i = J.origin j := by
    cases e : H.origin i with
    | none =>
      cases d : J.origin j with
      | none => rfl
      | some y =>
        obtain ⟨x, o, _⟩ := oj d
        rw [e] at o
        contradiction
    | some x =>
      obtain ⟨y, d, ry⟩ := oh e
      obtain ⟨z, f, rz⟩ := oj d
      rw [Option.some.inj (f.symm.trans e)] at rz
      rw [d, reach_antisymm ac rz ry]
  refine ⟨?_, orig⟩
  funext x
  obtain ⟨v, hv, r⟩ := line_witness hn x
  obtain ⟨a, rfl⟩ := mem_samples.mp hv
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro b
    obtain ⟨p, o, rp⟩ := origin_above ac src h b
    exact line_back ac k (orig.symm.trans o) rp r
      ((congrFun same a).symm.trans (line_pass h r b))
  · intro b
    obtain ⟨p, o, rp⟩ := origin_above ac src k b
    exact line_back ac h (orig.trans o) rp r
      ((congrFun same a).trans (line_pass k r b))

end Proof

end SparseHomoplasy
