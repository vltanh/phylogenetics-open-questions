module

public import SparseHomoplasy.Origins

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


lemma change_on_path (H : History n s) (i : Fin s) (b : Bool)
    {ls : List (Fin n)} (h : NormalPath N x ls)
    (start : H.bit i x = b) (finish : H.bit i (endpoint x ls) = !b) :
    ∃ a ∈ pathArcs x ls, a ∈ N.arcs ∧ (parents N a.2).card = 1 ∧
      H.bit i a.1 = b ∧ H.bit i a.2 = !b := by
  induction ls generalizing x with
  | nil =>
    change H.bit i x = !b at finish
    rw [start] at finish
    cases b <;> contradiction
  | cons y ls ih =>
    have hh : (parents N y).card = 1 ∧ ∀ z ∈ ls, (parents N z).card = 1 := by
      simpa using h.2
    by_cases by' : H.bit i y = b
    · obtain ⟨a, ha, r⟩ := ih (x := y) ⟨h.1.2, hh.2⟩ by' finish
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩
    refine ⟨(x, y), List.mem_cons_self, h.1.1, hh.1, start, ?_⟩
    change H.bit i y = !b
    cases b <;> simp_all

lemma disjoint_bound {p : ↥(normalChildren N x) → List (Fin n)} (fan : Fan N x p)
    (I : Finset ↥(normalChildren N x)) (E : Finset (Fin n × Fin n))
    (hit : ∀ c ∈ I, ∃ a ∈ pathArcs x (c.val :: p c), a ∈ E) : I.card ≤ E.card := by
  have h (c : ↥I) : ∃ a ∈ pathArcs x (c.val.val :: p c.val), a ∈ E := hit _ c.property
  choose f hf he using h
  rw [← card_attach (s := I)]
  refine card_le_card_of_injOn f (fun c _ => he c) ?_
  intro c _ d _ eq
  apply Subtype.ext
  by_contra ne
  exact fan.2 _ _ ne (hf c) (eq.symm ▸ hf d)

lemma gain_bound {g l : ℕ} (sp : SparseAt N H i g l) :
    (AuditGains N H i).card ≤ g + 1 := by
  let A := AuditGains N H i
  have small : (A.filter fun a => ¬ H.origin i ≠ some a.2).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨p, x⟩ hp ⟨q, y⟩ hq
    obtain ⟨hp, op⟩ := mem_filter.mp hp
    obtain ⟨hq, oq⟩ := mem_filter.mp hq
    have eq : x = y := Option.some.inj ((not_not.mp op).symm.trans (not_not.mp oq))
    subst y
    obtain ⟨a, nx, _⟩ := mem_filter.mp hp
    have b := (mem_filter.mp hq).1
    rw [normal_parent nx a b]
  have e := card_filter_add_card_filter_not (s := A) (fun a => H.origin i ≠ some a.2)
  exact e ▸ Nat.add_le_add sp.2.2.1 small

lemma fan_hit (c : ↥(normalChildren N x))
    (l : List (Fin n)) (h : NormalPath N c.val l) (a : Fin n × Fin n)
    (ha : a ∈ pathArcs x (c.val :: l)) : Line N c.val a.2 := by
  rcases List.mem_cons.mp ha with rfl|h'
  · exact .refl
  exact (line_to_arc h h').1

namespace Proof

/-- Lemma `lem:budget`. Each clean character respects every nonnegative sparse budget. -/
theorem clean_sparse {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s)
    (g l : ℕ) (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (cl : Clean N H i) : SparseAt N H i g l := by
  refine ⟨cl.1, ?_, ?_, ?_, cl.2.2.2⟩
  · intro v o
    refine ⟨cl.2.1 _ o, ?_⟩
    intro _ p hp
    apply Bool.eq_false_iff.mpr
    intro b
    obtain ⟨q, oq, r⟩ := origin_above ac src cl b
    rw [Option.some.inj (oq.symm.trans o)] at r
    exact no_return ac (mem_parents.mp hp) r
  · suffices h : (AuditGains N H i).filter (fun a => H.origin i ≠ some a.2) = ∅ by simp [h]
    apply eq_empty_of_forall_notMem
    rintro ⟨p, v⟩ hh
    obtain ⟨ha, ne⟩ := mem_filter.mp hh
    obtain ⟨a, n, bp, bv⟩ := mem_filter.mp ha
    have := ((cl.2.2.1 p v a n).mp bv).resolve_right ne
    exact Bool.false_ne_true (bp.symm.trans this)
  suffices h : AuditLosses N H i = ∅ by simp [h]
  apply eq_empty_of_forall_notMem
  rintro ⟨p, v⟩ hh
  obtain ⟨a, n, bp, bv⟩ := mem_filter.mp hh
  exact Bool.false_ne_true (bv.symm.trans ((cl.2.2.1 p v a n).mpr (.inl bp)))

/-- Lemma `lem:fan`. Different normal children give disjoint paths to the samples. -/
theorem normal_child_fan {m n : ℕ} (N : Network m n) (v : Fin n)
    (acyclic : Acyclic N) (normal : HasNormalWitnesses N) :
    ∃ paths : ↥(normalChildren N v) → List (Fin n), Fan N v paths := by
  have witness (c : ↥(normalChildren N v)) := normal c.val
  choose p hp he using witness
  refine ⟨p, ?_, ?_⟩
  · intro c
    have h := mem_children.mp c.property
    exact ⟨⟨⟨h.1, (hp c).1⟩, by simpa using And.intro h.2 (hp c).2⟩, he c⟩
  intro c d ne a hac had
  exact ne (Subtype.ext (line_separate acyclic c.property d.property
    (fan_hit c _ (hp c) a hac) (fan_hit d _ (hp d) a had)))

/-- Theorem `thm:cert`. Opposite endpoints charge distinct changes. -/
theorem certified_states {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (sparse : SparseAt N H i g l) :
    (g + 1 < endpointOnes N H i v p → H.bit i v = true) ∧
    (l < (normalChildren N v).card - endpointOnes N H i v p → H.bit i v = false) := by
  let f (c : ↥(normalChildren N v)) := H.bit i (endpoint c.val (p c))
  let I := univ.filter fun c => f c = true
  let Z := univ.filter fun c => ¬ f c = true
  have sum : I.card + Z.card = (normalChildren N v).card := by
    rw [show I.card + Z.card = (univ : Finset ↥(normalChildren N v)).card from
      card_filter_add_card_filter_not (fun c => f c = true), card_univ, Fintype.card_coe]
  change (g + 1 < I.card → _) ∧ (l < _ - I.card → _)
  constructor
  · intro more
    by_contra no
    have start := Bool.eq_false_iff.mpr no
    apply not_le.mpr more
    refine le_trans (disjoint_bound fan I _ ?_) (gain_bound sparse)
    intro c hc
    obtain ⟨a, ha, har⟩ := change_on_path H i false (fan.1 c).1 start (mem_filter.mp hc).2
    exact ⟨a, ha, mem_filter.mpr har⟩
  intro more
  by_contra no
  have start := Bool.eq_true_of_not_eq_false no
  have big : l < Z.card := by omega
  apply not_le.mpr big
  refine le_trans (disjoint_bound fan Z _ ?_) sparse.2.2.2.1
  intro c hc
  obtain ⟨a, ha, har⟩ := change_on_path H i true (fan.1 c).1 start
    (Bool.eq_false_iff.mpr (mem_filter.mp hc).2)
  exact ⟨a, ha, mem_filter.mpr har⟩

/-- Theorem `thm:fan`. The degree bound makes the certificate exhaustive. -/
theorem full_fan_recovery {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (enough : g + l + 2 ≤ (normalChildren N v).card)
    (sparse : SparseAt N H i g l) :
    (H.bit i v = true ↔ g + 1 < endpointOnes N H i v p) := by
  obtain ⟨one, zero⟩ := certified_states N H i v g l p fan sparse
  refine ⟨?_, one⟩
  intro b
  by_contra le
  have z := zero (by omega)
  simp [b] at z

end Proof

end SparseHomoplasy
