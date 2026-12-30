module

public import SparseHomoplasy.Star

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Star

variable {d : ℕ}

def labels (d : ℕ) : History (d + 2) (d + 1) where
  origin i := some i.succ
  bit i x := decide (x = i.succ ∨ i.succ = tip d ∧ x ≠ 0)

lemma label_clean (d : ℕ) (i : Fin (d + 1)) : Clean (star d) (labels d) i := by
  refine ⟨?_, ?_, ?_, fun x hh => (no_hybrid x hh).elim⟩
  · change (labels d).bit i 0 = false
    simp [labels, (Fin.succ_ne_zero i).symm]
  · intro x h
    have e : i.succ = x := Option.some.inj h
    simp [labels, e]
  intro p v a _
  rcases edge.mp a with ⟨rfl, rfl⟩|⟨rfl, hv⟩
  · simp [labels, tip_ne, (Fin.succ_ne_zero i).symm]
    exact Eq.symm
  obtain ⟨ne, _⟩ := leaf.mp hv
  simp [labels, ne, tip_ne]
  grind

lemma labels_witness (d : ℕ) : Witnesses (star d) (labels d) univ 1 := by
  refine ⟨?_, fun _ v hh => (no_hybrid v hh).elim⟩
  intro v n
  induction v using Fin.cases with
  | zero => rw [root_card] at n; contradiction
  | succ i => exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

end Star

def prepend (H : History n 1) (K : History n s) : History n (s + 1) where
  origin := Fin.cases (H.origin 0) K.origin
  bit := Fin.cases (H.bit 0) K.bit

@[simp] lemma first (H : History n 1) (K : History n s) (x : Fin n) :
    (prepend H K).bit 0 x = H.bit 0 x := rfl

lemma rest (H : History n 1) (K : History n s) (i : Fin s) (x : Fin n) :
    (prepend H K).bit i.succ x = K.bit i x := by simp [prepend]

lemma preceded_clean (H : History n 1) (K : History n s) (c : ∀ i, Clean N K i) :
    ∀ i ∈ (univ : Finset (Fin (s + 1))).erase 0, Clean N (prepend H K) i := by
  intro i hi
  induction i using Fin.cases with
  | zero => simp at hi
  | succ i => simpa [Clean, prepend] using c i

lemma preceded_markers (H : History n 1) (K : History n s)
    (h : Witnesses N K univ e) : Witnesses N (prepend H K) (univ.erase 0) e := by
  have move (A : Finset (Fin s)) (B : Finset (Fin (s + 1)))
      (sub : ∀ i ∈ A, i.succ ∈ B) : A.card ≤ B.card :=
    card_le_card_of_injOn Fin.succ (fun x hx => sub _ hx) (Fin.succ_injective _).injOn
  constructor
  · intro v norm
    refine le_trans (h.1 _ norm) (move _ _ ?_)
    intro i hi
    refine mem_filter.mpr ⟨by simp, ?_⟩
    simpa [prepend] using (mem_filter.mp hi).2
  intro p v hh hp
  refine le_trans (h.2 _ _ hh hp) (move _ _ ?_)
  intro i hi
  refine mem_filter.mpr ⟨by simp, ?_⟩
  simpa [prepend] using (mem_filter.mp hi).2

namespace Proof

/-- Theorem `thm:alignment`. Arbitrarily many clean markers can accompany the ambiguous column. -/
theorem sharp_alignment {g l : ℕ} (pos : 1 ≤ g + l) (k : ℕ) :
    ∃ (N : Network (g + l + 2) (g + l + 3)) (v : Fin (g + l + 3)) (t : Fin (g + l + 3) → ℕ),
      Clock N t ∧ Branching N ∧ v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v) ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ (s : ℕ) (H J : History (g + l + 3) (s + 1)),
        (∀ i, Observation N H i = Observation N J i) ∧
        (∀ i ∈ univ.erase 0, Clean N H i ∧ Clean N J i ∧ H.bit i = J.bit i) ∧
        Witnesses N H (univ.erase 0) k ∧ Witnesses N J (univ.erase 0) k ∧
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ H.bit 0 v = false ∧ J.bit 0 v = true := by
  let d := g + l + 1
  let K := copies (Star.labels d) k
  have c (i : Fin ((d + 1) * k)) : Clean (Star.star d) K i :=
    Star.label_clean d (finProdFinEquiv.symm i).1
  have w : Witnesses (Star.star d) K univ k := by
    have eq : blocks (univ : Finset (Fin (d + 1))) k = univ := by ext i; simp [blocks]
    exact eq ▸ copies_markers k (Star.labels_witness d)
  refine ⟨Star.star d, Star.tip d, Star.level d, Star.clock d, Star.split (by unfold d; omega),
    fun h => Star.hidden.mp h rfl, Star.degree d, rfl, (d + 1) * k,
    prepend (Star.variant g l false) K, prepend (Star.variant g l true) K, ?_, ?_,
    preceded_markers _ K w, preceded_markers _ K w, ?_, ?_, Star.bit_tip _, Star.bit_tip _⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact Star.agree g l
    | succ i => funext x; simp [Observation, rest]
  · intro i hi
    refine ⟨preceded_clean _ K c _ hi, preceded_clean _ K c _ hi, ?_⟩
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i => funext x; simp [rest]
  · exact Star.sparse g l false
  exact Star.sparse g l true

/-- Theorem `thm:sharp`. A one-site restriction at one branch below the guarantee. -/
theorem sharp_fan {g l : ℕ} (pos : 1 ≤ g + l) :
    ∃ N : Network (g + l + 2) (g + l + 3), ∃ v : Fin (g + l + 3),
      v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v)
        ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ H J : History (g + l + 3) 1,
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ Observation N H 0 = Observation N J 0 ∧
        H.bit 0 v = false ∧ J.bit 0 v = true := by
  obtain ⟨N, v, _, _, _, hid, deg, arcs, s, H, J, same, _, _, _, h, j, x, y⟩ :=
    sharp_alignment pos 0
  exact ⟨N, v, hid, deg, arcs, ⟨fun _ => H.bit 0, fun _ => H.origin 0⟩,
    ⟨fun _ => J.bit 0, fun _ => J.origin 0⟩, h, j, same 0, x, y⟩

end Proof

end SparseHomoplasy
