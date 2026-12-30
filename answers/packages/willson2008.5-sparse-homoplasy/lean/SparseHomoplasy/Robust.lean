module

public import SparseHomoplasy.Topology

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


lemma big_filter {α : Type} {S P : Finset α} [DecidableEq α]
    (few : (P \ S).card ≤ e)
    (B : α → Prop) [DecidablePred B] (h : e < (P.filter B).card) :
    ∃ i ∈ S, B i := by
  by_contra no
  have sub : P.filter B ⊆ P \ S := by
    intro i hi
    obtain ⟨hp, b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hp, fun hs => no ⟨i, hs, b⟩⟩
  exact (not_lt.mpr ((card_le_card sub).trans few)) h

namespace Stage

variable {D : Stage N H t e} {K : History n s} {P : Finset (Fin s)}

lemma private_transfer (hx : x ∈ D.A) (si : i ∈ D.S)
    (agree : ∀ v ∈ D.A, K.bit i v = H.bit i v) :
    (K.bit i x = true ∧ ∀ y ∈ D.A, K.bit i y = true → y = x) ↔
      i ∈ PrivateSites H D.S D.A x := by
  rw [PrivateSites, mem_filter, and_iff_right si, agree _ hx]
  exact and_congr_right fun _ => by
    apply forall_congr'
    intro y
    by_cases hy : y ∈ D.A <;> simp [hy, agree]

lemma no_normal (sub : D.S ⊆ P)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (none : ∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e) : NoNormal D := by
  intro v hv leaf norm
  have av := D.terminal_active hv leaf
  have big := D.markers _ hv norm
  rw [← D.private_eq av leaf] at big
  refine (not_lt.mpr (none _ av)) (lt_of_lt_of_le big (card_le_card ?_))
  intro i hi
  have si := (mem_filter.mp hi).1
  exact mem_filter.mpr ⟨sub si, (private_transfer av si (agree _ si)).mpr hi⟩

lemma signal_in (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (hx : x ∈ D.A) (sig : Signal K P D.A x p e) : Signal H D.S D.A x p 0 := by
  obtain ⟨hp, ne, pair, loss⟩ := sig
  refine ⟨hp, ne, card_pos.mpr ?_, card_pos.mpr ?_⟩
  · obtain ⟨i, si, bx, bp, on⟩ := big_filter few _ pair
    have a := agree _ si
    exact ⟨i, mem_filter.mpr ⟨si, (a _ hx).symm.trans bx, (a _ hp).symm.trans bp,
      fun y hy b => on _ hy ((a _ hy).trans b)⟩⟩
  obtain ⟨i, si, bp, bx⟩ := big_filter few _ loss
  exact ⟨i, mem_filter.mpr ⟨si, (agree _ si _ hp).symm.trans bp,
    (agree _ si _ hx).symm.trans bx⟩⟩

lemma signal_out (sub : D.S ⊆ P)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (hx : x ∈ D.A) (sig : Signal H D.S D.A x p e) : Signal K P D.A x p e := by
  obtain ⟨hp, ne, pair, loss⟩ := sig
  refine ⟨hp, ne, lt_of_lt_of_le pair (card_le_card ?_), lt_of_lt_of_le loss (card_le_card ?_)⟩
  · intro i hi
    obtain ⟨si, bx, bp, on⟩ := mem_filter.mp hi
    have a := agree _ si
    exact mem_filter.mpr ⟨sub si, (a _ hx).trans bx, (a _ hp).trans bp,
      fun y hy b => on _ hy ((a _ hy).symm.trans b)⟩
  intro i hi
  obtain ⟨si, bp, bx⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨sub si, (agree _ si _ hp).trans bp, (agree _ si _ hx).trans bx⟩

end Stage

namespace Proof

/-- Theorem `thm:step`. Private and pair signals detect valid moves in a noisy panel. -/
theorem robust_step {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v) :
    (∀ x ∈ D.A, e < (PrivateSites K P D.A x).card →
      Terminal N D.U x ∧ PrivateSites K P D.A x ∩ D.S = OriginSites H D.S x) ∧
    ((∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e) →
      ((∃ v ∈ D.U, v ≠ N.root) → ∃ x p q, Test K P D.A x p q e) ∧
      (∀ x p q, Test K P D.A x p q e → Terminal N D.U x ∧ parents N x = {p, q})) := by
  constructor
  · intro x hx big
    obtain ⟨i, si, h⟩ := big_filter few _ big
    have l := (D.private_sound hx ((Stage.private_transfer hx si (agree _ si)).mp h)).1
    refine ⟨l, ?_⟩
    rw [← D.private_eq hx l]
    ext j
    constructor
    · intro hj
      obtain ⟨hp, hs⟩ := mem_inter.mp hj
      exact (Stage.private_transfer hx hs (agree _ hs)).mp (mem_filter.mp hp).2
    intro hj
    have hs := (mem_filter.mp hj).1
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hs,
      (Stage.private_transfer hx hs (agree _ hs)).mpr hj⟩, hs⟩
  intro none
  have nn := Stage.no_normal sub agree none
  constructor
  · intro more
    obtain ⟨x, p, q, hx, pq, sp, sq⟩ := D.test_exists nn more
    exact ⟨x, p, q, hx, pq, Stage.signal_out sub agree hx sp, Stage.signal_out sub agree hx sq⟩
  rintro x p q ⟨hx, pq, sp, sq⟩
  exact D.test_sound ⟨hx, pq, Stage.signal_in few agree hx sp, Stage.signal_in few agree hx sq⟩ nn

/-- Theorem `thm:merge`. Profiles on the retained sites distinguish all live vertices. -/
theorem robust_merge {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (v w : Fin n) (a b : Fin s → Bool)
    (hv : v ∈ D.U) (hw : w ∈ D.U) (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, a i = H.bit i v ∧ b i = H.bit i w) :
    ((P.filter fun i => a i ≠ b i).card ≤ e ↔ v = w) := by
  constructor
  · intro close
    have aux (x y : Fin n) (mismatch : ∀ i ∈ D.S, H.bit i x = true → H.bit i y = false →
        a i ≠ b i) (h : e < (ParentalLossSites H D.S x y).card) : False := by
      refine (not_lt.mpr close) (lt_of_lt_of_le h (card_le_card ?_))
      intro i hi
      obtain ⟨si, bx, by'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub si, mismatch _ si bx by'⟩
    by_contra ne
    rcases D.gap hv hw ne with h|h
    · exact aux v w (fun i si bv bw => by rw [(agree _ si).1, (agree _ si).2, bv, bw]; decide) h
    exact aux w v (fun i si bw bv => by rw [(agree _ si).1, (agree _ si).2, bv, bw]; decide) h
  rintro rfl
  refine le_trans (card_le_card ?_) few
  intro i hi
  obtain ⟨pi, ne⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨pi, fun si => ne ((agree _ si).1.trans (agree _ si).2.symm)⟩

end Proof

end SparseHomoplasy
