module

public import SparseHomoplasy.Robust

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Proof

/-- Lemma `lem:size`. Each normal child belongs to just one parental family. -/
theorem size_bound {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (b : Branching N) : n + 1 ≤ 2 * m := by
  let U := univ \ N.samples
  have samples : N.samples.card = m := by
    simp [Network.samples, card_image_of_injective _ N.name.injective]
  have size : U.card = n - m := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _), samples]
    simp
  have dis : (↑U : Set (Fin n)).PairwiseDisjoint (normalChildren N) := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro x ha hb
    exact ne (normal_parent (mem_children.mp ha).2 (mem_children.mp ha).1 (mem_children.mp hb).1)
  have sub : U.biUnion (normalChildren N) ⊆ univ.erase N.root := by
    intro x hx
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hx
    have a := (mem_children.mp hp).1
    exact mem_erase.mpr ⟨fun eq => no_root_edge c _ (eq ▸ a), mem_univ _⟩
  have le := card_le_card sub
  rw [card_biUnion dis, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at le
  have sum : (∑ _ ∈ U, 2) ≤ ∑ u ∈ U, (normalChildren N u).card :=
    sum_le_sum fun u hu => (b _ (mem_sdiff.mp hu).2).1
  rw [sum_const, smul_eq_mul, size] at sum
  have := N.root.isLt
  omega

/-- Lemma `lem:pair`. A successful test has precisely the two large pair supports. -/
theorem pair_unique {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (none : ∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e)
    (x p q : Fin n) (test : Test K P D.A x p q e) :
    ∀ y ∈ D.A, y ≠ x → e < (PairSites K P D.A x y).card → y = p ∨ y = q := by
  intro y hy ne pair
  obtain ⟨leaf, eq⟩ := ((robust_step D P K sub few agree).2 none).2 x p q test
  have hh : 2 ≤ (parents N x).card := by simp [eq, test.2.1]
  obtain ⟨i, si, bx, by', only⟩ := big_filter few _ pair
  have cl := D.clean _ si
  rcases (cl.2.2.2 _ hh).1 ((agree _ si _ test.1).symm.trans bx) with o|⟨z, hz, bz⟩
  · exact (ne (D.terminal_bit leaf (D.active hy) si o ((agree _ si _ hy).symm.trans by'))).elim
  have zx : z ≠ x := ne_of_apply_ne t (ne_of_lt (D.clock.rise _ _ (mem_parents.mp hz)))
  rw [eq] at hz
  have either : z = p ∨ z = q := by simpa using hz
  have az : z ∈ D.A := either.elim (fun h => h.symm ▸ test.2.2.1.1)
    (fun h => h.symm ▸ test.2.2.2.1)
  have zy := (only _ az ((agree _ si _ az).trans bz)).resolve_left zx
  exact zy ▸ either

end Proof

end SparseHomoplasy
