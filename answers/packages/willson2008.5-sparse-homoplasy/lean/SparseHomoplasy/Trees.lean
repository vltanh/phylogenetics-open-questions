module

public import SparseHomoplasy.Recovery

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


def copies (H : History n s) (e : ℕ) : History n (s * e) :=
  ⟨fun i => H.bit (finProdFinEquiv.symm i).1, fun i => H.origin (finProdFinEquiv.symm i).1⟩

def blocks (S : Finset (Fin s)) (e : ℕ) :=
  (univ : Finset (Fin (s * e))).filter fun i => (finProdFinEquiv.symm i).1 ∈ S

lemma card_blocks (S : Finset (Fin s)) (e : ℕ) :
    (blocks S e).card = S.card * e := by
  have eq : blocks S e = (S ×ˢ (univ : Finset (Fin e))).image finProdFinEquiv := by
    ext i
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [blocks, mem_filter, Equiv.symm_apply_apply]
    simp [finProdFinEquiv.injective.eq_iff]
  rw [eq, card_image_of_injective _ finProdFinEquiv.injective, card_product]
  simp

lemma copies_markers {S : Finset (Fin s)} (e : ℕ) (w : Witnesses N H S 1) :
    Witnesses N (copies H e) (blocks S e) e := by
  constructor
  · intro v hn
    have eq : OriginSites (copies H e) (blocks S e) v = blocks (OriginSites H S v) e := by
      ext i
      simp [OriginSites, blocks, copies]
    rw [eq, card_blocks]
    simpa using Nat.mul_le_mul_right e (w.1 _ hn)
  intro p v hh hp
  have eq : ParentalLossSites (copies H e) (blocks S e) p v =
      blocks (ParentalLossSites H S p v) e := by
    ext i
    simp [ParentalLossSites, blocks, copies]
  rw [eq, card_blocks]
  simpa using Nat.mul_le_mul_right e (w.2 _ _ hh hp)

namespace Trees

def tree (under : Bool) : Network 6 7 where
  rootName := 0
  name := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  arcs := insert (if under then (6, 5) else (0, 5))
    {(0, 6), (6, 1), (6, 2), (6, 3), (6, 4)}

def time (x : Fin 7) : ℕ := if x = 0 then 0 else if x = 6 then 1 else 2

def data : History 7 7 where
  origin i := some (if i < 5 then i + 1 else 6)
  bit i x := if i < 5 then x == i + 1
    else (x != 0 && (i == 6 || x != 5))

def safe (b : Bool) : Finset (Fin 7) := univ.erase (if b then 5 else 6)

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

lemma clock (b : Bool) : Clock (tree b) time := by
  cases b <;> constructor <;> decide +kernel

lemma fork (b : Bool) :
    ∀ v ∉ (tree b).samples, 4 ≤ (normalChildren (tree b) v).card := by
  cases b <;> decide +kernel

lemma clean (b : Bool) : ∀ i ∈ safe b, Clean (tree b) data i := by
  unfold Clean
  cases b <;> decide +kernel

lemma sparse (b : Bool) : ∀ i, SparseAt (tree b) data i 1 1 := by
  unfold SparseAt
  cases b <;> decide +kernel

lemma markers (b : Bool) : Witnesses (tree b) data (safe b) 1 := by
  unfold Witnesses
  cases b <;> decide +kernel

lemma few (b : Bool) (e : ℕ) : (univ \ blocks (safe b) e).card = e := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_blocks]
  have size : (safe b).card = 6 := by cases b <;> decide
  rw [size]
  omega

lemma ne : ¬ ∃ f : Fin 7 ≃ Fin 7, ArcIso (tree false) (tree true) f := by
  rintro ⟨f, iso⟩
  have h := (iso.2.2 (tree false).root ((tree false).name 5)).mp (by decide)
  rw [iso.1, iso.2.1] at h
  exact (by decide : ((tree true).root, (tree true).name 5) ∉ (tree true).arcs) h

end Trees

namespace Proof

/-- Theorem `thm:trees`. Realize topology ambiguity with a level assignment. -/
theorem tree_ambiguity (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, (∃ t r, Clock N t ∧ Clock M r) ∧ ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        s = 7 * e ∧ 0 < s ∧
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  refine ⟨Trees.tree false, Trees.tree true, ⟨_, _, Trees.clock _, Trees.clock _⟩,
    Trees.ne, Trees.fork _, Trees.fork _, 7 * e, copies Trees.data e, copies Trees.data e,
    blocks (Trees.safe false) e, blocks (Trees.safe true) e, rfl, by omega, fun _ => rfl, ?_, ?_, ?_,
    Trees.few _ _, Trees.few _ _, copies_markers _ (Trees.markers _), copies_markers _ (Trees.markers _)⟩
  · exact fun _ hi => Trees.clean false _ (mem_filter.mp hi).2
  · exact fun _ hi => Trees.clean true _ (mem_filter.mp hi).2
  exact fun i => ⟨Trees.sparse false (finProdFinEquiv.symm i).1,
    Trees.sparse true (finProdFinEquiv.symm i).1⟩

/-- Theorem `thm:top-sharp`. One fewer clean marker per family can leave two labelled trees. -/
theorem sharp_witness_topology (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  obtain ⟨N, M, _, ne, f, g, s, H, J, S, T, _, _, rest⟩ := tree_ambiguity e positive
  exact ⟨N, M, ne, f, g, s, H, J, S, T, rest⟩

end Proof

end SparseHomoplasy
