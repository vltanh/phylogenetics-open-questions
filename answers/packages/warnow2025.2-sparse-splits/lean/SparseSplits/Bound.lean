module
public import SparseSplits.Graph
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma count_family {q k r : ℕ} (S : Fin r → Finset (Fin q)) (A : Finset (Fin q))
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (outside : ∀ i, Disjoint (S i) A) (size : ∀ i, k ≤ (S i).card) :
    k * r + A.card ≤ q := by
  have h : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := by
    intro i _ j _ hne
    exact sep i j hne
  have d : Disjoint (univ.biUnion S) A := by
    refine disjoint_left.mpr ?_
    intro v hv ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (outside i) hi ha
  calc
    k * r + A.card = (∑ _ : Fin r, k) + A.card := by simp [Nat.mul_comm]
    _ ≤ (∑ i : Fin r, (S i).card) + A.card :=
      Nat.add_le_add_right (sum_le_sum fun i _ => size i) _
    _ = (univ.biUnion S ∪ A).card := by rw [card_union_of_disjoint d, card_biUnion h]
    _ ≤ q := by simpa using card_le_univ (univ.biUnion S ∪ A)

theorem count_bound {n r g : ℕ} (N : Graph n r) (h : N.Valid g) :
    r < n ∧ (max 3 g - 2) * r ≤ n - 1 ∧ (0 < g → (g - 2) * r ≤ n - 2) := by
  choose S cyc mem uniq free using h.gall
  have sep (i j : Fin r) (hne : i ≠ j) : Disjoint (S i) (S j) := by
    apply h.separate _ _ (cyc i) (cyc j)
    intro eq
    exact hne (uniq j i (eq ▸ mem i))
  let A := univ.map N.leaf
  have ac : A.card = n := by simp [A]
  have outside (i : Fin r) : Disjoint (S i) A := by
    refine disjoint_left.mpr ?_
    intro v hv ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp ha
    exact free i j hv
  have size (i : Fin r) : max 3 g ≤ (S i).card := by
    apply max_le _ ((h.length _ (cyc i)).trans (card_le_card (erase_subset _ _)))
    obtain ⟨k, f, hk, eq, _⟩ := cyc i
    rwa [← eq, card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
  have bound := count_family S A sep outside size
  rw [ac] at bound
  have room := N.root.isLt
  have low := Nat.mul_le_mul_right r (le_max_left 3 g)
  refine ⟨by omega, by rw [Nat.sub_mul]; omega, ?_⟩
  intro _
  have nr : N.root ∉ A := by
    intro ha
    obtain ⟨i, _, eq⟩ := mem_map.mp ha
    have hl := (h.shape.2.2.1 i).1
    rw [eq, h.shape.1] at hl
    contradiction
  have sep' (i j : Fin r) (hne : i ≠ j) :
      Disjoint ((S i).erase N.root) ((S j).erase N.root) :=
    (sep i j hne).mono (erase_subset _ _) (erase_subset _ _)
  have outside' (i : Fin r) : Disjoint ((S i).erase N.root) (insert N.root A) := by
    refine disjoint_left.mpr ?_
    intro v hv ha
    obtain ⟨hne, hi⟩ := mem_erase.mp hv
    exact disjoint_left.mp (outside i) hi ((mem_insert.mp ha).resolve_left hne)
  have strong := count_family (fun i => (S i).erase N.root) (insert N.root A)
    sep' outside' (fun i => h.length _ (cyc i))
  rw [card_insert_of_notMem nr, ac] at strong
  rw [Nat.sub_mul]
  omega

end SparseSplits
