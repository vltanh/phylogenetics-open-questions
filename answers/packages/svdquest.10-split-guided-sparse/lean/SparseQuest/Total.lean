module
public import SparseQuest.Resolution

@[expose] public noncomputable section
namespace SparseQuest

private lemma threeCover {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    {T : Finset (Split α)} (inV : r ∈ V) (binary : BinarySystem V r T) {q : Finset α}
    (sub : q ⊆ V) (four : q.card = 4) (outside : r ∉ q)
    (unresolved : ¬ ∃ u : Resolution α, Displays T (q, u)) (x : α) (hx : x ∈ q) :
    ∃ A ∈ T, x ∈ A ∩ q ∧ (A ∩ q).card = 3 := by
  let p := insert r (q.erase x)
  have pv : p ⊆ V := Finset.insert_subset inV ((Finset.erase_subset x q).trans sub)
  have pc : p.card = 4 := by
    have hr : r ∉ q.erase x := fun h => outside (Finset.mem_erase.mp h).2
    rw [Finset.card_insert_of_notMem hr, Finset.card_erase_add_one hx, four]
  obtain ⟨u, A, hA, forced⟩ :=
    anchoredResolution V r T binary p pv pc (Finset.mem_insert_self _ _)
  have pair : (A ∩ p).card = 2 := by
    change restrictSplit A p = some u at forced
    unfold restrictSplit at forced
    split at forced
    · exact ‹(A ∩ p).card = 2 ∧ (p \ A).card = 2›.1
    · contradiction
  unfold p at pair
  rw [Finset.inter_insert_of_notMem (binary.1 A hA).2.1, Finset.inter_erase] at pair
  have mem : x ∈ A ∩ q := by
    by_contra notmem
    rw [Finset.erase_eq_of_notMem notmem] at pair
    have size := Finset.card_inter_add_card_sdiff q A
    rw [Finset.inter_comm] at size
    exact unresolved ⟨{A ∩ q, q \ A}, A, hA,
      ite_eq_left ⟨pair, show (q \ A).card = 2 by omega⟩⟩
  exact ⟨A, hA, mem, by rw [← Finset.card_erase_add_one mem, pair]⟩

theorem totalResolution {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T : Finset (Split α)) (inV : r ∈ V) (binary : BinarySystem V r T) (q : Finset α)
    (sub : q ⊆ V) (four : q.card = 4) : ∃ u : Resolution α, Displays T (q, u) := by
  by_cases anchor : r ∈ q
  · exact anchoredResolution V r T binary q sub four anchor
  by_contra unresolved
  have cover := threeCover inV binary sub four anchor unresolved
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < q.card by omega)
  obtain ⟨A, hA, _, asize⟩ := cover x hx
  obtain ⟨y, hy, out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (A ∩ q).card < q.card by omega)
  obtain ⟨B, hB, mem, bsize⟩ := cover y hy
  have bdiff : ¬ B ⊆ A := fun h => out ((Finset.inter_subset_inter_right h) mem)
  have adiff : ¬ A ⊆ B := by
    intro h
    have eq : A ∩ q = B ∩ q :=
      Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right h) (by omega)
    exact out (eq.symm ▸ mem)
  have bound : (A ∩ q ∪ B ∩ q).card ≤ q.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have total := Finset.card_union_add_card_inter (A ∩ q) (B ∩ q)
  have positive : 0 < ((A ∩ q) ∩ (B ∩ q)).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp positive
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hz
  exact binary.2.1 A hA B hB ⟨Finset.sdiff_nonempty.mpr adiff, Finset.sdiff_nonempty.mpr bdiff,
    z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩⟩

end SparseQuest
