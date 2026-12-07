module

public import WeightedOrchardMu.Defs

public section

open scoped BigOperators

namespace WeightedOrchardMu

private theorem paths_from_sink (g : Graph) (b r k : ℕ) (hsink : successors g b = ∅) :
    paths g k b r = if b = r then 1 else 0 := by
  cases k <;> simp [paths, hsink]

theorem terminal_reticulation_weight (g : Graph) (b q : ℕ)
    (hg : valid g) (hb : b ∈ g.taxa) (hq : parents g b = {q})
    (degree : 2 ≤ indegree g q) :
    R g q = 1 ∧ W g q = indegree g q - 1 := by
  have hq_parent : q ∈ parents g b := by simp [hq]
  obtain ⟨hqv, hqb⟩ := Finset.mem_filter.mp hq_parent
  have hbv := hg.2.2.1 hb
  obtain ⟨root, _, hroot, hsingle | ⟨hrootTaxa, _, hother⟩⟩ := hg.2.2.2
  · obtain ⟨hvertices, htaxa, harcs⟩ := hsingle
    simp [harcs] at hqb
  have hqr : q ≠ root := by
    intro he
    rw [he, hroot] at degree
    omega
  have hbr : b ≠ root := fun h => hrootTaxa (h ▸ hb)
  have hbdegree : indegree g b = 1 ∧ outdegree g b = 0 := by
    rcases hother b hbv hbr with ⟨_, hbin, hbout⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
    · exact ⟨hbin, hbout⟩
    · exact False.elim (hnot hb)
    · exact False.elim (hnot hb)
  have hqout : outdegree g q = 1 := by
    rcases hother q hqv hqr with ⟨_, hqin, _⟩ | ⟨_, hqin, _⟩ | ⟨_, _, hqout⟩
    · omega
    · omega
    · exact hqout
  have hsink : successors g b = ∅ := Finset.card_eq_zero.mp hbdegree.2
  have hqbSucc : b ∈ successors g q := Finset.mem_filter.mpr ⟨hbv, hqb⟩
  have hsucc : successors g q = {b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hqbSucc)
    simp [outdegree] at hqout
    simp [hqout]
  have hqret : q ∈ reticulations g := Finset.mem_filter.mpr ⟨hqv, degree⟩
  have hpath (r : ℕ) (hr : r ∈ reticulations g) (k : ℕ) :
      paths g k q r = if q = r then 1 else 0 := by
    have hbr' : b ≠ r := by
      intro he
      have hrDegree := (Finset.mem_filter.mp hr).2
      rw [← he, hbdegree.1] at hrDegree
      omega
    cases k <;> simp [paths, hsucc, paths_from_sink, hsink, hbr']
  constructor
  · unfold R pathMultiplicity
    calc
      _ = ∑ r ∈ reticulations g, (if q = r then 1 else 0) :=
        Finset.sum_congr rfl fun r hr => hpath r hr _
      _ = 1 := by simp [hqret]
  · unfold W pathMultiplicity
    calc
      _ = ∑ r ∈ reticulations g, (if q = r then indegree g r - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hpath r hr]
        split <;> simp
      _ = indegree g q - 1 := by simp [hqret]

theorem retained_endpoint_weight_loss (d A B : ℕ)
    (hd : 3 ≤ d) (hpaths : A ≤ B) :
    (d - 1) * B - (d - 2) * (B - A) = (d - 2) * A + B := by
  have hsplit : A + (B - A) = B := Nat.add_sub_of_le hpaths
  have hd' : d - 1 = (d - 2) + 1 := by omega
  have hsum :
      (d - 1) * B = ((d - 2) * A + B) + (d - 2) * (B - A) := by
    calc
      _ = (d - 2) * B + B := by rw [hd', add_mul, one_mul]
      _ = (d - 2) * (A + (B - A)) + B := by rw [hsplit]
      _ = _ := by ring
  omega

end WeightedOrchardMu
