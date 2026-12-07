module
public import Prepyramid.Defs

public section
namespace Prepyramid
open Finset

theorem interval_subset_iff {n a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    interval n a b ⊆ interval n c d ↔ c ≤ a ∧ b ≤ d := by
  simp only [Finset.subset_iff, interval, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hu := h (x := (⟨a-1, by omega⟩ : Fin n)) (by simp only [Fin.val_mk]; omega)
    have hv := h (x := (⟨b-1, by omega⟩ : Fin n)) (by simp only [Fin.val_mk]; omega)
    simp at hu hv
    omega
  · rintro ⟨left, right⟩ x ⟨hx, hX⟩
    exact ⟨left.trans hx, hX.trans right⟩

theorem same_endpoint_cover {n a b c d e : ℕ} {f : Family n}
    (ha : 1 ≤ a) (hb : b ≤ n) (strict : a < c) (later : c ≤ d)
    (right : d ≤ e) (inside : e ≤ b) (member : interval n c b ∈ f) :
    ¬ arc f (interval n a b) (interval n d e) ∨ c = d ∧ b = e := by
  by_cases equal : c = d ∧ b = e
  · exact Or.inr equal
  · left
    intro cover
    apply cover.2.2.2
    refine ⟨interval n c b, member, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(interval_subset_iff (by omega) right (inside.trans hb)).mpr ⟨later, inside⟩, ?_⟩
      intro same
      have inverse : interval n c b ⊆ interval n d e := by rw [same]
      have endpoint := (interval_subset_iff (by omega) (by omega) hb).mp inverse
      exact equal ⟨by omega, by omega⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(interval_subset_iff (by omega) (by omega) hb).mpr ⟨by omega, le_rfl⟩, ?_⟩
      intro same
      have inverse : interval n a b ⊆ interval n c b := by rw [same]
      have endpoint := (interval_subset_iff ha (by omega) hb).mp inverse
      omega

theorem five_has_obstruction : obstruction five := by
  unfold obstruction
  constructor
  · exact Finset.Subset.rfl
  · decide

theorem five_obstruction_arcs (edge : Cluster 5 × Cluster 5)
    (member : edge ∈ obstructionArcs) : arc five edge.1 edge.2 := by
  simp only [obstructionArcs, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold arc <;> decide

theorem six_contains_biclique : biclique six 3 3 := by
  let left : Family 6 := {interval 6 1 4, interval 6 2 5, interval 6 3 6}
  let right : Family 6 := {Finset.univ, {2}, {3}}
  refine ⟨left, right, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a ha b hb
    simp only [left, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [right, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      unfold adj arc <;> decide

private theorem full_interval (n : ℕ) : interval n 1 n = Finset.univ := by
  ext x
  simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨by omega, x.isLt⟩

private theorem singleton_interval {n : ℕ} (x : Fin n) :
    interval n (x.val + 1) (x.val + 1) = {x} := by
  ext y
  simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem all_bicliques (p q n : ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hn : 2 * p + q - 3 ≤ n) : ∃ f : Family n, ordered f ∧ biclique f p q := by
  let offset := p + q - 3
  let wide (i : Fin p) : Cluster n := interval n (i.val + 1) (i.val + 1 + offset)
  let left : Family n := Finset.univ.image wide
  let single (j : Fin (q-1)) : Fin n := ⟨p + j.val - 1, by omega⟩
  let common : Family n := Finset.univ.image (fun j => {single j})
  let right := insert Finset.univ common
  let f := base n ∪ left
  have nPos : 0 < n := by omega
  have upper (i : Fin p) : i.val + 1 + offset ≤ n := by dsimp [offset]; omega
  have lengthPos : 0 < offset := by dsimp [offset]; omega
  have wideSubset {i j : Fin p} (sub : wide i ⊆ wide j) : i = j := by
    have h := (interval_subset_iff (by omega) (by omega) (upper i)).mp sub
    exact Fin.ext (by omega)
  have wideNotSingle (i : Fin p) (j : Fin n) : ¬ wide i ⊆ {j} := by
    intro h
    rw [← singleton_interval] at h
    have bounds := (interval_subset_iff (by omega) (by omega) (upper i)).mp h
    omega
  have wideProper (i : Fin p) : wide i ⊂ (Finset.univ : Cluster n) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro eq
    have contained : interval n 1 n ⊆ wide i := by rw [full_interval, eq]
    have bounds := (interval_subset_iff (by omega) nPos (le_rfl : n ≤ n)).mp contained
    dsimp [offset] at bounds
    omega
  have baseCases {a : Cluster n} (h : a ∈ base n) :
      a = Finset.univ ∨ ∃ x : Fin n, a = {x} := by
    simpa [base, eq_comm] using h
  have leftMember (i : Fin p) : wide i ∈ f :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have rootMember : (Finset.univ : Cluster n) ∈ f :=
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have singletonMember (x : Fin n) : ({x} : Cluster n) ∈ f :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
  refine ⟨f, ⟨nPos, Finset.subset_union_left, ?_⟩, left, right,
    Finset.subset_union_right, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with inBase | inLeft
    · rcases baseCases inBase with rfl | ⟨x, rfl⟩
      · exact ⟨1, n, le_rfl, nPos, le_rfl, (full_interval n).symm⟩
      · exact ⟨x.val+1, x.val+1, by omega, le_rfl, x.isLt, (singleton_interval x).symm⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inLeft
      exact ⟨i.val+1, i.val+1+offset, by omega, by omega, upper i, rfl⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hCommon
    · exact rootMember
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hCommon
      exact singletonMember _
  · apply Finset.disjoint_left.mpr
    intro A hLeft hRight
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hLeft
    rcases Finset.mem_insert.mp hRight with eq | hCommon
    · exact (ne_of_lt (wideProper i)) eq
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hCommon
      exact wideNotSingle i (single j) (eq ▸ Finset.Subset.rfl)
  · rw [Finset.card_image_of_injective _ (fun _ _ eq => wideSubset eq.le), Finset.card_univ,
      Fintype.card_fin]
  · have notCommon : (Finset.univ : Cluster n) ∉ common := by
      intro h
      obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h
      have card := congrArg Finset.card eq
      simp at card
      omega
    have injective : Function.Injective (fun j : Fin (q-1) => ({single j} : Cluster n)) := by
      intro i j eq
      have endpoints := congrArg Fin.val (Finset.singleton_injective eq)
      exact Fin.ext (by dsimp [single] at endpoints; omega)
    change (insert (Finset.univ : Cluster n) common).card = q
    rw [Finset.card_insert_of_notMem notCommon]
    unfold common
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
    omega
  · intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_insert.mp hB with rfl | hCommon
    · right
      refine ⟨rootMember, leftMember i, wideProper i, ?_⟩
      rintro ⟨Z, hZ, lower, higher⟩
      rcases Finset.mem_union.mp hZ with inBase | inLeft
      · rcases baseCases inBase with rfl | ⟨x, rfl⟩
        · exact (lt_irrefl _ higher)
        · exact wideNotSingle i x lower.le
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp inLeft
        obtain rfl := wideSubset lower.le
        exact lt_irrefl _ lower
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hCommon
      left
      have sub : ({single j} : Cluster n) ⊆ wide i := by
        rw [← singleton_interval]
        apply (interval_subset_iff (by omega) le_rfl (single j).isLt).mpr
        change i.val + 1 ≤ p + j.val - 1 + 1 ∧ p + j.val - 1 + 1 ≤ i.val + 1 + offset
        dsimp [offset]
        omega
      refine ⟨leftMember i, singletonMember _, lt_of_le_of_ne sub ?_, ?_⟩
      · intro eq
        exact wideNotSingle i (single j) eq.ge
      · rintro ⟨Z, hZ, lower, higher⟩
        rcases Finset.mem_union.mp hZ with inBase | inLeft
        · rcases baseCases inBase with rfl | ⟨x, rfl⟩
          · exact (not_lt_of_ge (Finset.subset_univ _)) higher
          · have same : single j = x := by
              simpa using lower.le (Finset.mem_singleton_self (single j))
            rw [same] at lower
            exact lt_irrefl _ lower
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp inLeft
          obtain rfl := wideSubset higher.le
          exact lt_irrefl _ higher

theorem balanced_biclique_budget {n : ℕ} (large : 6 ≤ n) :
    3 ≤ (n+3)/3 ∧ 2 * ((n+3)/3) + (n+3)/3 - 3 ≤ n := by
  omega

end Prepyramid
