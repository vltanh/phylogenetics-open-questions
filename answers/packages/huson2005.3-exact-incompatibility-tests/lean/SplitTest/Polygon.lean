module

public import SplitTest.CircleDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {i k j : ℕ} {L R S : Finset (ℕ × ℕ)}

theorem diagonal_bounds (h : IntervalTriangulation i j S) {e : ℕ × ℕ} (he : e ∈ S) :
    i ≤ e.1 ∧ e.1 + 1 < e.2 ∧ e.2 ≤ j := by
  induction h with
  | side => simp at he
  | split hik hkj _ _ hL hR =>
    rcases mem_insert.mp he with rfl | h'
    · simp only
      omega
    rcases mem_union.mp h' with hl | hr
    · have := hL hl
      omega
    · have := hR hr
      omega

theorem decompose_triangle (hL : IntervalTriangulation i k L) (hR : IntervalTriangulation k j R)
    (hik : i < k) (hkj : k < j) : (i,j) ∉ L ∪ R ∧ Disjoint L R := by
  constructor
  · intro he
    rcases mem_union.mp he with h | h
    · exact hkj.not_ge (diagonal_bounds hL h).2.2
    · exact hik.not_ge (diagonal_bounds hR h).1
  refine disjoint_left.mpr fun e hl hr => ?_
  have := diagonal_bounds hL hl
  have := diagonal_bounds hR hr
  omega

theorem triangle_card (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    S.card = j - i - 1 := by
  induction h with
  | side => simp
  | split hik hkj hL hR el er =>
    obtain ⟨h0, hd⟩ := decompose_triangle hL hR hik hkj
    rw [card_insert_of_notMem h0, card_union_of_disjoint hd, el, er]
    omega

theorem noncrossing (i j : ℕ) (S : Finset (ℕ × ℕ)) (h : IntervalTriangulation i j S) :
    ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) := by
  induction h with
  | side => simp
  | @split i k j L R hik hkj hL hR il ir =>
    have hs := IntervalTriangulation.split hik hkj hL hR
    intro a ha b hb
    have aa := diagonal_bounds hs ha
    have bb := diagonal_bounds hs hb
    rcases mem_insert.mp ha with rfl | hl
    · simp only at *
      omega
    rcases mem_insert.mp hb with rfl | hr
    · simp only at *
      omega
    rcases mem_union.mp hl with hal | har <;> rcases mem_union.mp hr with hbl | hbr
    · exact il _ hal _ hbl
    · have := diagonal_bounds hL hal
      have := diagonal_bounds hR hbr
      omega
    · have := diagonal_bounds hR har
      have := diagonal_bounds hL hbl
      omega
    · exact ir _ har _ hbr

theorem completion (i j : ℕ) (S : Finset (ℕ × ℕ)) (hl : i < j)
    (bound : ∀ a ∈ S, i ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ j)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)) :
    ∃ T, IntervalTriangulation i j T ∧ S ⊆ T := by
  suffices h : ∀ d i j (S : Finset (ℕ × ℕ)), j-i = d → i < j →
      (∀ a ∈ S, i ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ j) →
      (∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)) →
      ∃ T, IntervalTriangulation i j T ∧ S ⊆ T from h _ _ _ S rfl hl bound free
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j S hd hi hb hf
    by_cases he : j = i + 1
    · subst j
      refine ⟨_, .side i, fun a ha => ?_⟩
      have := hb a ha
      omega
    let K := (range j).filter fun k => k = i+1 ∨ (i,k) ∈ S
    have hk0 : i+1 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩
    obtain ⟨k, hk, hm⟩ := exists_max_image K id ⟨_, hk0⟩
    have hik : i < k := hm _ hk0
    have hkj := mem_range.mp (mem_filter.mp hk).1
    let L := S.filter fun a => a.2 ≤ k
    let R := S.filter fun a => k ≤ a.1
    have hL : L ⊆ S := filter_subset _ _
    have hR : R ⊆ S := filter_subset _ _
    have hcov : S ⊆ insert (i,j) (L ∪ R) := by
      intro a ha
      have h := hb _ ha
      by_cases hal : a.2 ≤ k
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha, hal⟩))
      by_cases har : k ≤ a.1
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha, har⟩))
      by_cases hia : i = a.1
      · have he : a.2 = j := by
          by_contra hne
          have hs : (i, a.2) ∈ S := by simpa [hia] using ha
          have hK : a.2 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr hs⟩
          exact hal (hm _ hK)
        exact mem_insert.mpr (Or.inl (Prod.ext hia.symm he))
      have h' : (i,k) ∈ S := (mem_filter.mp hk).2.resolve_left (by omega)
      exact False.elim (hf (i,k) h' a ha ⟨by simp; omega, by simp; omega, by simp; omega⟩)
    obtain ⟨U, hu, hsu⟩ := ih (k-i) (by omega) i k L rfl hik
      (fun a ha => ⟨(hb a (hL ha)).1, (hb a (hL ha)).2.1, (mem_filter.mp ha).2⟩)
      (fun a ha b h => hf a (hL ha) b (hL h))
    obtain ⟨V, hv, hsv⟩ := ih (j-k) (by omega) k j R rfl hkj
      (fun a ha => ⟨(mem_filter.mp ha).2, (hb a (hR ha)).2⟩)
      (fun a ha b h => hf a (hR ha) b (hR h))
    exact ⟨_, .split hik hkj hu hv, hcov.trans (insert_subset_insert _ (union_subset_union hsu hsv))⟩

theorem crossing_criterion (n : ℕ) (a b : ℕ × ℕ) (ha : internal n a) (hb : internal n b) :
    incompatible n a b ↔ (interlaces a b ∨ interlaces b a) := by
  unfold internal at ha hb
  unfold incompatible separates interlaces
  constructor
  · rintro ⟨⟨x,hx,hxa,hxb⟩, ⟨y,hy,hya,hyb⟩, ⟨z,hz,hza,hzb⟩, _⟩
    omega
  · rintro (h|h)
    · exact ⟨⟨b.1, by omega⟩, ⟨a.1, by omega⟩, ⟨a.2, by omega⟩, ⟨n-1, by omega⟩⟩
    · exact ⟨⟨a.1, by omega⟩, ⟨b.2,by omega⟩, ⟨b.1,by omega⟩, ⟨n-1,by omega⟩⟩

theorem mem_chords (n : ℕ) (a : ℕ × ℕ) :
    a ∈ allChords n ↔ a.1+1 < a.2 ∧ a.2 < n := by
  rcases a with ⟨i,j⟩
  simp [allChords, fan]
  omega

theorem chords_card (n : ℕ) (hn : 4 ≤ n) : (allChords n).card = diagonalCount n + 1 := by
  have hd : ((range (n-2) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fan n) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,hl⟩ := mem_image.mp hb
    exact hij (congrArg Prod.fst hl.symm)
  have hc : (allChords n).card = ∑ i ∈ range (n-2), (i+1) := by
    rw [allChords, card_biUnion hd, ← sum_range_reflect (fun i => i+1)]
    refine sum_congr rfl fun i hi => ?_
    rw [fan, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Ico]
    have := mem_range.mp hi
    omega
  have he : 2 * diagonalCount n = n * (n-3) := by
    apply Nat.two_mul_div_two_of_even
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  rw [hc, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have hh := sum_range_id_mul_two (n-2)
  rw [show n-2-1 = n-3 by omega] at hh
  rw [show n * (n-3) = (n-2)*(n-3)+2*(n-3) by rw [← add_mul, Nat.sub_add_cancel (by omega)]] at he
  omega

theorem diagonal_card {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) : Fintype.card E = diagonalCount n := by
  have hm : univ.map D = (allChords n).erase (0,n-1) := by
    ext a
    simp only [Finset.mem_map, mem_univ, true_and, hD a, mem_erase, mem_chords, internal]
    tauto
  have he : (0,n-1) ∈ allChords n := (mem_chords _ _).mpr (by simp; omega)
  rw [← card_univ, ← card_map D, hm, card_erase_of_mem he, chords_card n hn, Nat.add_sub_cancel]

end SplitTest
