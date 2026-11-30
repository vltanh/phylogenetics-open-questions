import MPPHTwoApprox.Laminar
import MPPHTwoApprox.Compression
import Mathlib.Combinatorics.SetFamily.Shatter

namespace MPPHTwoApprox

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem bool_eq_of_true_iff {a b : Bool}
    (h : (a = true) ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_of_ne_same {a b c : Bool}
    (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem phase_relation (a b c d : Bool)
    (h : (a ≠ b) ↔ c ≠ d) : a = flipBit (b != d) c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [flipBit]

private def rowSupport {ι : Type*} [Fintype ι] (h : Haplotype ι) : Finset ι :=
  Finset.univ.filter fun i => h i = true

private theorem rowSupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (@rowSupport ι _) := by
  classical
  intro a b hab
  funext i
  apply bool_eq_of_true_iff
  simpa [rowSupport] using Finset.ext_iff.mp hab i

/-- The four-gamete condition gives VC dimension at most one.  Pajor's finite
shatterer inequality therefore bounds the actual number of distinct rows. -/
theorem compatible_row_bound {ι : Type*} [Fintype ι]
    (H : Finset (Haplotype ι)) (hc : Compatible H) :
    H.card ≤ Fintype.card ι + 1 := by
  classical
  let F := H.image rowSupport
  have hsmall : ∀ s ∈ F.shatterer, s.card ≤ 1 := by
    intro s hs
    by_contra hle
    have hlarge : 1 < s.card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlarge
    have hsh := Finset.mem_shatterer.mp hs
    apply hc i j
    intro a b
    let t := s.filter fun x => (x = i ∧ a = true) ∨ (x = j ∧ b = true)
    obtain ⟨u, hu, htrace⟩ := hsh (show t ⊆ s from Finset.filter_subset _ _)
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨h, hh, ?_, ?_⟩
    · apply bool_eq_of_true_iff
      have he := Finset.ext_iff.mp htrace i
      simpa [t, rowSupport, hi, hij] using he
    · apply bool_eq_of_true_iff
      have he := Finset.ext_iff.mp htrace j
      simpa [t, rowSupport, hj, Ne.symm hij] using he
  let Q : Finset (Finset ι) := insert ∅ (Finset.univ.image fun i : ι => {i})
  have hcover : F.shatterer ⊆ Q := by
    intro s hs
    by_cases he : s = ∅
    · simp [Q, he]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hsi : s = {i} := by
        apply Finset.Subset.antisymm
        · intro j hj
          have hji := Finset.card_le_one.mp (hsmall s hs) j hj i hi
          simpa [hji]
        · exact Finset.singleton_subset_iff.mpr hi
      rw [hsi]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hQ : Q.card ≤ Fintype.card ι + 1 := by
    have h1 := Finset.card_insert_le (∅ : Finset ι)
      (Finset.univ.image fun i : ι => ({i} : Finset ι))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset ι))
      (f := fun i : ι => ({i} : Finset ι))
    simpa only [Finset.card_univ] using h1.trans (Nat.add_le_add_right h2 1)
  calc
    H.card = F.card := (Finset.card_image_of_injective H rowSupport_injective).symm
    _ ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ Q.card := Finset.card_le_card hcover
    _ ≤ Fintype.card ι + 1 := hQ

theorem split_support_nonempty {ι : Type*}
    (G : Finset (Genotype ι)) (H : Finset (Haplotype ι))
    (hr : Reduced G) (hv : Resolves G H) (root : Haplotype ι) (i : ι) :
    (splitSupport H root i).Nonempty := by
  classical
  by_contra hn
  have he : splitSupport H root i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hconstant : ∀ h ∈ H, h i = root i := by
    intro h hh
    by_contra hne
    have hm : h ∈ splitSupport H root i := Finset.mem_filter.mpr ⟨hh, hne⟩
    simpa [he] using hm
  apply hr.1 i (root i)
  intro g hg
  obtain ⟨a, ha, b, hb, hab⟩ := hv g hg
  rw [← hab]
  simp [mix, mixBit, hconstant a ha, hconstant b hb]

theorem split_support_injective {ι : Type*}
    (G : Finset (Genotype ι)) (H : Finset (Haplotype ι))
    (hr : Reduced G) (hv : Resolves G H) (root : Haplotype ι) :
    Function.Injective (splitSupport H root) := by
  classical
  intro i j hij
  apply hr.2 i j (root i != root j)
  intro g hg
  obtain ⟨a, ha, b, hb, hab⟩ := hv g hg
  have hphase : ∀ h ∈ H, h i = flipBit (root i != root j) (h j) := by
    intro h hh
    apply phase_relation
    have he := Finset.ext_iff.mp hij h
    simpa [splitSupport, hh] using he
  calc
    g i = mixBit (a i) (b i) := (congrFun hab i).symm
    _ = mixBit (flipBit (root i != root j) (a j))
        (flipBit (root i != root j) (b j)) := by rw [hphase a ha, hphase b hb]
    _ = flipState (root i != root j) (mixBit (a j) (b j)) := mixBit_flip _ _ _
    _ = flipState (root i != root j) (g j) :=
      congrArg (flipState (root i != root j)) (congrFun hab j)

theorem split_support_laminar {ι : Type*} [Fintype ι]
    (H : Finset (Haplotype ι)) (hc : Compatible H)
    (root : Haplotype ι) (hroot : root ∈ H) :
    Laminar (Finset.univ.image (splitSupport H root)) := by
  classical
  intro A hA B hB
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
  by_cases hab : splitSupport H root i ⊆ splitSupport H root j
  · exact Or.inl hab
  by_cases hba : splitSupport H root j ⊆ splitSupport H root i
  · exact Or.inr (Or.inl hba)
  refine Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
  intro c hci hcj
  obtain ⟨a, hai, haj⟩ := Finset.not_subset.mp hab
  obtain ⟨b, hbj, hbi⟩ := Finset.not_subset.mp hba
  obtain ⟨haH, hai'⟩ := Finset.mem_filter.mp hai
  obtain ⟨hbH, hbj'⟩ := Finset.mem_filter.mp hbj
  obtain ⟨hcH, hci'⟩ := Finset.mem_filter.mp hci
  have hcj' := (Finset.mem_filter.mp hcj).2
  have haj' : a j = root j := by
    by_contra hne
    exact haj (Finset.mem_filter.mpr ⟨haH, hne⟩)
  have hbi' : b i = root i := by
    by_contra hne
    exact hbi (Finset.mem_filter.mpr ⟨hbH, hne⟩)
  apply hc i j
  intro x y
  by_cases hx : x = root i
  · by_cases hy : y = root j
    · exact ⟨root, hroot, hx.symm, hy.symm⟩
    · exact ⟨b, hbH, hbi'.trans hx.symm, bool_eq_of_ne_same hbj' hy⟩
  · by_cases hy : y = root j
    · exact ⟨a, haH, bool_eq_of_ne_same hai' hx, haj'.trans hy.symm⟩
    · exact ⟨c, hcH, bool_eq_of_ne_same hci' hx, bool_eq_of_ne_same hcj' hy⟩

/-- Every reduced feasible matrix uses at most `2h-3` distinct characters,
where `h` is the cardinality of any compatible resolving haplotype set. -/
theorem reduced_column_bound {ι : Type*} [Fintype ι]
    (G : Finset (Genotype ι)) (H : Finset (Haplotype ι))
    (hr : Reduced G) (hv : Valid G H) (hh : 2 ≤ H.card) :
    Fintype.card ι + 3 ≤ 2 * H.card := by
  classical
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨root, hroot⟩ := hH
  let U := H.erase root
  let F := Finset.univ.image (splitSupport H root)
  have hUcard : U.card + 1 = H.card := by
    have he := Finset.card_erase_of_mem hroot
    dsimp [U]
    omega
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ U := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨split_support_nonempty G H hr hv.2 root i, ?_⟩
    intro a ha
    obtain ⟨haH, hai⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, haH⟩
    intro he
    subst a
    exact hai rfl
  have hbound := laminar_card U hU F hsub (split_support_laminar H hv.1 root hroot)
  have hFcard : F.card = Fintype.card ι := by
    simpa only [Finset.card_univ] using
      Finset.card_image_of_injective (Finset.univ : Finset ι)
        (split_support_injective G H hr hv.2 root)
  omega

end
end MPPHTwoApprox
