import MultistateParsimony.TreeSplits
import MultistateParsimony.Recovery

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem cut_separates_symm {C : SplitSystem α} {x y : α}
    (h : CutSeparates C x y) : CutSeparates C y x := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,fun he => hd he.symm⟩

theorem cut_separates_ne {C : SplitSystem α} {x y : α}
    (h : CutSeparates C x y) : x ≠ y := by
  intro he
  subst y
  obtain ⟨D,hD,hd⟩ := h
  exact hd Iff.rfl

theorem cut_separates_mono {C D : SplitSystem α} (hCD : C ⊆ D) {x y : α}
    (h : CutSeparates C x y) : CutSeparates D x y := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hCD hA,ha⟩

theorem binary_cut_covers_iff (C : SplitSystem α) (A : Finset α) :
    CutCovers C (binaryPartition A) ↔
      ∀ x ∈ A, ∀ y ∉ A, CutSeparates C x y := by
  constructor
  · intro h x hx y hy
    have hne : A ≠ complement A := by
      intro he
      have hc : x ∈ complement A := he ▸ hx
      exact (mem_sdiff.mp hc).2 hx
    exact h A (by simp [binaryPartition]) (complement A)
      (by simp [binaryPartition]) hne x hx y (by simp [complement,hy])
  · intro h B hB D hD hBD x hx y hy
    simp only [binaryPartition,mem_insert,mem_singleton] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl
    · exact False.elim (hBD rfl)
    · exact h x hx y (mem_sdiff.mp hy).2
    · exact cut_separates_symm (h y hy x (mem_sdiff.mp hx).2)
    · exact False.elim (hBD rfl)

theorem binary_cut_feasible (S : SplitSystem α) (hS : TerminalComplete S)
    (A : Finset α) : ∃ k, FeasibleCutSize S (binaryPartition A) k := by
  refine ⟨S.card,S,subset_rfl,?_,rfl⟩
  apply (binary_cut_covers_iff S A).mpr
  intro x hx y hy
  have hxy : x ≠ y := by intro he; subst y; exact hy hx
  exact ⟨{x},(hS x).1,by simp [hxy,Ne.symm hxy]⟩

theorem partition_cut_feasible (S : SplitSystem α) (hS : TerminalComplete S)
    (P : Finset (Finset α)) (hP : IsStatePartition P) :
    ∃ k, FeasibleCutSize S P k := by
  refine ⟨S.card,S,subset_rfl,?_,rfl⟩
  intro A hA B hB hAB x hx y hy
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (Finset.disjoint_left.mp (hP.2.1 A hA B hB hAB)) hx hy
  exact ⟨{x},(hS x).1,by simp [hxy,Ne.symm hxy]⟩

/-- The minimum is attained by a literal finite set of displayed splits. -/
theorem multicut_minimizer (S : SplitSystem α) (P : Finset (Finset α))
    (h : ∃ k, FeasibleCutSize S P k) :
    ∃ C : SplitSystem α, C ⊆ S ∧ CutCovers C P ∧ C.card = multicutScore S P := by
  classical
  simpa only [multicutScore,dif_pos h] using (show ∃ C ⊆ S, CutCovers C P ∧ C.card = Nat.find h from Nat.find_spec h)

theorem multicut_le_card {S C : SplitSystem α} {P : Finset (Finset α)}
    (hCS : C ⊆ S) (hC : CutCovers C P) : multicutScore S P ≤ C.card := by
  classical
  have h : ∃ k, FeasibleCutSize S P k := ⟨C.card,C,hCS,hC,rfl⟩
  unfold multicutScore
  rw [dif_pos h]
  exact Nat.find_min' h ⟨C,hCS,hC,rfl⟩

theorem multicut_eq_zero_of_empty_cover {S : SplitSystem α}
    {P : Finset (Finset α)} (h : CutCovers ∅ P) : multicutScore S P = 0 := by
  have hh := multicut_le_card (S := S) (C := ∅) (empty_subset S) h
  simpa using hh

theorem binary_multicut_empty (S : SplitSystem α) : binaryMulticutScore S ∅ = 0 := by
  apply multicut_eq_zero_of_empty_cover
  apply (binary_cut_covers_iff ∅ ∅).mpr
  simp

theorem binary_multicut_univ (S : SplitSystem α) : binaryMulticutScore S univ = 0 := by
  apply multicut_eq_zero_of_empty_cover
  apply (binary_cut_covers_iff ∅ univ).mpr
  simp

theorem binary_multicut_proper {S : SplitSystem α} {A : Finset α}
    (h : binaryMulticutScore S A ≠ 0) :
    A.Nonempty ∧ (complement A).Nonempty := by
  constructor
  · by_contra hn
    have he : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    subst A
    exact h (binary_multicut_empty S)
  · by_contra hn
    have he : complement A = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hA : A = univ := by
      ext x
      constructor
      · intro hx; exact mem_univ x
      · intro hx
        by_contra hxa
        have hxc : x ∈ complement A := by simp [complement,hxa]
        rw [he] at hxc
        simp at hxc
    subst A
    exact h (binary_multicut_univ S)

theorem binary_multicut_positive (S : SplitSystem α) (hS : TerminalComplete S)
    (A : Finset α) (hA : A.Nonempty) (hAc : (complement A).Nonempty) :
    0 < binaryMulticutScore S A := by
  by_contra hn
  have hz : binaryMulticutScore S A = 0 := by omega
  obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S (binaryPartition A)
    (binary_cut_feasible S hS A)
  have he : C = ∅ := card_eq_zero.mp (hcard.trans hz)
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hAc
  have hxy := (binary_cut_covers_iff C A).mp hC x hx y (mem_sdiff.mp hy).2
  simp [he,CutSeparates] at hxy

/-- A single displayed cut separates a nonconstant binary character exactly
when its side is the character side or its complement. -/
theorem one_cut_binary {A D : Finset α} (hA : A.Nonempty)
    (hAc : (complement A).Nonempty)
    (h : CutCovers {D} (binaryPartition A)) : A = D ∨ A = complement D := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hAc
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hcover := (binary_cut_covers_iff {D} A).mp h
  have hab := hcover a ha b hbA
  simp only [CutSeparates,mem_singleton,exists_eq_left] at hab
  by_cases haD : a ∈ D
  · have hbD : b ∉ D := by simpa [haD] using hab
    left
    ext y
    constructor
    · intro hyA
      have hyb := hcover y hyA b hbA
      simpa [CutSeparates,hbD] using hyb
    · intro hyD
      by_contra hyA
      have hay := hcover a ha y hyA
      simpa [CutSeparates,haD,hyD] using hay
  · have hbD : b ∈ D := by simpa [haD] using hab
    right
    ext y
    simp only [complement,mem_sdiff,mem_univ,true_and]
    constructor
    · intro hyA
      have hyb := hcover y hyA b hbA
      simpa [CutSeparates,hbD] using hyb
    · intro hyD
      by_contra hyA
      have hay := hcover a ha y hyA
      simpa [CutSeparates,haD,hyD] using hay

/-- The classical binary score-one split criterion is derived from the exact
minimum, rather than imposed on a score table. -/
theorem binary_multicut_one_iff (S : SplitSystem α)
    (hS : TerminalComplete S) (hc : ComplementClosed S) (hp : ProperSplits S)
    (A : Finset α) : binaryMulticutScore S A = 1 ↔ A ∈ S := by
  constructor
  · intro h1
    have hproper := binary_multicut_proper (S := S) (A := A) (by omega)
    obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S (binaryPartition A)
      (binary_cut_feasible S hS A)
    obtain ⟨D,hD⟩ := card_eq_one.mp (hcard.trans h1)
    subst C
    have hDS : D ∈ S := hCS (by simp)
    rcases one_cut_binary hproper.1 hproper.2 hC with he | he
    · exact he.symm ▸ hDS
    · exact he.symm ▸ hc D hDS
  · intro hAS
    have hpos := binary_multicut_positive S hS A (hp A hAS).1 (hp A hAS).2
    have hcover : CutCovers {A} (binaryPartition A) := by
      apply (binary_cut_covers_iff {A} A).mpr
      intro x hx y hy
      exact ⟨A,by simp,by simp [hx,hy]⟩
    have hle := multicut_le_card (S := S)
      (C := {A}) (singleton_subset_iff.mpr hAS) hcover
    change multicutScore S (binaryPartition A) = 1
    change 0 < multicutScore S (binaryPartition A) at hpos
    simp only [card_singleton] at hle
    omega

/-- A source score-two binary column cannot be constant on any competitor. -/
theorem binary_multicut_lower_transfer (S U : SplitSystem α)
    (hU : TerminalComplete U) (A : Finset α)
    (hA : binaryMulticutScore S A = 2) : 1 ≤ binaryMulticutScore U A := by
  have hp := binary_multicut_proper (S := S) (A := A) (by omega)
  exact binary_multicut_positive U hU A hp.1 hp.2

/-- Three nonempty disjoint state classes cannot be separated by zero or one
binary cut. This does not require compatibility of the available split set. -/
theorem three_blocks_need_two_cuts (P : Finset (Finset α))
    (hP : ThreeStatePartition P) (C : SplitSystem α) (hC : CutCovers C P) :
    2 ≤ C.card := by
  obtain ⟨A,B,D,hAB,hAD,hBD,hset⟩ := card_eq_three.mp hP.2
  have hA : A ∈ P := by rw [hset]; simp
  have hB : B ∈ P := by rw [hset]; simp
  have hD : D ∈ P := by rw [hset]; simp
  obtain ⟨a,ha⟩ := hP.1.1 A hA
  obtain ⟨b,hb⟩ := hP.1.1 B hB
  obtain ⟨d,hd⟩ := hP.1.1 D hD
  have hab := hC A hA B hB hAB a ha b hb
  have had := hC A hA D hD hAD a ha d hd
  have hbd := hC B hB D hD hBD b hb d hd
  by_contra hn
  by_cases hz : C.card = 0
  · have he : C = ∅ := card_eq_zero.mp hz
    simp [he,CutSeparates] at hab
  · obtain ⟨E,hE⟩ := card_eq_one.mp (by omega : C.card = 1)
    simp [hE,CutSeparates] at hab had hbd
    tauto

theorem ternary_multicut_lower (S : SplitSystem α) (hS : TerminalComplete S)
    (P : Finset (Finset α)) (hP : ThreeStatePartition P) :
    2 ≤ multicutScore S P := by
  obtain ⟨C,hCS,hC,hcard⟩ := multicut_minimizer S P
    (partition_cut_feasible S hS P hP.1)
  rw [← hcard]
  exact three_blocks_need_two_cuts P hP C hC

theorem ternary_multicut_lower_transfer (S U : SplitSystem α)
    (hU : TerminalComplete U) (P : Finset (Finset α))
    (hP : ternaryMulticutScore S P = 2) : 2 ≤ ternaryMulticutScore U P := by
  classical
  by_cases ht : ThreeStatePartition P
  · simpa only [ternaryMulticutScore,if_pos ht] using ternary_multicut_lower U hU P ht
  · simp [ternaryMulticutScore,ht] at hP

end MultistateParsimony
