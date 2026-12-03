import MultistateParsimony.Multicut

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem singleton_blocks_distinct (w : α × Finset α) (hw : ValidWitness w) :
    ({w.1} : Finset α) ≠ w.2 ∧
      ({w.1} : Finset α) ≠ univ \ insert w.1 w.2 ∧
      w.2 ≠ univ \ insert w.1 w.2 := by
  refine ⟨?_,?_,?_⟩
  · intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton] at hc
    have hsize := hw.2.1
    omega
  · intro he
    have hc := congrArg Finset.card he
    simp only [card_singleton] at hc
    have hsize := hw.2.2
    omega
  · intro he
    have hpos : 0 < w.2.card := by have hh := hw.2.1; omega
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    have hb : a ∈ univ \ insert w.1 w.2 := he ▸ ha
    exact (mem_sdiff.mp hb).2 (mem_insert_of_mem ha)

theorem singleton_three_partition (w : α × Finset α) (hw : ValidWitness w) :
    ThreeStatePartition (singletonPartition w) := by
  have hd := singleton_blocks_distinct w hw
  have hA : w.2.Nonempty := card_pos.mp (by have hh := hw.2.1; omega)
  have hB : (univ \ insert w.1 w.2 : Finset α).Nonempty :=
    card_pos.mp (by have hh := hw.2.2; omega)
  have hSA : Disjoint ({w.1} : Finset α) w.2 := by
    apply disjoint_left.mpr
    intro x hx hxA
    have he : x = w.1 := mem_singleton.mp hx
    subst x
    exact hw.1 hxA
  have hSB : Disjoint ({w.1} : Finset α) (univ \ insert w.1 w.2) := by
    apply disjoint_left.mpr
    intro x hx hxB
    have he : x = w.1 := mem_singleton.mp hx
    subst x
    exact (mem_sdiff.mp hxB).2 (mem_insert_self _ _)
  have hAB : Disjoint w.2 (univ \ insert w.1 w.2) := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact (mem_sdiff.mp hxB).2 (mem_insert_of_mem hxA)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro A hmem
    simp only [singletonPartition,mem_insert,mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact singleton_nonempty _
    · exact hA
    · exact hB
  · intro A hmemA B hmemB hne
    simp only [singletonPartition,mem_insert,mem_singleton] at hmemA hmemB
    rcases hmemA with rfl | rfl | rfl <;>
      rcases hmemB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact hSA
    · exact hSB
    · exact hSA.symm
    · exact False.elim (hne rfl)
    · exact hAB
    · exact hSB.symm
    · exact hAB.symm
    · exact False.elim (hne rfl)
  · intro x
    by_cases he : x = w.1
    · exact ⟨{w.1},by simp [singletonPartition],by simp [he]⟩
    · by_cases hx : x ∈ w.2
      · exact ⟨w.2,by simp [singletonPartition],hx⟩
      · exact ⟨univ \ insert w.1 w.2,by simp [singletonPartition],by simp [he,hx]⟩
  · simp [singletonPartition,hd.1,hd.2.1,hd.2.2]

theorem singleton_cut_cover (C : SplitSystem α) (w : α × Finset α)
    (hA : ∀ a ∈ w.2, CutSeparates C w.1 a)
    (hB : ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C w.1 b)
    (hAB : ∀ a ∈ w.2, ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C a b) :
    CutCovers C (singletonPartition w) := by
  intro A hmemA B hmemB hne a ha b hb
  simp only [singletonPartition,mem_insert,mem_singleton] at hmemA hmemB
  rcases hmemA with rfl | rfl | rfl <;>
    rcases hmemB with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · have he : a = w.1 := mem_singleton.mp ha
    subst a
    exact hA b hb
  · have he : a = w.1 := mem_singleton.mp ha
    subst a
    exact hB b hb
  · have he : b = w.1 := mem_singleton.mp hb
    subst b
    exact cut_separates_symm (hA a ha)
  · exact False.elim (hne rfl)
  · exact hAB a ha b hb
  · have he : b = w.1 := mem_singleton.mp hb
    subst b
    exact cut_separates_symm (hB a ha)
  · exact cut_separates_symm (hAB b hb a ha)
  · exact False.elim (hne rfl)

theorem singleton_cover_relations {C : SplitSystem α} {w : α × Finset α}
    (hw : ValidWitness w) (h : CutCovers C (singletonPartition w)) :
    (∀ a ∈ w.2, CutSeparates C w.1 a) ∧
    (∀ b ∈ univ \ insert w.1 w.2, CutSeparates C w.1 b) ∧
    (∀ a ∈ w.2, ∀ b ∈ univ \ insert w.1 w.2, CutSeparates C a b) := by
  have hd := singleton_blocks_distinct w hw
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact h {w.1} (by simp [singletonPartition]) w.2
      (by simp [singletonPartition]) hd.1 w.1 (by simp) a ha
  · intro b hb
    exact h {w.1} (by simp [singletonPartition]) (univ \ insert w.1 w.2)
      (by simp [singletonPartition]) hd.2.1 w.1 (by simp) b hb
  · intro a ha b hb
    exact h w.2 (by simp [singletonPartition]) (univ \ insert w.1 w.2)
      (by simp [singletonPartition]) hd.2.2 a ha b hb

theorem cut_separates_pair_iff (D E : Finset α) (x y : α) :
    CutSeparates {D,E} x y ↔ cutPattern D E x ≠ cutPattern D E y := by
  have h : CutSeparates {D,E} x y ↔
      ¬ (x ∈ D ↔ y ∈ D) ∨ ¬ (x ∈ E ↔ y ∈ E) := by simp [CutSeparates]
  rw [h]
  simp only [cutPattern, ne_eq, Prod.mk.injEq, decide_eq_decide]
  tauto

/-- Compatible cuts leave at least one of their four Boolean cells empty. -/
theorem compatible_pattern_missing (D E : Finset α) (h : Compatible D E) :
    ∃ m : Bool × Bool, ∀ x : α, cutPattern D E x ≠ m := by
  rcases h with h | h | h | h
  · refine ⟨(true,false),?_⟩
    intro x he
    have hxD : x ∈ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∉ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact hxE (h hxD)
  · refine ⟨(false,true),?_⟩
    intro x he
    have hxD : x ∉ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∈ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact hxD (h hxE)
  · refine ⟨(true,true),?_⟩
    intro x he
    have hxD : x ∈ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∈ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    exact (disjoint_left.mp h) hxD hxE
  · refine ⟨(false,false),?_⟩
    intro x he
    have hxD : x ∉ D := by
      have hh := congrArg Prod.fst he
      simpa [cutPattern] using hh
    have hxE : x ∉ E := by
      have hh := congrArg Prod.snd he
      simpa [cutPattern] using hh
    have hx : x ∈ D ∪ E := h.symm ▸ mem_univ x
    rcases mem_union.mp hx with hx | hx
    · exact hxD hx
    · exact hxE hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A finite four-cell fact. Three distinct occupied cells determine every
further cell that avoids two of them and the absent cell. -/
private theorem four_pattern_unique :
    ∀ p q r s m : Bool × Bool,
      p ≠ q → p ≠ r → q ≠ r → s ≠ p → s ≠ r →
      p ≠ m → q ≠ m → r ≠ m → s ≠ m → s = q := by
  intro p q r s m hpq hpr hqr hsp hsr hpm hqm hrm hsm
  let cells : Finset (Bool × Bool) := {p, q, r, m}
  have hc : cells.card = 4 := by
    dsimp [cells]
    rw [card_insert_of_notMem (by simp [hpq, hpr, hpm]),
      card_insert_of_notMem (by simp [hqr, hqm]),
      card_insert_of_notMem (by simp [hrm])]
    rfl
  have hfull : cells = univ := Finset.eq_of_subset_of_card_le (subset_univ _) (by
    rw [hc, card_univ]
    norm_num [Fintype.card_prod])
  have hs : s ∈ cells := hfull.symm ▸ mem_univ s
  simpa [cells, hsp, hsr, hsm] using hs

/-- With exactly two compatible selected cuts and three observed states,
every state class occupies one Boolean cell. This is the low-score convexity
step; it is proved from literal cut coverage, not assumed. -/
theorem singleton_pattern_constant (D E : Finset α) (hc : Compatible D E)
    (w : α × Finset α) (hw : ValidWitness w)
    (hcover : CutCovers {D,E} (singletonPartition w))
    (a : α) (ha : a ∈ w.2) (b : α) (hb : b ∈ univ \ insert w.1 w.2) :
    (∀ y ∈ w.2, cutPattern D E y = cutPattern D E a) ∧
    (∀ y ∈ univ \ insert w.1 w.2, cutPattern D E y = cutPattern D E b) := by
  have hs := singleton_cover_relations hw hcover
  obtain ⟨m,hm⟩ := compatible_pattern_missing D E hc
  have hxa := (cut_separates_pair_iff D E w.1 a).mp (hs.1 a ha)
  have hxb := (cut_separates_pair_iff D E w.1 b).mp (hs.2.1 b hb)
  have hab := (cut_separates_pair_iff D E a b).mp (hs.2.2 a ha b hb)
  constructor
  · intro y hy
    have hyx := (cut_separates_pair_iff D E y w.1).mp
      (cut_separates_symm (hs.1 y hy))
    have hyb := (cut_separates_pair_iff D E y b).mp (hs.2.2 y hy b hb)
    exact four_pattern_unique _ _ _ _ m hxa hxb hab hyx hyb
      (hm w.1) (hm a) (hm b) (hm y)
  · intro y hy
    have hyx := (cut_separates_pair_iff D E y w.1).mp
      (cut_separates_symm (hs.2.1 y hy))
    have hya := (cut_separates_pair_iff D E y a).mp
      (cut_separates_symm (hs.2.2 a ha y hy))
    exact four_pattern_unique _ _ _ _ m hxb hxa (Ne.symm hab) hyx hya
      (hm w.1) (hm b) (hm a) (hm y)

theorem erased_split_from_patterns (D : Finset α) (w : α × Finset α)
    (hw : ValidWitness w) (a b : α)
    (hab : ¬ (a ∈ D ↔ b ∈ D))
    (hA : ∀ y ∈ w.2, y ∈ D ↔ a ∈ D)
    (hB : ∀ y ∈ univ \ insert w.1 w.2, y ∈ D ↔ b ∈ D) :
    D.erase w.1 = w.2 ∨ (complement D).erase w.1 = w.2 := by
  by_cases haD : a ∈ D
  · have hbD : b ∉ D := by simpa [haD] using hab
    left
    ext y
    simp only [mem_erase]
    constructor
    · rintro ⟨hyx,hyD⟩
      by_contra hyA
      have hyB : y ∈ univ \ insert w.1 w.2 := by simp [hyx,hyA]
      exact hbD ((hB y hyB).mp hyD)
    · intro hyA
      have hyx : y ≠ w.1 := by intro he; subst y; exact hw.1 hyA
      exact ⟨hyx,(hA y hyA).mpr haD⟩
  · have hbD : b ∈ D := by simpa [haD] using hab
    right
    ext y
    simp only [mem_erase,complement,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨hyx,hyD⟩
      by_contra hyA
      have hyB : y ∈ univ \ insert w.1 w.2 := by simp [hyx,hyA]
      exact hyD ((hB y hyB).mpr hbD)
    · intro hyA
      have hyx : y ≠ w.1 := by intro he; subst y; exact hw.1 hyA
      refine ⟨hyx,?_⟩
      intro hyD
      exact haD ((hA y hyA).mp hyD)

theorem cut_pattern_left {D E : Finset α} {x y : α}
    (h : cutPattern D E x = cutPattern D E y) : (x ∈ D ↔ y ∈ D) := by
  have hh := congrArg Prod.fst h
  exact decide_eq_decide.mp hh

theorem cut_pattern_right {D E : Finset α} {x y : α}
    (h : cutPattern D E x = cutPattern D E y) : (x ∈ E ↔ y ∈ E) := by
  have hh := congrArg Prod.snd h
  exact decide_eq_decide.mp hh

/-- Two compatible cuts can support at most three observed states. -/
theorem two_cut_partition_bound (D E : Finset α) (hc : Compatible D E)
    (P : Finset (Finset α)) (hP : ∀ A ∈ P, A.Nonempty)
    (hcover : CutCovers {D,E} P) : P.card ≤ 3 := by
  classical
  obtain ⟨m,hm⟩ := compatible_pattern_missing D E hc
  let f : Finset α → Bool × Bool := fun A =>
    if h : A.Nonempty then cutPattern D E (Classical.choose h) else (false,false)
  have maps : ∀ A ∈ P, f A ∈ (univ : Finset (Bool × Bool)).erase m := by
    intro A hA
    have hne := hP A hA
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    simpa only [f,dif_pos hne] using hm (Classical.choose hne)
  have inj : (P : Set (Finset α)).InjOn f := by
    intro A hA B hB he
    by_contra hAB
    have hneA := hP A hA
    have hneB := hP B hB
    have hsep := hcover A hA B hB hAB
      (Classical.choose hneA) (Classical.choose_spec hneA)
      (Classical.choose hneB) (Classical.choose_spec hneB)
    have hd := (cut_separates_pair_iff D E _ _).mp hsep
    apply hd
    simpa only [f,dif_pos hneA,dif_pos hneB] using he
  have hcard := Finset.card_le_card_of_injOn
    (s := P) (t := (univ : Finset (Bool × Bool)).erase m) f maps inj
  have ht : ((univ : Finset (Bool × Bool)).erase m).card = 3 := by
    rw [card_erase_of_mem (mem_univ m)]
    norm_num
  simpa only [ht] using hcard

/-- A score-two character uses exactly two or three states. This proves the
low-score partition reduction from the exact minimum and compatibility. -/
theorem multicut_two_partition_size (S : SplitSystem α)
    (ht : TerminalComplete S) (hS : PairwiseCompatible S)
    (P : Finset (Finset α)) (hP : IsStatePartition P)
    (hscore : multicutScore S P = 2) : P.card = 2 ∨ P.card = 3 := by
  obtain ⟨C,hCS,hcover,hcard⟩ := multicut_minimizer S P
    (partition_cut_feasible S ht P hP)
  obtain ⟨D,E,hDE,hC⟩ := card_eq_two.mp (hcard.trans hscore)
  subst C
  have hDS : D ∈ S := hCS (by simp)
  have hES : E ∈ S := hCS (by simp)
  have hu := two_cut_partition_bound D E (hS D hDS E hES) P hP.1 hcover
  have hl : 2 ≤ P.card := by
    by_contra hn
    have hsmall : P.card ≤ 1 := by omega
    have hempty : CutCovers ∅ P := by
      intro A hA B hB hAB x hx y hy
      exact False.elim (hAB ((card_le_one.mp hsmall) A hA B hB))
    have hz := multicut_eq_zero_of_empty_cover (S := S) hempty
    omega
  omega

theorem singleton_multicut_two_implies_deck (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : PairwiseCompatible S) (w : α × Finset α) (hw : ValidWitness w)
    (hscore : multicutScore S (singletonPartition w) = 2) : w ∈ deck S := by
  have hpart := singleton_three_partition w hw
  obtain ⟨C,hCS,hcover,hcard⟩ := multicut_minimizer S (singletonPartition w)
    (partition_cut_feasible S ht _ hpart.1)
  obtain ⟨D,E,hDE,hC⟩ := card_eq_two.mp (hcard.trans hscore)
  subst C
  have hDS : D ∈ S := hCS (by simp)
  have hES : E ∈ S := hCS (by simp)
  have hcomp : Compatible D E := hp D hDS E hES
  obtain ⟨a,ha⟩ := card_pos.mp (by have hh := hw.2.1; omega : 0 < w.2.card)
  obtain ⟨b,hb⟩ := card_pos.mp
    (by have hh := hw.2.2; omega : 0 < (univ \ insert w.1 w.2 : Finset α).card)
  obtain ⟨hA,hB⟩ := singleton_pattern_constant D E hcomp w hw hcover a ha b hb
  have hsep := (singleton_cover_relations hw hcover).2.2 a ha b hb
  obtain ⟨F,hF,hcross⟩ := hsep
  simp only [mem_insert,mem_singleton] at hF
  apply (mem_deck_iff S w.1 w.2).mpr
  rcases hF with hFD | hFE
  · subst F
    have he := erased_split_from_patterns D w hw a b hcross
      (fun y hy => cut_pattern_left (hA y hy))
      (fun y hy => cut_pattern_left (hB y hy))
    rcases he with he | he
    · exact ⟨D,hDS,he⟩
    · exact ⟨complement D,hc D hDS,he⟩
  · subst F
    have he := erased_split_from_patterns E w hw a b hcross
      (fun y hy => cut_pattern_right (hA y hy))
      (fun y hy => cut_pattern_right (hB y hy))
    rcases he with he | he
    · exact ⟨E,hES,he⟩
    · exact ⟨complement E,hc E hES,he⟩

theorem singleton_multicut_deck_implies_two (S : SplitSystem α)
    (ht : TerminalComplete S) (w : α × Finset α) (hw : ValidWitness w)
    (hdeck : w ∈ deck S) : multicutScore S (singletonPartition w) = 2 := by
  obtain ⟨D,hDS,hDA⟩ := (mem_deck_iff S w.1 w.2).mp hdeck
  have hsub : ({D,{w.1}} : SplitSystem α) ⊆ S := by
    intro F hF
    simp only [mem_insert,mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact hDS
    · exact (ht w.1).1
  have hcover : CutCovers {D,{w.1}} (singletonPartition w) := by
    apply singleton_cut_cover
    · intro a ha
      have hax : a ≠ w.1 := by intro he; subst a; exact hw.1 ha
      exact ⟨{w.1},by simp,by simp [hax,Ne.symm hax]⟩
    · intro b hb
      have hbx : b ≠ w.1 := by
        intro he
        subst b
        exact (mem_sdiff.mp hb).2 (mem_insert_self _ _)
      exact ⟨{w.1},by simp,by simp [hbx,Ne.symm hbx]⟩
    · intro a ha b hb
      have haE : a ∈ D.erase w.1 := by rw [hDA]; exact ha
      have haD : a ∈ D := mem_of_mem_erase haE
      have hbD : b ∉ D := by
        intro hbD
        have hbx : b ≠ w.1 := by
          intro he
          subst b
          exact (mem_sdiff.mp hb).2 (mem_insert_self _ _)
        have hbE : b ∈ D.erase w.1 := mem_erase.mpr ⟨hbx,hbD⟩
        rw [hDA] at hbE
        exact (mem_sdiff.mp hb).2 (mem_insert_of_mem hbE)
      exact ⟨D,by simp,by simp [haD,hbD]⟩
  have hle := multicut_le_card hsub hcover
  have hcard : ({D,{w.1}} : SplitSystem α).card ≤ 2 := by
    by_cases h : D = {w.1} <;> simp [h]
  have hge := ternary_multicut_lower S ht (singletonPartition w)
    (singleton_three_partition w hw)
  omega

/-- The singleton-ternary/deletion equivalence for the genuine minimum cut
score. Compatibility supplies the forward implication; a displayed erasure
and the pendant singleton cut supply the converse. -/
theorem singleton_ternary_multicut_two_iff (S : SplitSystem α)
    (ht : TerminalComplete S) (hc : ComplementClosed S)
    (hp : PairwiseCompatible S) (w : α × Finset α) (hw : ValidWitness w) :
    ternaryMulticutScore S (singletonPartition w) = 2 ↔ w ∈ deck S := by
  classical
  have hpart := singleton_three_partition w hw
  simp only [ternaryMulticutScore,if_pos hpart]
  exact ⟨singleton_multicut_two_implies_deck S ht hc hp w hw,
    singleton_multicut_deck_implies_two S ht w hw⟩

/-- All local score premises are now constructed from an exact minimum and
structural split-system properties. No low-score oracle remains. -/
theorem multicut_local_scores (S U : SplitSystem α)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U) :
    ∃ s : LocalScores S U,
      s.sourceBinary = binaryMulticutScore S ∧ s.targetBinary = binaryMulticutScore U ∧
      s.sourceTernary = ternaryMulticutScore S ∧ s.targetTernary = ternaryMulticutScore U := by
  refine ⟨{
    sourceBinary := binaryMulticutScore S
    targetBinary := binaryMulticutScore U
    sourceTernary := ternaryMulticutScore S
    targetTernary := ternaryMulticutScore U
    source_binary_one := binary_multicut_one_iff S htS hcS hpS
    target_binary_one := binary_multicut_one_iff U htU hcU hpU
    binary_nonconstant := binary_multicut_lower_transfer S U htU
    ternary_lower := ternary_multicut_lower_transfer S U htU
    valid_witness := missing_deck_valid S U htU
    source_singleton := singleton_ternary_multicut_two_iff S htS hcS hS
    target_singleton := singleton_ternary_multicut_two_iff U htU hcU hU
  },rfl,rfl,rfl,rfl⟩

end MultistateParsimony
