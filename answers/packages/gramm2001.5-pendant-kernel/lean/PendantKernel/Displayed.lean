module
public import PendantKernel.TreeMaps
@[expose] public section
namespace PendantKernel

theorem clade_two (T : Tree) (q : Finset Nat) (many : 2 ≤ (q ∩ (leaves T).toFinset).card) :
    ∃ C ∈ clades T, (q ∩ C).card = 2 := by
  induction T with
  | tip x =>
    have h : (q ∩ ({x} : Finset Nat)).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have m : 2 ≤ (q ∩ ({x} : Finset Nat)).card := by simpa [leaves] using many
    omega
  | fork A B hA hB =>
    by_cases left : 2 ≤ (q ∩ (leaves A).toFinset).card
    · obtain ⟨C,hC,hcard⟩ := hA left
      exact ⟨C,by simp [clades,hC],hcard⟩
    by_cases right : 2 ≤ (q ∩ (leaves B).toFinset).card
    · obtain ⟨C,hC,hcard⟩ := hB right
      exact ⟨C,by simp [clades,hC],hcard⟩
    have union : q ∩ (leaves (.fork A B)).toFinset =
        (q ∩ (leaves A).toFinset) ∪ (q ∩ (leaves B).toFinset) := by
      simp [leaves,Finset.inter_union_distrib_left]
    have upper : (q ∩ (leaves (.fork A B)).toFinset).card ≤ 2 := by
      rw [union]
      have h := Finset.card_union_le (q ∩ (leaves A).toFinset) (q ∩ (leaves B).toFinset)
      omega
    exact ⟨(leaves (.fork A B)).toFinset,by simp [clades],by omega⟩

theorem displayed_pair_exists (V : Finset Nat) (T : Tree) (validT : valid V T)
    (q : Finset Nat) (hq : q ∈ V.powersetCard 4) :
    ∃ s, s ⊆ q ∧ s.card = 2 ∧ apart T q s = true := by
  obtain ⟨qsub,qcard⟩ := Finset.mem_powersetCard.mp hq
  have many : 2 ≤ (q ∩ (leaves T).toFinset).card := by
    rw [validT.2,Finset.inter_eq_left.mpr qsub,qcard]
    omega
  obtain ⟨C,hC,hcard⟩ := clade_two T q many
  exact ⟨q ∩ C,Finset.inter_subset_left,hcard,(apart_iff T q _).mpr ⟨C,hC,Or.inl rfl⟩⟩

theorem clades_laminar (T : Tree) (nd : (leaves T).Nodup) (C D : Finset Nat)
    (hC : C ∈ clades T) (hD : D ∈ clades T) : C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  induction T with
  | tip x =>
    have hc : C = {x} := by simpa [clades] using hC
    have hd : D = {x} := by simpa [clades] using hD
    rw [hc,hd]
    exact Or.inl Finset.Subset.rfl
  | fork A B hA hB =>
    have nds := List.nodup_append.mp nd
    have dis : Disjoint (leaves A).toFinset (leaves B).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact nds.2.2 x (by simpa using hx) x (by simpa using hy) rfl
    have cross (X Y : Finset Nat) (hX : X ⊆ (leaves A).toFinset)
        (hY : Y ⊆ (leaves B).toFinset) : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Finset.disjoint_left.mp dis (hX hx) (hY hy)
    simp only [clades,List.mem_cons,List.mem_append] at hC hD
    rcases hC with rfl | hC | hC
    · exact Or.inr (Or.inl (clades_subset (.fork A B) D (by simpa [clades] using hD)))
    · rcases hD with rfl | hD | hD
      · exact Or.inl ((clades_subset A C hC).trans (by simp [leaves]))
      · exact hA nds.1 hC hD
      · exact Or.inr (Or.inr (cross C D (clades_subset A C hC) (clades_subset B D hD)))
    · rcases hD with rfl | hD | hD
      · exact Or.inl ((clades_subset B C hC).trans (by simp [leaves]))
      · exact Or.inr (Or.inr (cross D C (clades_subset A D hD) (clades_subset B C hC)).symm)
      · exact hB nds.2.1 hC hD

def SplitEquivalent (q A B : Finset Nat) : Prop := A = B ∨ A = q\B

theorem SplitEquivalent.symm {q A B : Finset Nat} (h : SplitEquivalent q A B)
    (hB : B ⊆ q) : SplitEquivalent q B A := by
  rcases h with heq | heq
  · exact Or.inl heq.symm
  · right
    rw [heq,complement_twice q B hB]

theorem SplitEquivalent.trans {q A B C : Finset Nat} (h : SplitEquivalent q A B)
    (k : SplitEquivalent q B C) (hC : C ⊆ q) : SplitEquivalent q A C := by
  rcases h with rfl | rfl
  · exact k
  · rcases k with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (complement_twice q C hC)

theorem two_laminar_equivalent (q A B : Finset Nat) (qcard : q.card = 4)
    (hA : A ⊆ q) (hB : B ⊆ q) (aCard : A.card = 2) (bCard : B.card = 2)
    (lam : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : SplitEquivalent q A B := by
  rcases lam with h | h | h
  · exact Or.inl (Finset.eq_of_subset_of_card_le h (by omega))
  · exact Or.inl (Finset.eq_of_subset_of_card_le h (by omega)).symm
  · have union : A ∪ B = q := Finset.eq_of_subset_of_card_le
      (Finset.union_subset hA hB) (by rw [Finset.card_union_of_disjoint h,aCard,bCard,qcard])
    right
    rw [← union]
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    have no : x ∈ A → x ∉ B := fun hx hy => Finset.disjoint_left.mp h hx hy
    aesop

theorem displayed_equivalent (V : Finset Nat) (T : Tree) (validT : valid V T)
    (q A B : Finset Nat) (qcard : q.card = 4) (hA : A ⊆ q) (hB : B ⊆ q)
    (aCard : A.card = 2) (bCard : B.card = 2)
    (apartA : apart T q A = true) (apartB : apart T q B = true) : SplitEquivalent q A B := by
  obtain ⟨C,hC,ca⟩ := (apart_iff T q A).mp apartA
  obtain ⟨D,hD,db⟩ := (apart_iff T q B).mp apartB
  have cc : (q ∩ C).card = 2 := by
    rcases ca with heq | heq
    · rw [heq,aCard]
    · rw [heq,Finset.card_sdiff_of_subset hA,qcard,aCard]
  have dc : (q ∩ D).card = 2 := by
    rcases db with heq | heq
    · rw [heq,bCard]
    · rw [heq,Finset.card_sdiff_of_subset hB,qcard,bCard]
  have lam : q ∩ C ⊆ q ∩ D ∨ q ∩ D ⊆ q ∩ C ∨ Disjoint (q ∩ C) (q ∩ D) := by
    rcases clades_laminar T validT.1 C D hC hD with h | h | h
    · exact Or.inl (Finset.inter_subset_inter Finset.Subset.rfl h)
    · exact Or.inr (Or.inl (Finset.inter_subset_inter Finset.Subset.rfl h))
    · exact Or.inr (Or.inr (h.mono Finset.inter_subset_right Finset.inter_subset_right))
  have eqv := two_laminar_equivalent q (q ∩ C) (q ∩ D) qcard
    Finset.inter_subset_left Finset.inter_subset_left cc dc lam
  have Crel : SplitEquivalent q (q ∩ C) A := ca
  have Drel : SplitEquivalent q (q ∩ D) B := db
  exact (Crel.symm hA).trans (eqv.trans Drel hB) hB

theorem same_displayed_iff (V : Finset Nat) (T : Tree) (validT : valid V T)
    (q s : Finset Nat) (qcard : q.card = 4) (ssub : s ⊆ q) (scard : s.card = 2)
    (displayed : apart T q s = true) (a b : Nat) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b) :
    (a ∈ s ↔ b ∈ s) ↔ apart T q {a,b} = true := by
  have pairSub : ({a,b} : Finset Nat) ⊆ q := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨ha,hb⟩
  have pairCard : ({a,b} : Finset Nat).card = 2 := by simp [hab]
  constructor
  · intro h
    rcases (same_pair_iff q s qcard scard ssub a b ha hb hab).mp h with heq | heq
    · simpa only [heq] using displayed
    · rw [heq,apart_complement T q {a,b} pairSub] at displayed
      exact displayed
  · intro h
    exact (same_pair_iff q s qcard scard ssub a b ha hb hab).mpr
      (displayed_equivalent V T validT q s {a,b} qcard ssub pairSub scard pairCard displayed h)

noncomputable def displayedTable (V : Finset Nat) (T : Tree) (validT : valid V T) : Table := fun q =>
  if h : q ∈ V.powersetCard 4 then Classical.choose (displayed_pair_exists V T validT q h) else ∅

theorem displayedTable_spec (V : Finset Nat) (T : Tree) (validT : valid V T)
    (q : Finset Nat) (hq : q ∈ V.powersetCard 4) :
    displayedTable V T validT q ⊆ q ∧ (displayedTable V T validT q).card = 2 ∧
      apart T q (displayedTable V T validT q) = true := by
  classical
  simpa only [displayedTable,dif_pos hq] using
    Classical.choose_spec (displayed_pair_exists V T validT q hq)

end PendantKernel
