module

public import LocusQuartets.RootBirth
public import LocusQuartets.KingmanDecorate

@[expose] public section

namespace LocusQuartets.Root.Birth

/-- Physical gene labels distinguish the two loci. Even labels are
maternal and odd labels are daughter copies of the same species. -/
def mat (i : ℕ) := 2*i
def dau (i : ℕ) := 2*i + 1

def affected (m S : ℕ) := (lineages m ∩ lineages S).erase 4
def maternalLabels (S : ℕ) := (lineages S).image mat
def daughterLabels (S : ℕ) := (lineages S).image dau
def daughterMask (m S : ℕ) := lineages.symm ((affected m S).image dau)

def physicalCopies (S i : ℕ) : Finset ℕ :=
  if i ∈ lineages S then {mat i,dau i} else {mat i}

/-- Every copy below the daughter locus is paralogous to every affected
maternal copy, including those of species outside the quartet. -/
def paralog (S a b : ℕ) : Bool :=
  decide (¬ Disjoint (lineages a) (daughterLabels S) ∧
    ¬ Disjoint (lineages b) (maternalLabels S))

def physical (S : ℕ) : Pattern :=
  ⟨lineages.symm (physicalCopies S 0), lineages.symm (physicalCopies S 1),
   lineages.symm (physicalCopies S 2), lineages.symm (physicalCopies S 3), paralog S⟩

variable {a b i j m S : ℕ}

theorem mat_ne_dau (i j : ℕ) : mat i ≠ dau j := by unfold mat dau; omega

theorem mat_inj : Function.Injective mat := by
  intro i j h
  unfold mat at h
  omega

theorem dau_inj : Function.Injective dau := by
  intro i j h
  unfold dau at h
  omega

theorem loci_disjoint (S : ℕ) : Disjoint (daughterLabels S) (maternalLabels S) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hk'
  exact mat_ne_dau j i he

theorem mem_physicalCopies :
    j ∈ physicalCopies S i ↔ j = mat i ∨ j = dau i ∧ i ∈ lineages S := by
  rw [physicalCopies]
  split
  next h => simp only [Finset.mem_insert, Finset.mem_singleton, h, and_true]
  next h => simp only [Finset.mem_singleton,h,and_false,or_false]

theorem physical_small (S : ℕ) : SmallCarriers (physical S) := by
  intro i
  have h (m : ℕ) : present (2^i) m = if i ∈ lineages m then 1 else 0 := by
    rw [← present_single]
    simp only [present, Nat.and_comm (2^i)]
  simp only [colors,physical,h,Equiv.apply_symm_apply,mem_physicalCopies,mat,dau]
  split_ifs <;> omega

private theorem no_shared (hd : Disjoint (lineages a) (lineages b))
    (hab : paralog S a b = false) (hba : paralog S b a = false) (i : ℕ) :
    Disjoint (lineages a) (physicalCopies S i) ∨
    Disjoint (lineages b) (physicalCopies S i) := by
  by_cases h : Disjoint (lineages a) (physicalCopies S i)
  · exact .inl h
  right
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
  refine Finset.disjoint_left.mpr fun k hk hk' => ?_
  have ha (x y : ℕ) (hn : paralog S x y = false)
      (hx : dau i ∈ lineages x) (hy : mat i ∈ lineages y) (hi : i ∈ lineages S) : False := by
    have he : paralog S x y = true :=
      decide_eq_true ⟨Finset.not_disjoint_iff.mpr
        ⟨_,hx,Finset.mem_image_of_mem dau hi⟩,Finset.not_disjoint_iff.mpr
        ⟨_,hy,Finset.mem_image_of_mem mat hi⟩⟩
    exact Bool.false_ne_true (hn.symm.trans he)
  rcases mem_physicalCopies.mp hj' with rfl|⟨rfl,hS⟩ <;>
    rcases mem_physicalCopies.mp hk' with rfl|⟨rfl,hS'⟩
  · exact Finset.disjoint_left.mp hd hj hk
  · exact ha _ _ hba hk hj hS'
  · exact ha _ _ hab hj hk hS
  · exact Finset.disjoint_left.mp hd hj hk

/-- The physical tag at a fork tests exactly for a paralog pair
straddling its child clades. -/
theorem spec_physical (hd : Disjoint (lineages a) (lineages b)) :
    spec (physical S) a b = true ↔ paralog S a b = false ∧ paralog S b a = false := by
  simp only [spec_iff,physical,Equiv.apply_symm_apply]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨no_shared hd h.1 h.2 _,no_shared hd h.1 h.2 _,
    no_shared hd h.1 h.2 _,no_shared hd h.1 h.2 _,h⟩⟩

end LocusQuartets.Root.Birth
