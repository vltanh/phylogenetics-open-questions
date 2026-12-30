module

public import LocusQuartets.KingmanExchange

@[expose] public section

namespace LocusQuartets.Root

namespace Birth

/-- The mother of focal species i enters in slot i. Slot 4 contains all
copies of the daughter, including a mark exactly for the species in S. -/
def carriers (S i : ℕ) := 2^i ||| if S.testBit i then 16 else 0

def conflict (S a b : ℕ) := a.testBit 4 && b &&& S != 0

def maternal (S : ℕ) : Pattern := ⟨1,2,4,8,conflict S⟩

end Birth

/-- One daughter lineage enters above the duplicated subtree S, together
with one mother lineage per species. Other mothers may be unmarked. -/
def birth (S : ℕ) : Pattern :=
  ⟨Birth.carriers S 0, Birth.carriers S 1, Birth.carriers S 2, Birth.carriers S 3,
    Birth.conflict S⟩

namespace Birth

variable {a b i m S : ℕ}

theorem mem_carriers : i ∈ lineages (carriers S a) ↔
    i = a ∨ (i = 4 ∧ a ∈ lineages S) := by
  rw [carriers, lineages_union, Finset.mem_union,
    show lineages (2^a) = {a} by simp [lineages], Finset.mem_singleton, mem_lineages a S]
  split
  next h =>
    rw [show lineages 16 = {4} by decide +kernel, Finset.mem_singleton]
    simp only [h, and_true]
  next h =>
    rw [lineages_zero]
    simp [h]

theorem conflict_iff :
    conflict S a b = false ↔ (4 ∈ lineages a → Disjoint (lineages b) (lineages S)) := by
  rw [mem_lineages, bit_disjoint]
  simp [conflict]

def Clear (S a b : ℕ) : Prop :=
  (4 ∈ lineages a → Disjoint (lineages b) (lineages S)) ∧
  (4 ∈ lineages b → Disjoint (lineages a) (lineages S))

private theorem clear_carriers (hd : Disjoint (lineages a) (lineages b)) (hc : Clear S a b)
    (i : ℕ) : Disjoint (lineages a) (lineages (carriers S i)) ∨
      Disjoint (lineages b) (lineages (carriers S i)) := by
  by_cases h : Disjoint (lineages a) (lineages (carriers S i))
  · exact .inl h
  right
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h
  refine Finset.disjoint_left.mpr fun k hk hk' => ?_
  rcases mem_carriers.mp hj' with rfl | ⟨rfl,hS⟩ <;>
    rcases mem_carriers.mp hk' with rfl | ⟨rfl,hS'⟩
  · exact Finset.disjoint_left.mp hd hj hk
  · exact Finset.disjoint_left.mp (hc.2 hk) hj hS'
  · exact Finset.disjoint_left.mp (hc.1 hj) hk hS
  · exact Finset.disjoint_left.mp hd hj hk

theorem spec_birth (hd : Disjoint (lineages a) (lineages b)) :
    spec (birth S) a b = true ↔ Clear S a b := by
  simp only [spec_iff, birth, conflict_iff]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨clear_carriers hd h _,clear_carriers hd h _,
    clear_carriers hd h _,clear_carriers hd h _,h⟩⟩

theorem spec_maternal (hd : Disjoint (lineages a) (lineages b)) :
    spec (maternal S) a b = true ↔ Clear S a b := by
  have one (i : ℕ) : Disjoint (lineages a) {i} ∨ Disjoint (lineages b) {i} := by
    rw [Finset.disjoint_singleton_right,Finset.disjoint_singleton_right]
    exact or_iff_not_imp_left.mpr fun hi => Finset.disjoint_left.mp hd (not_not.mp hi)
  simp only [spec_iff, maternal, conflict_iff, show lineages 1 = {0} by decide +kernel,
    show lineages 2 = {1} by decide +kernel,show lineages 4 = {2} by decide +kernel,
    show lineages 8 = {3} by decide +kernel, one,true_and]
  rfl

def mothers : Pick := (0,1,2,3)

theorem slots (hm : lineages 31 ⊆ lineages m) :
    0 ∈ lineages m ∧ 1 ∈ lineages m ∧ 2 ∈ lineages m ∧ 3 ∈ lineages m ∧ 4 ∈ lineages m :=
  ⟨hm (by decide +kernel),hm (by decide +kernel),hm (by decide +kernel),
    hm (by decide +kernel),hm (by decide +kernel)⟩

theorem mothers_mem (hm : lineages 31 ⊆ lineages m) : mothers ∈ copies (birth S) m := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := slots hm
  simp only [mem_copies,birth,mothers,mem_carriers,h₀,h₁,h₂,h₃,true_or,and_self]

theorem mothers_only (hm : lineages 31 ⊆ lineages m) (u : Pick) :
    u ∈ copies (maternal S) m ↔ u = mothers := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := slots hm
  simp only [mem_copies,maternal,show lineages 1 = {0} by decide +kernel,
    show lineages 2 = {1} by decide +kernel,show lineages 4 = {2} by decide +kernel,
    show lineages 8 = {3} by decide +kernel,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_,hx⟩,⟨_,hy⟩,⟨_,hz⟩,⟨_,hw⟩⟩
    exact Prod.ext hx (Prod.ext hy (Prod.ext hz hw))
  · rintro rfl
    exact ⟨⟨h₀,rfl⟩,⟨h₁,rfl⟩,⟨h₂,rfl⟩,⟨h₃,rfl⟩⟩

end Birth
end LocusQuartets.Root
