module
public import QuartetApprox.TreeWordPredict
public import QuartetApprox.TreeWordAnchorClass
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram

structure Layout (K b : Nat) where
  slot : Fin 32 → Fin (K+1)
  saved : Fin 7 ⊕ Fin b → Fin (K+1)

def Layout.core {K b : Nat} (l : Layout K b) (i : Fin 7) := l.saved (.inl i)
def Layout.anchor {K b : Nat} (l : Layout K b) (i : Fin b) := l.saved (.inr i)
def Layout.profile {K b : Nat} (l : Layout K b) := l.core 0
def Layout.current {K b : Nat} (l : Layout K b) := l.core 1
def Layout.flag {K b : Nat} (l : Layout K b) := l.core 2
def Layout.location {K b : Nat} (l : Layout K b) := l.core 3
def Layout.one {K b : Nat} (l : Layout K b) := l.core 4
def Layout.two {K b : Nat} (l : Layout K b) := l.core 5
def Layout.acc {K b : Nat} (l : Layout K b) := l.core 6
def Layout.correction {K b : Nat} (l : Layout K b) : TreeWordCorrection.Layout K :=
  ⟨l.current,l.location,fun i => l.slot (![29,30,31] i)⟩

structure WellFormed {K b : Nat} (l : Layout K b) : Prop where
  slot_injective : Function.Injective l.slot
  saved_injective : Function.Injective l.saved
  outside : ∀ i j,l.saved i≠l.slot j

theorem WellFormed.core_ne {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i j : Fin 7) (hne : i≠j) : l.core i≠l.core j :=
  h.saved_injective.ne (fun he => hne (Sum.inl.inj he))
theorem WellFormed.anchor_core_ne {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i : Fin b) (j : Fin 7) : l.anchor i≠l.core j := h.saved_injective.ne (by intro he; cases he)
theorem WellFormed.core_outside {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i : Fin 7) (j : Fin 32) : l.core i≠l.slot j := h.outside (.inl i) j
theorem WellFormed.anchor_outside {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i : Fin b) (j : Fin 32) : l.anchor i≠l.slot j := h.outside (.inr i) j

theorem clean_of_outside {K b : Nat} (l : Layout K b) (i : Fin (K+1))
    (hloc : i≠l.location) (hout : ∀ j,i≠l.slot j) : i∉TreeWordCorrection.writes l.correction := by
  simp only [TreeWordCorrection.writes,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,not_or]
  refine ⟨hloc,?_⟩
  rintro ⟨j,hj⟩
  exact hout (![29,30,31] j) hj.symm

theorem correction_valid {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (sources : List (TreeWordCorrection.EditSource K))
    (clean : ∀ s∈sources,s.1≠l.location ∧ s.2≠l.location ∧
      (∀ j,s.1≠l.slot j) ∧ ∀ j,s.2≠l.slot j) :
    TreeWordCorrection.WellFormed l.correction sources := by
  refine ⟨?_,?_,?_,?_⟩
  · exact h.slot_injective.comp (by decide : Function.Injective (fun i : Fin 3 => (![29,30,31] i : Fin 32)))
  · intro i; exact h.core_outside 3 _
  · exact clean_of_outside l l.current (h.core_ne 1 3 (by decide)) (h.core_outside 1)
  · intro s hs
    have hc := clean s hs
    exact ⟨clean_of_outside l s.1 hc.1 hc.2.2.1,clean_of_outside l s.2 hc.2.1 hc.2.2.2⟩

theorem anchor_valid {K b : Nat} (l : Layout K b) (h : WellFormed l) (e : Finset Nat) :
    TreeWordCorrection.WellFormed l.correction (TreeWordAnchorClass.sources l.anchor l.one l.two e) := by
  apply correction_valid l h
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  refine ⟨h.anchor_core_ne i 3,?_,h.anchor_outside i,?_⟩
  · split
    · exact h.core_ne 4 3 (by decide)
    · exact h.core_ne 5 3 (by decide)
  · intro j
    split
    · exact h.core_outside 4 j
    · exact h.core_outside 5 j

end QuartetApprox.TreeWordClasses
