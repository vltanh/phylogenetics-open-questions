module

public import EQSCherry.Defs

@[expose] public section

namespace EQSCherry
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

@[simp] theorem goodCount_zero (Q : List (Quartet α)) (x y : α) :
    goodCount Q x y = 0 ↔ ZeroGood Q x y := by
  simp [goodCount, ZeroGood, List.filter_eq_nil_iff]

@[simp] theorem mem_pull {U : Finset α} {f : α → β} {B : Finset β} {x : α} :
    x ∈ pull U f B ↔ x ∈ U ∧ f x ∈ B := by simp [pull]

@[simp] theorem mem_quotientSides {U : Finset α} {f : α → β}
    {S : Finset (Finset α)} {B : Finset β} :
    B ∈ quotientSides U f S ↔ B ⊆ U.image f ∧ pull U f B ∈ S := by
  simp [quotientSides]

theorem pull_injective {U : Finset α} {f : α → β} {B C : Finset β}
    (hB : B ⊆ U.image f) (hC : C ⊆ U.image f)
    (eq : pull U f B = pull U f C) : B = C := by
  ext y
  constructor <;> intro hy
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
    have : x ∈ pull U f C := eq ▸ mem_pull.mpr ⟨hx,hy⟩
    exact (mem_pull.mp this).2
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hC hy)
    have : x ∈ pull U f B := eq.symm ▸ mem_pull.mpr ⟨hx,hy⟩
    exact (mem_pull.mp this).2

@[simp] theorem pull_union (U : Finset α) (f : α → β) (B C : Finset β) :
    pull U f (B ∪ C) = pull U f B ∪ pull U f C := by
  ext x; simp; tauto

@[simp] theorem pull_complement (U : Finset α) (f : α → β) (B : Finset β) :
    pull U f (U.image f \ B) = U \ pull U f B := by
  ext x
  by_cases hx : x ∈ U
  · simp [hx, mem_image_of_mem f hx]
  · simp [hx]

@[simp] theorem pull_universe (U : Finset α) (f : α → β) :
    pull U f (U.image f) = U := by
  ext x; simp only [mem_pull]; exact ⟨And.left, fun hx => ⟨hx,mem_image_of_mem f hx⟩⟩

theorem image_pull {U : Finset α} {f : α → β} {B : Finset β}
    (hB : B ⊆ U.image f) : (pull U f B).image f = B := by
  ext y
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_pull.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
    exact mem_image.mpr ⟨x,mem_pull.mpr ⟨hx,hy⟩,rfl⟩

theorem pull_mono {U : Finset α} {f : α → β} {B C : Finset β}
    (h : B ⊆ C) : pull U f B ⊆ pull U f C := by
  intro x hx; exact mem_pull.mpr ⟨(mem_pull.mp hx).1,h (mem_pull.mp hx).2⟩

theorem BinarySystem.proper {U : Finset α} {S : Finset (Finset α)}
    (h : BinarySystem U S) {A : Finset α} (hA : A ∈ S) : A ≠ U := by
  intro eq
  have := h.nonempty _ (h.complement _ hA)
  simpa [eq] using this

/-- Three distinct members exhaust a three-element vertex partition. -/
theorem tripod_eq_three {U : Finset α} {S V : Finset (Finset α)}
    (hV : Tripod U S V) {A B C : Finset α}
    (a : A ∈ V) (b : B ∈ V) (c : C ∈ V)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) : V = {A,B,C} := by
  have sub : ({A,B,C} : Finset (Finset α)) ⊆ V := by
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
  have card : ({A,B,C} : Finset (Finset α)).card = 3 := by
    simp [ab,ac,bc]
  exact (eq_of_subset_of_card_le sub (by simpa only [card, hV.three] using (le_refl (3 : ℕ)))).symm

/-- Off-path branches force a leaf incident at an endpoint to occur in that pair. -/
theorem singleton_at_pair {U : Finset α} {S V : Finset (Finset α)}
    (hV : Tripod U S V) {x a b c d : α} (hx : {x} ∈ V)
    (hcd : c ≠ d) (endpoint : At V a b c d) : x = a ∨ x = b := by
  obtain ⟨A,hA,B,hB,C,hC,hab,hac,hbc,ha,hb,hc,hd⟩ := endpoint
  rw [tripod_eq_three hV hA hB hC hab hac hbc] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with eq | eq | eq
  · left
    have h : a = x := by simpa only [← eq, mem_singleton] using ha
    exact h.symm
  · right
    have h : b = x := by simpa only [← eq, mem_singleton] using hb
    exact h.symm
  · have : c = x := by simpa only [← eq, mem_singleton] using hc
    have : d = x := by simpa only [← eq, mem_singleton] using hd
    exact False.elim (hcd (by aesop))

theorem witness_distinct {U : Finset α} {S V W : Finset (Finset α)}
    (hV : Tripod U S V) (hW : Tripod U S W) {q : Quartet α}
    (h : Witness V W q) : q.Distinct := by
  obtain ⟨⟨A,hA,B,hB,C,hC,hab,hac,hbc,ha,hb,hc,hd⟩,
    ⟨D,hD,E,hE,F,hF,hde,hdf,hef,hc',hd',ha',hb'⟩⟩ := h
  have ab := hV.disjoint A hA B hB hab
  have ac := hV.disjoint A hA C hC hac
  have bc := hV.disjoint B hB C hC hbc
  have cd := hW.disjoint D hD E hE hde
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro eq
  · exact disjoint_left.mp ab (eq ▸ ha) hb
  · exact disjoint_left.mp ac (eq ▸ ha) hc
  · exact disjoint_left.mp ac (eq ▸ ha) hd
  · exact disjoint_left.mp bc (eq ▸ hb) hc
  · exact disjoint_left.mp bc (eq ▸ hb) hd
  · exact disjoint_left.mp cd (eq ▸ hc') hd'

theorem witness_separates {U : Finset α} {S V W : Finset (Finset α)}
    (hV : Tripod U S V) (hW : Tripod U S W) {q : Quartet α} {x y : α}
    (hx : {x} ∈ V) (hy : {y} ∈ W) (h : Connects V W q) : Separated q x y := by
  rcases h with h | h
  · have d := witness_distinct hV hW h
    exact Or.inl ⟨singleton_at_pair hV hx d.2.2.2.2.2 h.1,
      singleton_at_pair hW hy d.1 h.2⟩
  · have d := witness_distinct hW hV h
    exact Or.inr ⟨singleton_at_pair hW hy d.2.2.2.2.2 h.1,
      singleton_at_pair hV hx d.1 h.2⟩

end EQSCherry
