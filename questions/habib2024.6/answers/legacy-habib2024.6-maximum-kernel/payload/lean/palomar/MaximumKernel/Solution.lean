import Mathlib

-- Generated from the reviewed proof library.


/-! Literal cluster and edge-split representations; the empty cluster is retained
as a harmless sentinel. All restrictions are intersections of actual clusters. -/
set_option autoImplicit false

namespace MaximumKernelChallenge
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Set (Finset α)

def Laminar (C D : Finset α) : Prop :=
  Disjoint C D ∨ C ⊆ D ∨ D ⊆ C

structure Hierarchy (X : Finset α) (H : Family α) : Prop where
  supported : ∀ C ∈ H, C ⊆ X
  empty_mem : (∅ : Finset α) ∈ H
  full_mem : X ∈ H
  singleton_mem : ∀ x ∈ X, ({x} : Finset α) ∈ H
  laminar : ∀ C ∈ H, ∀ D ∈ H, Laminar C D

def trace (H : Family α) (S : Finset α) : Family α :=
  {C | ∃ B ∈ H, B ∩ S = C}

def cuts (U : Finset α) (H : Family α) : Family α :=
  {C | C ∈ H ∨ ∃ B ∈ H, U \ B = C}

def cutTrace (U : Finset α) (H : Family α) (S : Finset α) : Family α :=
  trace (cuts U H) S

def join (U : Finset α) (H K : Family α) : Family α :=
  {C | C ∈ H ∨ C ∈ K ∨ C = U}

/-- Orient every edge split away from `a`, then restrict to the original taxa. -/
def rootOn (U : Finset α) (H : Family α) (a : α) (X : Finset α) : Family α :=
  trace {C | C ∈ cuts U H ∧ a ∉ C} X

variable {I : Type*} [Fintype I]

def loss (D : I → Finset α) : ℕ := ∑ i, (D i).card

def RootFeasible (X : Finset α) (P : I → Family α) (D : I → Finset α) : Prop :=
  (∀ i, D i ⊆ X) ∧ ∃ H, Hierarchy X H ∧
    ∀ i, trace H (X \ D i) = trace (P i) (X \ D i)

def KernelFeasible (U : Finset α) (P : I → Family α) (q : ℕ)
    (D : I → Finset α) : Prop :=
  (∀ i, D i ⊆ U) ∧ (∀ i, q ≤ (U \ D i).card) ∧
    ∃ H, Hierarchy U H ∧
      ∀ i, cutTrace U H (U \ D i) = cutTrace U (P i) (U \ D i)

def RootBudget (X : Finset α) (P : I → Family α) (b : ℕ) : Prop :=
  ∃ D, RootFeasible X P D ∧ loss D ≤ b

def rootedAtProfile (U : Finset α) (P : I → Family α) (a : α) : I → Family α :=
  fun i => rootOn U (P i) a (U \ {a})

def KernelBudget (U : Finset α) (P : I → Family α) (q b : ℕ) : Prop :=
  ∃ D, KernelFeasible U P q D ∧ loss D ≤ b

def RootOptimum (X : Finset α) (P : I → Family α) (m : ℕ) : Prop :=
  RootBudget X P m ∧ ∀ b, RootBudget X P b → m ≤ b

def KernelOptimum (U : Finset α) (P : I → Family α) (q m : ℕ) : Prop :=
  KernelBudget U P q m ∧ ∀ b, KernelBudget U P q b → m ≤ b

end MaximumKernelChallenge


set_option autoImplicit false

namespace MaximumKernelChallenge
open Finset

variable {α : Type*} [DecidableEq α]

theorem laminar_inter {C D S : Finset α} (h : Laminar C D) :
    Laminar (C ∩ S) (D ∩ S) := by
  rcases h with h | h | h
  · exact Or.inl (h.mono Finset.inter_subset_left Finset.inter_subset_left)
  · exact Or.inr (Or.inl (Finset.inter_subset_inter_right h))
  · exact Or.inr (Or.inr (Finset.inter_subset_inter_right h))

theorem trace_trace (H : Family α) {X S : Finset α} (h : S ⊆ X) :
    trace (trace H X) S = trace H S := by
  have hi (B : Finset α) : (B ∩ X) ∩ S = B ∩ S := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · tauto
    · intro hx; exact ⟨⟨hx.1, h hx.2⟩, hx.2⟩
  ext C
  constructor
  · rintro ⟨B, ⟨A, hA, rfl⟩, hB⟩
    exact ⟨A, hA, (hi A).symm.trans hB⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B ∩ X, ⟨B, hB, rfl⟩, hi B⟩

theorem hierarchy_trace {X S : Finset α} {H : Family α}
    (hH : Hierarchy X H) (hS : S ⊆ X) : Hierarchy S (trace H S) := by
  constructor
  · rintro C ⟨B, hB, rfl⟩; exact Finset.inter_subset_right
  · exact ⟨∅, hH.empty_mem, by simp⟩
  · exact ⟨X, hH.full_mem, Finset.inter_eq_right.mpr hS⟩
  · intro x hx
    exact ⟨{x}, hH.singleton_mem x (hS hx), by simp [hx]⟩
  · rintro C ⟨B, hB, rfl⟩ D ⟨E, hE, rfl⟩
    exact laminar_inter (hH.laminar B hB E hE)

theorem hierarchy_join {X A : Finset α} {H K : Family α}
    (hX : Hierarchy X H) (hA : Hierarchy A K) (hd : Disjoint X A) :
    Hierarchy (X ∪ A) (join (X ∪ A) H K) := by
  have hs : ∀ C ∈ join (X ∪ A) H K, C ⊆ X ∪ A := by
    intro C hC
    rcases hC with hC | hC | rfl
    · exact (hX.supported C hC).trans Finset.subset_union_left
    · exact (hA.supported C hC).trans Finset.subset_union_right
    · exact Finset.Subset.refl _
  refine ⟨hs, Or.inl hX.empty_mem, Or.inr (Or.inr rfl), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (hX.singleton_mem x hx)
    · exact Or.inr (Or.inl (hA.singleton_mem x hx))
  · intro C hC D hD
    have hCs := hs C hC
    have hDs := hs D hD
    rcases hC with hC | hC | rfl <;> rcases hD with hD | hD | rfl
    · exact hX.laminar C hC D hD
    · exact Or.inl (hd.mono (hX.supported C hC) (hA.supported D hD))
    · exact Or.inr (Or.inl hCs)
    · exact Or.inl (hd.symm.mono (hA.supported C hC) (hX.supported D hD))
    · exact hA.laminar C hC D hD
    · exact Or.inr (Or.inl hCs)
    · exact Or.inr (Or.inr hDs)
    · exact Or.inr (Or.inr hDs)
    · exact Or.inr (Or.inl (Finset.Subset.refl _))

/-- Two splits oriented away from one taxon are laminar. -/
theorem oriented_laminar {U : Finset α} {H : Family α}
    (hH : Hierarchy U H) {a : α} (ha : a ∈ U) {C D : Finset α}
    (hC : C ∈ cuts U H) (hD : D ∈ cuts U H) (haC : a ∉ C) (haD : a ∉ D) :
    Laminar C D := by
  rcases hC with hC | ⟨B, hB, rfl⟩
  · rcases hD with hD | ⟨E, hE, rfl⟩
    · exact hH.laminar C hC D hD
    · have haE : a ∈ E := by
        by_contra h; exact haD (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      rcases hH.laminar C hC E hE with hd | h | h
      · right; left
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hH.supported C hC hx,
          fun he => Finset.disjoint_left.mp hd hx he⟩
      · left
        apply Finset.disjoint_left.mpr
        intro x hx he
        exact (Finset.mem_sdiff.mp he).2 (h hx)
      · exact False.elim (haC (h haE))
  · have haB : a ∈ B := by
      by_contra h; exact haC (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    rcases hD with hD | ⟨E, hE, rfl⟩
    · rcases hH.laminar B hB D hD with hd | h | h
      · right; right
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hH.supported D hD hx,
          fun hb => Finset.disjoint_left.mp hd hb hx⟩
      · exact False.elim (haD (h haB))
      · left
        apply Finset.disjoint_left.mpr
        intro x hx hd
        exact (Finset.mem_sdiff.mp hx).2 (h hd)
    · have haE : a ∈ E := by
        by_contra h; exact haD (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      rcases hH.laminar B hB E hE with hd | h | h
      · exact False.elim (Finset.disjoint_left.mp hd haB haE)
      · right; right
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hu, he⟩
        exact Finset.mem_sdiff.mpr ⟨hu, fun hb => he (h hb)⟩
      · right; left
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hu, hb⟩
        exact Finset.mem_sdiff.mpr ⟨hu, fun he => hb (h he)⟩

theorem hierarchy_rootOn {U X : Finset α} {H : Family α}
    (hH : Hierarchy U H) (hX : X ⊆ U) {a : α} (ha : a ∈ U) (haX : a ∉ X) :
    Hierarchy X (rootOn U H a X) := by
  constructor
  · rintro C ⟨B, hB, rfl⟩; exact Finset.inter_subset_right
  · exact ⟨∅, ⟨Or.inl hH.empty_mem, by simp⟩, by simp⟩
  · refine ⟨U \ {a}, ⟨Or.inr ⟨{a}, hH.singleton_mem a ha, rfl⟩, by simp⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · tauto
    · intro hx
      exact ⟨⟨hX hx, fun he => haX (he ▸ hx)⟩, hx⟩
  · intro x hx
    have hax : a ≠ x := by intro h; exact haX (h.symm ▸ hx)
    refine ⟨{x}, ⟨Or.inl (hH.singleton_mem x (hX hx)), by simp [hax]⟩, ?_⟩
    simp [hx]
  · rintro C ⟨B, ⟨hB, haB⟩, rfl⟩ D ⟨E, ⟨hE, haE⟩, rfl⟩
    exact laminar_inter (oriented_laminar hH ha hB hE haB haE)

theorem trace_rootOn (U X : Finset α) (H : Family α) (a : α)
    {S : Finset α} (hS : S ⊆ X) :
    trace (rootOn U H a X) S = rootOn U H a S :=
  trace_trace _ hS

/-- Equality of restricted unrooted trees preserves their rooting at a retained leaf. -/
theorem rootOn_of_cutTrace {U S V : Finset α} {H K : Family α} {a : α}
    (ha : a ∈ S) (hV : V ⊆ S)
    (h : cutTrace U H S = cutTrace U K S) : rootOn U H a V = rootOn U K a V := by
  have one {H K : Family α} (heq : cutTrace U H S = cutTrace U K S) :
      rootOn U H a V ⊆ rootOn U K a V := by
    rintro C ⟨B, ⟨hB, haB⟩, hBC⟩
    have hb : B ∩ S ∈ cutTrace U H S := ⟨B, hB, rfl⟩
    rw [heq] at hb
    obtain ⟨E, hE, hEB⟩ := hb
    have hae : a ∉ E := by
      intro hae
      have hae' : a ∈ E ∩ S := Finset.mem_inter.mpr ⟨hae, ha⟩
      rw [hEB] at hae'
      exact haB (Finset.mem_inter.mp hae').1
    refine ⟨E, ⟨hE, hae⟩, ?_⟩
    have eqi : E ∩ V = B ∩ V := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨he, hv⟩
        have hh : x ∈ E ∩ S := Finset.mem_inter.mpr ⟨he, hV hv⟩
        rw [hEB] at hh
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hh).1, hv⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hb, hv⟩
        have hh : x ∈ B ∩ S := Finset.mem_inter.mpr ⟨hb, hV hv⟩
        rw [← hEB] at hh
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hh).1, hv⟩
    exact eqi.trans hBC
  exact Set.Subset.antisymm (one h) (one h.symm)

theorem rootOn_join {X A V : Finset α} {H K : Family α}
    (hH : Hierarchy X H) (hK : Hierarchy A K) (hd : Disjoint X A)
    (hV : V ⊆ X) {a : α} (ha : a ∈ A) :
    rootOn (X ∪ A) (join (X ∪ A) H K) a V = trace H V := by
  have hanX : a ∉ X := fun hx => Finset.disjoint_left.mp hd hx ha
  have haU : a ∈ X ∪ A := Finset.mem_union_right _ ha
  have empty_trace : (∅ : Finset α) ∈ trace H V := ⟨∅, hH.empty_mem, by simp⟩
  have full_trace : V ∈ trace H V := ⟨X, hH.full_mem, Finset.inter_eq_right.mpr hV⟩
  have disj (B : Finset α) (hb : B ∈ K) : Disjoint B V :=
    hd.symm.mono (hK.supported B hb) hV
  ext C
  constructor
  · rintro ⟨B, ⟨hB, haB⟩, hBC⟩
    rcases hB with hB | ⟨E, hE, rfl⟩
    · rcases hB with hB | hB | rfl
      · exact ⟨B, hB, hBC⟩
      · have he : B ∩ V = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disj B hB)
        exact hBC ▸ (he.symm ▸ empty_trace)
      · exact False.elim (haB haU)
    · rcases hE with hE | hE | rfl
      · have hae : a ∉ E := fun he => hanX (hH.supported E hE he)
        exact False.elim (haB (Finset.mem_sdiff.mpr ⟨haU, hae⟩))
      · have he : ((X ∪ A) \ E) ∩ V = V := by
          ext x
          constructor
          · exact fun hx => (Finset.mem_inter.mp hx).2
          · intro hx
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_left _ (hV hx),
                fun he => Finset.disjoint_left.mp (disj E hE) he hx⟩, hx⟩
        exact hBC ▸ (he.symm ▸ full_trace)
      · have he : ((X ∪ A) \ (X ∪ A)) ∩ V = ∅ := by simp
        exact hBC ▸ (he.symm ▸ empty_trace)
  · rintro ⟨B, hB, hBC⟩
    exact ⟨B, ⟨Or.inl (Or.inl hB), fun hb => hanX (hH.supported B hB hb)⟩, hBC⟩

/-- Join and leaf restriction commute when all anchors are retained. -/
theorem join_trace_congr {X A V : Finset α} {H J K : Family α}
    (hH : Hierarchy X H) (hJ : Hierarchy X J) (hK : Hierarchy A K)
    (hd : Disjoint X A) (hV : V ⊆ X) (h : trace H V = trace J V) :
    trace (join (X ∪ A) H K) (V ∪ A) =
      trace (join (X ∪ A) J K) (V ∪ A) := by
  have old (B : Finset α) (hB : B ⊆ X) : B ∩ (V ∪ A) = B ∩ V := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hb, hv | ha⟩
      · exact ⟨hb, hv⟩
      · exact False.elim (Finset.disjoint_left.mp hd (hB hb) ha)
    · intro hx; exact ⟨hx.1, Or.inl hx.2⟩
  have one {H J : Family α} (hsH : Hierarchy X H) (hsJ : Hierarchy X J)
      (heq : trace H V = trace J V) :
      trace (join (X ∪ A) H K) (V ∪ A) ⊆ trace (join (X ∪ A) J K) (V ∪ A) := by
    rintro C ⟨B, hB, hBC⟩
    rcases hB with hB | hB | rfl
    · have hb : B ∩ V ∈ trace H V := ⟨B, hB, rfl⟩
      rw [heq] at hb
      obtain ⟨E, hE, hEB⟩ := hb
      refine ⟨E, Or.inl hE, ?_⟩
      exact (old E (hsJ.supported E hE)).trans
        (hEB.trans ((old B (hsH.supported B hB)).symm.trans hBC))
    · exact ⟨B, Or.inr (Or.inl hB), hBC⟩
    · exact ⟨X ∪ A, Or.inr (Or.inr rfl), hBC⟩
  exact Set.Subset.antisymm (one hH hJ h) (one hJ hH h.symm)

theorem cutTrace_of_trace {U S : Finset α} {H K : Family α}
    (hS : S ⊆ U) (h : trace H S = trace K S) : cutTrace U H S = cutTrace U K S := by
  have comp (B : Finset α) : (U \ B) ∩ S = S \ (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hx; exact ⟨hx.2, fun hb => hx.1.2 hb.1⟩
    · intro hx
      exact ⟨⟨hS hx.1, fun hb => hx.2 ⟨hb, hx.1⟩⟩, hx.1⟩
  have one {H K : Family α} (heq : trace H S = trace K S) :
      cutTrace U H S ⊆ cutTrace U K S := by
    rintro C ⟨B, hB, hBC⟩
    rcases hB with hB | ⟨E, hE, rfl⟩
    · have hb : B ∩ S ∈ trace K S := heq ▸ ⟨B, hB, rfl⟩
      obtain ⟨E, hE, hEB⟩ := hb
      exact ⟨E, Or.inl hE, hEB.trans hBC⟩
    · have he : E ∩ S ∈ trace K S := heq ▸ ⟨E, hE, rfl⟩
      obtain ⟨F, hF, hFE⟩ := he
      refine ⟨U \ F, Or.inr ⟨F, hF, rfl⟩, ?_⟩
      rw [comp F, hFE, ← comp E]
      exact hBC
  exact Set.Subset.antisymm (one h) (one h.symm)

/-- A cut family contains both sides of each split. -/
theorem cuts_complement {U C : Finset α} {H : Family α}
    (hH : ∀ B ∈ H, B ⊆ U) (hC : C ∈ cuts U H) : U \ C ∈ cuts U H := by
  rcases hC with hC | ⟨B, hB, rfl⟩
  · exact Or.inr ⟨C, hC, rfl⟩
  · rw [Finset.sdiff_sdiff_eq_self (hH B hB)]
    exact Or.inl hB

/-- The sides oriented away from one taxon determine the entire restricted
split family: the other sides are their complements in the retained set. -/
theorem cutTrace_of_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : ∀ B ∈ H, B ⊆ U) (hK : ∀ B ∈ K, B ⊆ U) (hS : S ⊆ U)
    (h : rootOn U H a (S \ {a}) = rootOn U K a (S \ {a})) :
    cutTrace U H S = cutTrace U K S := by
  have without (B : Finset α) (haB : a ∉ B) :
      B ∩ (S \ {a}) = B ∩ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hx; exact ⟨hx.1, hx.2.1⟩
    · intro hx
      exact ⟨hx.1, hx.2, fun hxa => haB (hxa ▸ hx.1)⟩
  have comp (B : Finset α) : (U \ B) ∩ S = S \ (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hx; exact ⟨hx.2, fun hb => hx.1.2 hb.1⟩
    · intro hx
      exact ⟨⟨hS hx.1, fun hb => hx.2 ⟨hb, hx.1⟩⟩, hx.1⟩
  have one {H K : Family α}
      (hsH : ∀ B ∈ H, B ⊆ U) (hsK : ∀ B ∈ K, B ⊆ U)
      (heq : rootOn U H a (S \ {a}) = rootOn U K a (S \ {a})) :
      cutTrace U H S ⊆ cutTrace U K S := by
    have oriented {B : Finset α} (hB : B ∈ cuts U H) (haB : a ∉ B) :
        ∃ E ∈ cuts U K, E ∩ S = B ∩ S := by
      have hb : B ∩ (S \ {a}) ∈ rootOn U H a (S \ {a}) :=
        ⟨B, ⟨hB, haB⟩, rfl⟩
      rw [heq] at hb
      obtain ⟨E, ⟨hE, haE⟩, hEB⟩ := hb
      exact ⟨E, hE, (without E haE).symm.trans (hEB.trans (without B haB))⟩
    rintro C ⟨B, hB, hBC⟩
    by_cases haB : a ∈ B
    · have haBc : a ∉ U \ B := fun hb => (Finset.mem_sdiff.mp hb).2 haB
      obtain ⟨E, hE, hEB⟩ := oriented (cuts_complement hsH hB) haBc
      refine ⟨U \ E, cuts_complement hsK hE, ?_⟩
      calc
        (U \ E) ∩ S = S \ (E ∩ S) := comp E
        _ = S \ ((U \ B) ∩ S) := congrArg (fun D => S \ D) hEB
        _ = S \ (S \ (B ∩ S)) := by rw [comp B]
        _ = B ∩ S := Finset.sdiff_sdiff_eq_self Finset.inter_subset_right
        _ = C := hBC
    · obtain ⟨E, hE, hEB⟩ := oriented hB haB
      exact ⟨E, hE, hEB.trans hBC⟩
  exact Set.Subset.antisymm (one hH hK h) (one hK hH h.symm)

/-- Equality of unrooted restrictions is equivalent to equality of their
outgroup-rooted restrictions whenever that outgroup is retained. -/
theorem cutTrace_eq_iff_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U H S = cutTrace U K S ↔
      rootOn U H a (S \ {a}) = rootOn U K a (S \ {a}) := by
  constructor
  · exact rootOn_of_cutTrace ha Finset.sdiff_subset
  · exact cutTrace_of_rootOn hH.supported hK.supported hS

theorem cutTrace_eq_iff_trace_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U H S = cutTrace U K S ↔
      trace (rootOn U H a (U \ {a})) (S \ {a}) =
        trace (rootOn U K a (U \ {a})) (S \ {a}) := by
  rw [trace_rootOn U (U \ {a}) H a (Finset.sdiff_subset_sdiff_left {a} hS),
    trace_rootOn U (U \ {a}) K a (Finset.sdiff_subset_sdiff_left {a} hS)]
  exact cutTrace_eq_iff_rootOn hH hK hS ha

/-- Rooting at an outgroup and reattaching its singleton clade is a literal
roundtrip on all split restrictions retaining that outgroup. -/
theorem outgroup_roundtrip {U S : Finset α} {H : Family α} {a : α}
    (hH : Hierarchy U H) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U
      (join U (rootOn U H a (U \ {a})) (trace H {a})) S = cutTrace U H S := by
  have haU : a ∈ U := hS ha
  have hsingle : ({a} : Finset α) ⊆ U := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ haU
  have hU : (U \ {a}) ∪ {a} = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (hx | hxa)
      · exact hx.1
      · exact hxa.symm ▸ haU
    · intro hx
      by_cases hxa : x = a
      · exact Or.inr hxa
      · exact Or.inl ⟨hx, hxa⟩
  have hd : Disjoint (U \ {a}) ({a} : Finset α) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxa
    exact (Finset.mem_sdiff.mp hx).2 hxa
  have hR : Hierarchy (U \ {a}) (rootOn U H a (U \ {a})) :=
    hierarchy_rootOn hH Finset.sdiff_subset haU (by simp)
  have hA : Hierarchy ({a} : Finset α) (trace H {a}) :=
    hierarchy_trace hH hsingle
  have hJ : Hierarchy U (join U (rootOn U H a (U \ {a})) (trace H {a})) := by
    simpa only [hU] using hierarchy_join hR hA hd
  apply cutTrace_of_rootOn hJ.supported hH.supported hS
  have hr := rootOn_join hR hA hd (Finset.sdiff_subset_sdiff_left {a} hS)
    (a := a) (by simp : a ∈ ({a} : Finset α))
  rw [hU] at hr
  exact hr.trans (trace_rootOn U (U \ {a}) H a (Finset.sdiff_subset_sdiff_left {a} hS))

end MaximumKernelChallenge


set_option autoImplicit false

namespace MaximumKernelChallenge
open Finset
open scoped BigOperators

variable {α I : Type*} [DecidableEq α] [Fintype I]

theorem common_anchor (A : Finset α) (D : I → Finset α) (h : loss D < A.card) :
    ∃ a ∈ A, ∀ i, a ∉ D i := by
  classical
  by_contra hn
  have hc : A ⊆ Finset.univ.biUnion D := by
    intro a ha
    have he : ∃ i, a ∈ D i := by
      by_contra he
      apply hn
      exact ⟨a, ha, fun i hi => he ⟨i, hi⟩⟩
    obtain ⟨i, hi⟩ := he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hb : (Finset.univ.biUnion D).card ≤ loss D := by
    simpa [loss] using (Finset.card_biUnion_le (s := Finset.univ) (t := D))
  exact (Nat.not_le_of_lt h) ((Finset.card_le_card hc).trans hb)

theorem projected_loss_le (X : Finset α) (D : I → Finset α) :
    loss (fun i => D i ∩ X) ≤ loss D := by
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.card_le_card Finset.inter_subset_left

theorem pad_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} (hq : q ≤ A.card) {D : I → Finset α} (hD : RootFeasible X P D) :
    KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D := by
  rcases hD with ⟨hDX, H, hH, hagree⟩
  have mask (i : I) : (X ∪ A) \ D i = (X \ D i) ∪ A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | ha, hn⟩
      · exact Or.inl ⟨hx, hn⟩
      · exact Or.inr ha
    · rintro (⟨hx, hn⟩ | ha)
      · exact ⟨Or.inl hx, hn⟩
      · exact ⟨Or.inr ha, fun hh => Finset.disjoint_left.mp hd (hDX i hh) ha⟩
  refine ⟨fun i => (hDX i).trans Finset.subset_union_left, ?_,
    join (X ∪ A) H K, hierarchy_join hH hK hd, ?_⟩
  · intro i
    rw [mask i]
    exact hq.trans (Finset.card_le_card Finset.subset_union_right)
  · intro i
    rw [mask i]
    apply cutTrace_of_trace
    · exact Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)
    · exact join_trace_congr hH (hP i) hK hd Finset.sdiff_subset (hagree i)

/-- Decode a padded solution below the anchor budget using a genuinely retained leaf. -/
theorem decode_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hb : loss D < A.card) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) ≤ loss D := by
  obtain ⟨a, ha, hai⟩ := common_anchor A D hb
  rcases hD with ⟨hDU, hq, H, hH, hagree⟩
  have hanX : a ∉ X := fun hx => Finset.disjoint_left.mp hd hx ha
  have haU : a ∈ X ∪ A := Finset.mem_union_right _ ha
  refine ⟨⟨fun i => Finset.inter_subset_right, rootOn (X ∪ A) H a X,
    hierarchy_rootOn hH Finset.subset_union_left haU hanX, ?_⟩,
    projected_loss_le X D⟩
  intro i
  let V := X \ (D i ∩ X)
  have hvX : V ⊆ X := Finset.sdiff_subset
  have hvS : V ⊆ (X ∪ A) \ D i := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxD⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxX,
      fun hx => hxD (Finset.mem_inter.mpr ⟨hx, hxX⟩)⟩
  have haS : a ∈ (X ∪ A) \ D i := Finset.mem_sdiff.mpr ⟨haU, hai i⟩
  change trace (rootOn (X ∪ A) H a X) V = trace (P i) V
  rw [trace_rootOn _ _ _ _ hvX]
  rw [rootOn_of_cutTrace haS hvS (hagree i)]
  exact rootOn_join (hP i) hK hd hvX ha

theorem budget_equivalence {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q b : ℕ} (hq : q ≤ A.card) (hb : b < A.card) :
    KernelBudget (X ∪ A) (fun i => join (X ∪ A) (P i) K) q b ↔ RootBudget X P b := by
  constructor
  · rintro ⟨D, hD, hDb⟩
    obtain ⟨hroot, hcost⟩ := decode_feasible hP hK hd hD (hDb.trans_lt hb)
    exact ⟨fun i => D i ∩ X, hroot, hcost.trans hDb⟩
  · rintro ⟨D, hD, hDb⟩
    exact ⟨D, pad_feasible hP hK hd hq hD, hDb⟩

theorem optimum_preserved {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hq : q ≤ A.card) (hm : m < A.card) (ho : RootOptimum X P m) :
    KernelOptimum (X ∪ A) (fun i => join (X ∪ A) (P i) K) q m := by
  refine ⟨(budget_equivalence hP hK hd hq hm).mpr ho.1, ?_⟩
  intro b hb
  by_cases hba : b < A.card
  · exact ho.2 b ((budget_equivalence hP hK hd hq hba).mp hb)
  · omega

theorem optimal_projection_exact {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hm : m < A.card) (ho : RootOptimum X P m) {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hcost : loss D = m) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) = m := by
  have hbelow : loss D < A.card := by simpa only [hcost] using hm
  obtain ⟨hf, hl⟩ := decode_feasible hP hK hd hD hbelow
  refine ⟨hf, Nat.le_antisymm (hcost ▸ hl) ?_⟩
  exact ho.2 _ ⟨_, hf, le_rfl⟩

theorem retained_plus_loss {U : Finset α} {D : I → Finset α}
    (hD : ∀ i, D i ⊆ U) :
    (∑ i, (U \ D i).card) + loss D = Fintype.card I * U.card := by
  unfold loss
  rw [← Finset.sum_add_distrib]
  have hi (i : I) : (U \ D i).card + (D i).card = U.card :=
    Finset.card_sdiff_add_card_eq_card (hD i)
  simp only [hi]
  simp

theorem trace_empty {H : Family α} (he : (∅ : Finset α) ∈ H) :
    trace H ∅ = ({∅} : Set (Finset α)) := by
  ext C
  constructor
  · rintro ⟨B, hB, hBC⟩
    have hc : C = ∅ := by simpa using hBC.symm
    exact hc
  · intro hc
    change C = ∅ at hc
    subst C
    exact ⟨∅, he, by simp⟩

theorem universal_root_bound [Nonempty I] {X : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy X (P i)) : RootBudget X P (Fintype.card I * X.card) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  refine ⟨fun _ => X, ⟨fun _ => Finset.Subset.refl _, P i₀, hP i₀, ?_⟩, ?_⟩
  · intro i
    simp only [Finset.sdiff_self, trace_empty (hP i₀).empty_mem, trace_empty (hP i).empty_mem]
  · simp [loss]

theorem singleton_trace_eq {U : Finset α} {H K : Family α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) {a : α} (ha : a ∈ U) :
    trace H {a} = trace K {a} := by
  have one {H K : Family α} (hh : Hierarchy U H) (hk : Hierarchy U K) :
      trace H {a} ⊆ trace K {a} := by
    rintro C ⟨B, hB, hBC⟩
    by_cases hab : a ∈ B
    · have hi : B ∩ {a} = {a} := by ext x; simp; aesop
      exact hBC ▸ (hi.symm ▸ (show ({a} : Finset α) ∈ trace K {a} from
        ⟨{a}, hk.singleton_mem a ha, by simp⟩))
    · have hi : B ∩ {a} = ∅ := by ext x; simp; aesop
      exact hBC ▸ (hi.symm ▸ (show (∅ : Finset α) ∈ trace K {a} from
        ⟨∅, hk.empty_mem, by simp⟩))
  exact Set.Subset.antisymm (one hH hK) (one hK hH)

/-- Literal reduction to rooted instances when the deletion budget leaves a
common outgroup and makes the retention floor automatic. -/
theorem common_root_budget [Nonempty I] {U : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy U (P i)) {q b : ℕ}
    (hb : b < U.card) (hq : q + b ≤ U.card) :
    KernelBudget U P q b ↔
      ∃ a ∈ U, RootBudget (U \ {a}) (rootedAtProfile U P a) b := by
  classical
  constructor
  · rintro ⟨D, ⟨hDU, hfloor, H, hH, hagree⟩, hDb⟩
    obtain ⟨a, ha, hai⟩ := common_anchor U D (hDb.trans_lt hb)
    have hDX (i : I) : D i ⊆ U \ {a} := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hDU i hx, by
        intro he
        exact hai i ((Finset.mem_singleton.mp he) ▸ hx)⟩
    refine ⟨a, ha, D, ⟨hDX, rootOn U H a (U \ {a}),
      hierarchy_rootOn hH Finset.sdiff_subset ha (by simp), ?_⟩, hDb⟩
    intro i
    have has : a ∈ U \ D i := Finset.mem_sdiff.mpr ⟨ha, hai i⟩
    have he := (cutTrace_eq_iff_trace_rootOn hH (hP i)
      Finset.sdiff_subset has).mp (hagree i)
    have hm : (U \ {a}) \ D i = (U \ D i) \ {a} := by
      ext x
      simp only [Finset.mem_sdiff]
      tauto
    simpa only [rootedAtProfile, hm] using he
  · rintro ⟨a, ha, D, ⟨hDX, H, hH, hagree⟩, hDb⟩
    let X := U \ {a}
    let i₀ : I := Classical.choice inferInstance
    let K := trace (P i₀) {a}
    have hsingle : ({a} : Finset α) ⊆ U := Finset.singleton_subset_iff.mpr ha
    have hK : Hierarchy ({a} : Finset α) K := hierarchy_trace (hP i₀) hsingle
    have hU : X ∪ {a} = U := Finset.sdiff_union_of_subset hsingle
    have hd : Disjoint X ({a} : Finset α) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxa
      exact (Finset.mem_sdiff.mp hx).2 hxa
    have hRoot (i : I) : Hierarchy X (rootedAtProfile U P a i) :=
      hierarchy_rootOn (hP i) Finset.sdiff_subset ha (by simp)
    have hpad := pad_feasible hRoot hK hd (q := 0) (Nat.zero_le _)
      (show RootFeasible X (rootedAtProfile U P a) D from ⟨hDX, H, hH, hagree⟩)
    rw [hU] at hpad
    rcases hpad with ⟨hDU, _, J, hJ, hJagree⟩
    have has (i : I) : a ∈ U \ D i := by
      refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
      intro hai
      exact (Finset.mem_sdiff.mp (hDX i hai)).2 (by simp)
    refine ⟨D, ⟨hDU, ?_, J, hJ, ?_⟩, hDb⟩
    · intro i
      have hle : (D i).card ≤ loss D := by
        unfold loss
        exact Finset.single_le_sum (f := fun j => (D j).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hc := Finset.card_sdiff_add_card_eq_card (hDU i)
      omega
    · intro i
      refine (hJagree i).trans ?_
      have hk : K = trace (P i) {a} := singleton_trace_eq (hP i₀) (hP i) ha
      rw [hk]
      exact outgroup_roundtrip (hP i) Finset.sdiff_subset (has i)

end MaximumKernelChallenge
