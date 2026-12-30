module

public import TreeThresholds.Pairs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

namespace Pairs

variable {V : Type*} [Fintype V] {G : Diagram X V} {i : Input X} {μ : Profile X}
    {C : V → Finset X} {l : Label X → V}

omit [Fintype X] in
lemma marked_site (a : Admissible i μ) (k : G.Local i μ C l) {p : Label X}
    (hp : Support i p) : l p ∈ Census.sites G := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨u,e,only⟩
  have h := local_least a k p hp
  have path : G.Reach u (l p) := by
    apply h.2
    intro x hx
    rcases (h.1 x hx).cases_head with he|⟨w,ew,hw⟩
    · exact ((G.sinks _).mpr ⟨x,he.symm⟩ ⟨u,e⟩).elim
    exact only w ew ▸ hw
  exact (G.lower e).not_ge (reach_rank path)

lemma lower (a : Admissible i μ) (all : ∀ p, Support i p)
    (b : G.Binary) (k : G.Local i μ C l) :
    2 * (univ.image μ).card + 1 ≤ Fintype.card V + 2 * Fintype.card X := by
  rw [Census.formula b]
  have sub : univ.image μ ⊆ (Census.sites G).image C := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨l p,marked_site a k (all p),k.marked _ (all p)⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)) _

end Pairs

/-- `thm:opt` Distinct named sets require distinct nonunary vertices. -/
theorem binary_lower (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) (m : ℕ) (h : BinaryAt i μ m) :
    2 * (univ.image μ).card + 1 ≤ m + 2 * Fintype.card X := by
  obtain ⟨V,_,G,rfl,b,_,_,k⟩ := h
  exact Pairs.lower a all b k

/-- `thm:opt` The binary expansion attains the minimum for a fixed profile. -/
theorem binary_optimum (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) (t : PairTable i μ) :
    ∃ m, BinaryAt i μ m ∧ m + 2 * Fintype.card X = 2 * (univ.image μ).card + 1 := by
  obtain ⟨P⟩ := has_plan a ((pair_table i μ a all).mpr t)
  let : Fintype (Merge.Point P.graph) := Fintype.ofFinite _
  have hb := branching P.plain P.degree
  have w : BinaryAt i μ (Fintype.card (Merge.Point P.graph)) :=
    ⟨_,_,Merge.graph P.graph,rfl,Merge.binary P.rooted hb,_,_,Merge.preserve P.certificate⟩
  have upper := Census.point_bound P.rooted hb
  rw [Pairs.size_sites all P] at upper
  exact ⟨_,w,le_antisymm upper (binary_lower i μ a all _ w)⟩

lemma label_count (X : Type u) [Fintype X] :
    2 * Fintype.card (Label X) = Fintype.card X * (Fintype.card X - 1) + 2 * Fintype.card X := by
  classical
  let A := powersetCard 1 (univ : Finset X)
  let B := powersetCard 2 (univ : Finset X)
  have h : Fintype.card (Label X) = (A ∪ B).card := by
    apply Fintype.card_of_subtype
    intro s
    simp only [A,B,mem_union,mem_powersetCard,subset_univ,true_and]
    omega
  have k : Disjoint A B := by
    rw [disjoint_left]
    intro s ha hb
    exact (by decide : 1 ≠ 2) ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [h,card_union_of_disjoint k]
  simp only [A,B,card_powersetCard,card_univ,Nat.choose_one_right]
  have h2 (n : ℕ) : n * (n-1) = n.choose 2 * 2 := by
    cases n with
    | zero => rfl
    | succ n => simpa using Nat.add_one_mul_choose_eq n 1
  rw [h2]
  omega

/-- `thm:opt` Full support admits a quadratic binary certificate. -/
theorem quadratic_bound (i : Input X) (all : ∀ p, Support i p) :
    BinaryRealization i ↔ BinaryBounded i (Fintype.card X * (Fintype.card X - 1) + 1) := by
  constructor
  · intro h
    obtain ⟨μ,a,t⟩ := (binary_pairs i all).mp h
    obtain ⟨m,⟨V,_,G,rfl,b,C,l,k⟩,e⟩ := binary_optimum i μ a all t
    refine ⟨V,inferInstance,G,?_,b,expand_realizes a k⟩
    have c : (univ.image μ).card ≤ Fintype.card (Label X) :=
      card_image_le.trans card_univ.le
    have := label_count X
    omega
  rintro ⟨V,_,G,_,b,r⟩
  exact ⟨V,inferInstance,G,b,r⟩

end TreeThresholdsDraft.Proof
