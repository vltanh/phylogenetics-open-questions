module

public import TreeThresholds.PairDefs
public import TreeThresholds.Static

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

namespace Pairs

variable {i : Input X} {μ : Profile X} {s : Finset X}

omit [Fintype X] in
lemma hit_label (s : Finset X) (ne : s.Nonempty) (B : Finset (Finset X))
    (cap : B.card ≤ 2) (sm : ∀ t ∈ B, t ⊂ s) :
    ∃ p : Label X, p.val ⊆ s ∧ ∀ t ∈ B, ¬ p.val ⊆ t := by
  obtain ⟨x,hx⟩ := ne
  by_cases h : B.Nonempty
  · have point (t : Finset X) : ∃ y ∈ s, t ∈ B → y ∉ t := by
      by_cases ht : t ∈ B
      · obtain ⟨y,hy,hn⟩ := (ssubset_iff_of_subset (sm _ ht).1).mp (sm _ ht)
        exact ⟨y,hy,fun _ => hn⟩
      exact ⟨x,hx,fun e => (ht e).elim⟩
    choose f inside miss using point
    refine ⟨⟨B.image f,card_pos.mpr (h.image f),card_image_le.trans cap⟩,?_,?_⟩
    · exact image_subset_iff.mpr (fun _ _ => inside _)
    exact fun t ht sub => miss t ht (sub (mem_image_of_mem f ht))
  exact ⟨single x,singleton_subset_iff.mpr hx,fun t ht => (h ⟨t,ht⟩).elim⟩

lemma named (all : ∀ p, Support i p) (h : Good i μ 2 s) : s ∈ univ.image μ := by
  obtain ⟨B,cap,sm,cov,_⟩ := next_sets h
  obtain ⟨p,sub,miss⟩ := hit_label s (nonempty_good h) B cap sm
  refine mem_image.mpr ⟨p,mem_univ _,?_⟩
  by_contra hn
  obtain ⟨t,ht,ht'⟩ := cov p (all p) sub hn
  exact miss _ ht ht'

lemma occurs (all : ∀ p, Support i p) (P : Plan i μ 2) (hs : s ∈ univ.image μ) :
    s ∈ P.active := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hs
  exact P.marked (all p)

lemma size_sites (all : ∀ p, Support i p) (P : Plan i μ 2) :
    Fintype.card P.active = (univ.image μ).card := by
  have eq : P.active = ↑(univ.image μ) := by
    ext t
    exact ⟨fun h => named all (P.valid h),occurs all P⟩
  exact Fintype.card_of_finset' (p:=P.active) (univ.image μ) (fun s => by rw [eq];rfl)

end Pairs

/-- `thm:pairs` With full support, testing just the named sets suffices. -/
theorem pair_table (i : Input X) (μ : Profile X) (a : Admissible i μ)
    (all : ∀ p, Support i p) : Good i μ 2 univ ↔ PairTable i μ := by
  constructor
  · intro top
    obtain ⟨P⟩ := has_plan a top
    refine ⟨Pairs.named all top,?_⟩
    intro s hs
    obtain ⟨B,cap,sm,cov,sub⟩ := next_sets (P.valid (Pairs.occurs all P hs))
    exact ⟨B,fun _ ht => Pairs.named all (sub _ ht),cap,sm,cov⟩
  rintro ⟨root,cov⟩
  apply (table_criterion i μ 2).mpr
  refine ⟨univ.image μ,root,?_⟩
  intro s hs
  obtain ⟨p,_,rfl⟩ := mem_image.mp hs
  exact ⟨(card_pos.mp p.property.1).mono (a.endpoints _ (all p)),a.closed _ (all p),cov _ hs⟩

/-- `thm:pairs` The profile and cover test on full support. -/
theorem binary_pairs (i : Input X) (all : ∀ p, Support i p) :
    BinaryRealization i ↔ ∃ μ, Admissible i μ ∧ PairTable i μ := by
  rw [binary_criterion]
  exact exists_congr fun μ => and_congr_right fun a => pair_table i μ a all

end TreeThresholdsDraft.Proof
