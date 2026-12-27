module

public import TreeThresholds.Spectrum

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {N : Family X} {U : Finset (Label X)}
    {p q : Label X} {μ ν : Profile X}

lemma full_raw : Raw (fullInput U μ) p q ↔ (p ∈ U ∧ q ∈ U) ∧ μ p ⊆ μ q := by
  simp [Raw,fullInput]

lemma full_absent : (p,q) ∈ (fullInput U μ).incomparable ↔
    (p ∈ U ∧ q ∈ U) ∧ ¬ μ p ⊆ μ q ∧ ¬ μ q ⊆ μ p := by
  simp [fullInput]

lemma full_list (k : Listed (fullInput U μ) p q) : p ∈ U ∧ q ∈ U := by
  rcases k with h|h|h
  · exact (full_raw.mp h).1
  · exact (full_absent.mp h).1
  simp [fullInput] at h

lemma full_back (h : Returning (fullInput U μ) p q) : μ q ⊆ μ p := by
  unfold Returning at h
  induction h with
  | refl => exact Subset.rfl
  | tail _ e ih => exact ih.trans (full_raw.mp e).2

lemma full_tests (U : Finset (Label X)) (μ : Profile X) :
    Tests (fullInput U μ) (fun p q => μ p ⊆ μ q) := by
  refine ⟨?_,fun _ _ h => (full_absent.mp h).2,?_⟩
  · intro p q h
    obtain ⟨⟨hp,hq⟩,k⟩ := full_raw.mp h
    exact ⟨k,fun e => .single (full_raw.mpr ⟨⟨hq,hp⟩,e⟩),full_back⟩
  intro p q h
  simp [fullInput] at h

lemma match_order (t : Tests (fullInput U μ) (fun p q => ν p ⊆ ν q))
    (hp : p ∈ U) (hq : q ∈ U) : ν p ⊆ ν q ↔ μ p ⊆ μ q := by
  refine ⟨?_,fun h => (t.1 _ _ (full_raw.mpr ⟨⟨hp,hq⟩,h⟩)).1⟩
  intro hn
  by_cases k : μ q ⊆ μ p
  · exact full_back ((t.1 q p (full_raw.mpr ⟨⟨hq,hp⟩,k⟩)).2.mp hn)
  exact by_contra fun h => (t.2.1 _ _ (full_absent.mpr ⟨⟨hp,hq⟩,h,k⟩)).1 hn

lemma match_sets (s : Shape U μ) (b : Shape U ν)
    (t : Tests (fullInput U μ) (fun p q => ν p ⊆ ν q)) (hp : p ∈ U) :
    ν p = μ p := by
  ext x
  have h := match_order t (s.includes x) hp
  rwa [b.fixed,s.fixed,singleton_subset_iff,singleton_subset_iff] at h

lemma match_lift (s : Shape U μ) (b : Shape U ν)
    (t : Tests (fullInput U μ) (fun p q => ν p ⊆ ν q)) {n : ℕ}
    (h : Allows N U ν n) : Allows N U μ n := by
  obtain ⟨C,l,G,hG,k⟩ := h
  exact ⟨C,l,G,hG,k.leaf,k.shrink,fun p hp =>
    (k.marked p hp).trans (match_sets s b t hp),k.cover⟩

variable [Fintype X]

lemma full_domain (s : Shape U μ) : domain (fullInput U μ) = U := by
  ext p
  rw [domain_mem]
  constructor
  · rintro (⟨x,rfl⟩|⟨q,k|k⟩)
    · exact s.includes _
    · exact (full_list k).1
    exact (full_list k).2
  intro hp
  exact .inr ⟨p,.inl (.inl (full_raw.mpr ⟨⟨hp,hp⟩,Subset.rfl⟩))⟩

/-- `thm:spectrum` A complete tuple recovers any specified spectrum entry. -/
theorem complete_query (N : Family X) (U : Finset (Label X)) (μ : Profile X)
    (s : Shape U μ) :
    μ ∈ spectrum N U ↔ ∃ n G, N n G ∧ G.Realizes (fullInput U μ) := by
  rw [spectrum_criterion,full_domain s]
  constructor
  · intro h
    have a : Admissible (fullInput U μ) μ :=
      domain_shape.mpr ⟨by rwa [full_domain s],full_tests _ _⟩
    exact ⟨residual_tests _ _ a,μ,h,full_tests _ _⟩
  rintro ⟨_,ν,hn,t⟩
  obtain ⟨b,n,k⟩ := spectrum_mem.mp hn
  exact spectrum_mem.mpr ⟨s,n,match_lift s b t k⟩

end TreeThresholdsDraft.Proof
