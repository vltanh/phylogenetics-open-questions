module

public import TreeThresholds.TableDefs
public import TreeThresholds.Binary

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- `thm:branch` A finite family of covers is equivalent to the increasing-size test. -/
theorem table_criterion (i : Input X) (μ : Profile X) (k : ℕ) :
    Good i μ k univ ↔ CoverTable i μ k := by
  classical
  constructor
  · intro top
    let S := univ.filter (Good i μ k)
    have mem (s) : s ∈ S ↔ Good i μ k s := by simp [S]
    refine ⟨S,(mem _).mpr top,?_⟩
    intro s hs
    have good := (mem _).mp hs
    obtain ⟨B,hb,sm,cov,sub⟩ := next_sets good
    exact ⟨nonempty_good good,closed_good good,B,fun _ ht => (mem _).mpr (sub _ ht),hb,sm,cov⟩
  rintro ⟨S,top,all⟩
  suffices ∀ s ∈ S, Good i μ k s from this _ top
  intro s hs
  generalize eq : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨ne,cl,B,sub,hb,sm,cov⟩ := all s hs
    exact .grow s B ne cl hb sm cov fun t ht =>
      ih t.card (eq ▸ card_lt_card (sm t ht)) t (sub ht) rfl

/-- `thm:branch` The outdegree test is independent of the vertex set. -/
theorem limited_criterion (i : Input X) (k : ℕ) :
    Limited i k ↔ Residual i ∧ ∃ μ, Admissible i μ ∧ CoverTable i μ k := by
  classical
  constructor
  · rintro ⟨V,_,G,r,b,h⟩
    obtain ⟨μ,a,t⟩ := bounded_projection i k G r b h
    exact ⟨residual_tests _ _ a,μ,a,(table_criterion i μ k).mp t⟩
  rintro ⟨_,μ,a,c⟩
  obtain ⟨S,G,r,_,b,h⟩ := build_network i μ k a ((table_criterion i μ k).mpr c)
  exact ⟨↥S,inferInstance,G,r,b,h⟩

/-- `thm:binary` Outdegree at most two and full binarity have equal expressive power. -/
theorem binary_static (i : Input X) :
    BinaryRealization i ↔ Residual i ∧ ∃ μ, Admissible i μ ∧ CoverTable i μ 2 := by
  rw [binary_criterion]
  constructor
  · rintro ⟨μ,a,c⟩
    exact ⟨residual_tests _ _ a,μ,a,(table_criterion i μ 2).mp c⟩
  rintro ⟨_,μ,a,c⟩
  exact ⟨μ,a,(table_criterion i μ 2).mpr c⟩

end TreeThresholdsDraft.Proof
