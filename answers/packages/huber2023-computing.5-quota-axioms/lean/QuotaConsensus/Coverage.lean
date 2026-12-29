module

public import QuotaConsensus.Weights
public import QuotaConsensus.Costs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


theorem compatible_between {F G : System α} (hg : Compatible G) (sub : F ⊆ G)
    (root : (univ, ∅) ∈ F) (tips : ∀ x : α, ({x}, ∅) ∈ F)
    (closed : ∀ a ∈ F, a.2 ≠ ∅ → stem a ∈ F) : Compatible F :=
  ⟨fun a ha => hg.valid a (sub ha), root, tips, closed,
    fun _ ha _ hb => hg.pairs _ (sub ha) _ (sub hb),
    fun _ ha _ hb _ hc => hg.triples _ (sub ha) _ (sub hb) _ (sub hc)⟩

theorem repair_domain (F : System α) :
    (Compatible (complete F) ∧ Compatible (prune F)) ↔
    (univ, ∅) ∈ F ∧ (∀ x : α, ({x}, ∅) ∈ F) ∧ ∃ G, Compatible G ∧ F ⊆ G := by
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨prune_subset _ hp.root, fun x => prune_subset _ (hp.tips x), _,
      hc, complete_contains F⟩
  · rintro ⟨hr, ht, G, hg, sub⟩
    refine ⟨compatible_between hg (complete_minimal F G hg sub)
      (complete_contains _ hr) (fun x => complete_contains _ (ht x)) (complete_closed F),
      compatible_between hg ((prune_subset F).trans sub) ?_ ?_ (prune_closed F)⟩
    · exact mem_filter.mpr ⟨hr, Or.inl rfl⟩
    · exact fun x => mem_filter.mpr ⟨ht x, Or.inl rfl⟩

theorem real_repairs {p q : ℝ} (P : Profile α ι) (w : ι → ℝ) (hp : Ballots P)
    (hw : Normalized w) (low : 1/2 ≤ p) (high : 2/3 ≤ q) (top : p < 1) :
    let F := elect (Weighted p q w) P
    Compatible (complete F) ∧ Compatible (prune F) ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  let F := elect (Weighted p q w) P
  let G := elect (Weighted (1/2) (2/3) w) P
  have ok : Compatible G := (sufficient (elect_represents _) (weighted_admissible hw
    le_rfl le_rfl (by norm_num) (by norm_num))).safe _ hp
  have sub : F ⊆ G := by
    intro a h
    obtain ⟨va, ha⟩ := (elect_represents _ P hp a).mp h
    apply (elect_represents _ P hp a).mpr
    refine ⟨va, ?_⟩
    unfold Weighted at ha ⊢
    refine lt_of_le_of_lt ?_ ha
    cases kind a
    · exact low
    · exact high
  have basics (a : SP α) (va : Valid a) (nonret : a.2 = ∅)
      (mem : ∀ i, a ∈ P i) : a ∈ F := by
    apply (elect_represents _ P hp a).mpr
    refine ⟨va, ?_⟩
    rw [all_votes mem]
    simpa [Weighted, kind, nonret, hw.2]
  have hf := (repair_domain F).mpr ⟨basics _ (ok.valid _ ok.root) rfl (fun i => (hp i).root),
    fun x => basics _ (ok.valid _ (ok.tips x)) rfl (fun i => (hp i).tips x), G, ok, sub⟩
  exact ⟨hf.1, hf.2, complete_minimal F, prune_maximal F⟩

end QuotaConsensus
