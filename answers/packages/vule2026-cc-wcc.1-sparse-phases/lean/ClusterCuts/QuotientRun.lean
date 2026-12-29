module

public import ClusterCuts.QuotientBase

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

/-- A run on the original graph projects to the quotient. Every cut used
at a recursive node consists of whole blocks. -/
theorem project_quotient_run {K m : ℕ} (hm : 0 < m) (w : Vertex K m → Vertex K m → ℝ)
    (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (inside : ∀ S : Finset (Fin K), ∀ i ∈ S, Robust w (threshold (S.card*m)) (block m i))
    (S : Finset (Fin K)) (output : Finset (Finset (Vertex K m)))
    (run : RefinesByMinCut w threshold (group m S) output) :
    ∃ P, RefinesByMinCut (interWeight w) (fun n => threshold (n*m)) S P ∧
      output = P.image (group m) := by
  induction S using Finset.strongInductionOn generalizing output with
  | _ S ih =>
    cases run with
    | stop _ h =>
      refine ⟨{S}, .stop S ?_, (image_singleton ..).symm⟩
      intro A ha
      simpa only [card_group, cutWeight_group] using h _ ((proper_group_iff hm S A).mpr ha)
    | split _ A L R side cheap minimal left right =>
      rw [card_group] at cheap
      obtain ⟨T, ht, rfl⟩ := cheap_cut_group hm w hw S A _ (inside S) side cheap
      rw [← group_sdiff] at right
      obtain ⟨P, hP, rfl⟩ := ih T ht.2 L left
      obtain ⟨Q, hQ, rfl⟩ := ih (S \ T) (sdiff_ssubset ht.2.1 ht.1) R right
      rw [cutWeight_group] at cheap
      refine ⟨P ∪ Q, .split S T P Q ht cheap ?_ hP hQ, (image_union ..).symm⟩
      intro B hb
      simpa only [cutWeight_group] using minimal _ ((proper_group_iff hm S B).mpr hb)

/-- Every quotient run lifts to the original graph. A competitor beating
the lifted minimum would itself qualify and hence respect the blocks. -/
theorem lift_quotient_run {K m : ℕ} (hm : 0 < m) (w : Vertex K m → Vertex K m → ℝ)
    (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (inside : ∀ S : Finset (Fin K), ∀ i ∈ S, Robust w (threshold (S.card*m)) (block m i))
    (S : Finset (Fin K)) (P : Finset (Finset (Fin K)))
    (run : RefinesByMinCut (interWeight w) (fun n => threshold (n*m)) S P) :
    RefinesByMinCut w threshold (group m S) (P.image (group m)) := by
  induction run with
  | stop S h =>
    rw [image_singleton]
    apply RefinesByMinCut.stop
    rw [card_group]
    intro A ha
    by_contra! cheap
    obtain ⟨T, ht, rfl⟩ := cheap_cut_group hm w hw S A _ (inside S) ha cheap
    rw [cutWeight_group] at cheap
    exact (h T ht).not_ge cheap
  | split S A L R side cheap minimal _ _ left right =>
    rw [image_union]
    rw [group_sdiff] at right
    rw [← cutWeight_group] at cheap
    refine .split _ _ _ _ ((proper_group_iff hm S A).mpr side)
      (by rwa [card_group]) ?_ left right
    intro U hu
    by_contra! hlt
    obtain ⟨T, ht, rfl⟩ := cheap_cut_group hm w hw S U _ (inside S) hu (hlt.le.trans cheap)
    rw [cutWeight_group, cutWeight_group] at hlt
    exact hlt.not_ge (minimal T ht)

theorem quotient_run_equivalence {K m : ℕ} (hm : 0 < m) (w : Vertex K m → Vertex K m → ℝ)
    (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (inside : ∀ S : Finset (Fin K), ∀ i ∈ S, Robust w (threshold (S.card*m)) (block m i))
    (S : Finset (Fin K)) (output : Finset (Finset (Vertex K m))) :
    RefinesByMinCut w threshold (group m S) output ↔
      ∃ P, RefinesByMinCut (interWeight w) (fun n => threshold (n*m)) S P ∧
        output = P.image (group m) := by
  constructor
  · exact project_quotient_run hm w threshold hw inside S output
  · rintro ⟨P, hP, rfl⟩
    exact lift_quotient_run hm w threshold hw inside S P hP

end ClusterCuts
