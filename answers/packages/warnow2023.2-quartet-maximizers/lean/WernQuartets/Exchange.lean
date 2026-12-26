module
public import WernQuartets.Refine
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {a b c d x : Fin n} {S : Scaffold n s} {F : Family S}
    {R : Rule (Fin n)}

lemma full_subset {Q T : Profile n} (co : Coherent (resolve Q)) (ct : Coherent (resolve T))
    (sub : Q ⊆ T) : Q = T := by
  apply Set.Subset.antisymm sub
  intro q h
  rw [← resolve_mem] at h ⊢
  have ap := apart_quartet q
  rcases co.total ap with p|p|p
  · exact p
  · exact (ct.thin ap h ((resolve_quad _ (by unfold Apart at *; grind)).mpr
      (sub ((resolve_quad _ _).mp p)))).elim
  · have h' := ct.swap (by unfold Apart at *; grind)
      (ct.flip (by unfold Apart at *; grind) (ct.swap ap h))
    exact (ct.thin (by unfold Apart at *; grind) h' ((resolve_quad _
      (by unfold Apart at *; grind)).mpr (sub ((resolve_quad _ _).mp p)))).elim

lemma forced (co : Coherent R)
    (sub : ∀ {a b c d}, Apart a b c d → R a b c d → fill S F a b c d)
    (ap : Apart a b c d) (p : disjointPaths S.tree a b c d) : R a b c d := by
  rcases co.total ap with e|e|e
  · exact e
  · rcases sub (by unfold Apart at *; grind) e with u|⟨i,h⟩
    · exact (display_thin _ ap p u).elim
    have w := (center_star S i).mpr (resolve_apart h)
    exact (p _ ⟨w.2.1,w.2.2.2.2.1⟩).elim
  · rcases sub (by unfold Apart at *; grind) e with u|⟨i,h⟩
    · have opp := p.swap.flip.swap
      exact (display_thin _ (by unfold Apart at *; grind) opp u).elim
    have w := (center_star S i).mpr (resolve_apart h)
    exact (p _ ⟨w.2.1,w.2.2.2.2.1.symm⟩).elim

lemma exchange_leaf (co : Coherent R)
    (sub : ∀ {a b c d}, Apart a b c d → R a b c d → fill S F a b c d)
    (i : Fin S.count) (ap : Apart (via S i a) (via S i b) (via S i c) (via S i d))
    (eq : via S i x = via S i a) (p : R a b c d) : R x b c d := by
  by_cases xa : x = a
  · rwa [xa]
  have distinct := apart_pull _ ap
  have xb : x ≠ b := fun h => ap.1 (eq.symm.trans (congrArg _ h))
  have xc : x ≠ c := fun h => ap.2.1 (eq.symm.trans (congrArg _ h))
  have xd : x ≠ d := fun h => ap.2.2.1 (eq.symm.trans (congrArg _ h))
  rcases co.sat (by unfold Apart at *; grind) xb xa xc xd (co.flip distinct p) with l|r
  · have ax : R a x b c := forced co sub (by unfold Apart at *; grind)
      (branch_split S i ap.1.symm ap.2.1.symm eq.symm).swap
    have ab := co.flip (by unfold Apart at *; grind) l
    have ab' := co.swap (by unfold Apart at *; grind)
      (co.flip (by unfold Apart at *; grind) (co.swap (by unfold Apart at *; grind) ab))
    exact (co.thin (by unfold Apart at *; grind) ax ab').elim
  · exact co.flip (by unfold Apart at *; grind) r

lemma exchange_pair (co : Coherent R)
    (sub : ∀ {a b c d}, Apart a b c d → R a b c d → fill S F a b c d)
    (i : Fin S.count) (ap : Apart (via S i a) (via S i b) (via S i c) (via S i d))
    (p : R a b c d) :
    R (sample S i (via S i a)) (sample S i (via S i b)) c d := by
  have u := exchange_leaf co sub i ap (via_sample S i _) p
  have m : Apart (via S i (sample S i (via S i a))) (via S i b) (via S i c) (via S i d) := by
    rwa [via_sample]
  have h := apart_pull _ m
  have r := exchange_leaf co sub i (by unfold Apart at *; grind) (via_sample S i (via S i b))
    (co.flip h u)
  apply co.flip _ r
  apply apart_pull (via S i)
  rw [via_sample,via_sample]
  unfold Apart at *
  grind

end WernQuartets
