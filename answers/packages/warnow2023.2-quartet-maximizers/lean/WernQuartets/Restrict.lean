module
public import WernQuartets.Exchange
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {S : Scaffold n s} {F : Family S}

def restrictPorts (S : Scaffold n s) (T : Profile n) : Family S :=
  fun i => asProfile (fun a b c d => resolve T (sample S i a) (sample S i b) (sample S i c)
    (sample S i d))

lemma restrict_coherent (S : Scaffold n s) {T : Profile n} (co : Coherent (resolve T))
    (i : Fin S.count) : Coherent (resolve (restrictPorts S T i)) := by
  unfold restrictPorts
  apply coherent_of_iff (fun h => (resolve_profile _ h).symm)
  have inj := sample_inj S i
  constructor
  · exact fun h => co.flip (apart_map inj h)
  · exact fun h => co.swap (apart_map inj h)
  · exact fun h => co.thin (apart_map inj h)
  · exact fun h => co.total (apart_map inj h)
  · exact fun h xa xb xc xd =>
      co.sat (apart_map inj h) (inj.ne xa) (inj.ne xb) (inj.ne xc) (inj.ne xd)

lemma restrict_sub {T : Profile n} (sub : T ⊆ spliced S F) (i : Fin S.count) :
    restrictPorts S T i ⊆ F i := by
  intro q h
  rw [← resolve_mem,← read_sample S F i (apart_quartet q)]
  have ap := apart_map (sample_inj S i) (apart_quartet q)
  exact (resolve_quad _ ap).mpr (sub ((resolve_quad _ ap).mp h))

lemma splice_sub (S : Scaffold n s) {A B : Family S} (le : ∀ i, A i ⊆ B i) :
    spliced S A ⊆ spliced S B := by
  rintro q (p | ⟨i,t,h,e⟩)
  · exact .inl p
  · exact .inr ⟨i,t,h,le i e⟩


lemma determined {T : Profile n} (co : Coherent (resolve T)) (sub : T ⊆ spliced S F) :
    T = spliced S (restrictPorts S T) := by
  have ct : Coherent (resolve (spliced S (restrictPorts S T))) := by
    rw [spliced_eq]
    exact coherent_of_iff (fun h => (resolve_profile _ h).symm)
      (coherent_fill S _ (restrict_coherent S co))
  have upper : ∀ {a b c d}, Apart a b c d → resolve T a b c d → fill S F a b c d := by
    intro a b c d ap h
    exact (read_splice _ _ ap).mp ((resolve_quad _ ap).mpr (sub ((resolve_quad _ ap).mp h)))
  apply full_subset co ct
  intro q h
  rw [← resolve_mem] at h ⊢
  have ap := apart_quartet q
  rw [read_splice _ _ ap]
  rcases upper ap h with r|⟨i,r⟩
  · exact .inl r
  have distinct := resolve_apart r
  refine .inr ⟨i,(resolve_profile _ distinct).mpr ?_⟩
  have left := exchange_pair co upper i distinct h
  have hyp : Apart (via S i (sample S i (via S i (q 0))))
      (via S i (sample S i (via S i (q 1)))) (via S i (q 2)) (via S i (q 3)) := by
    simpa only [via_sample] using distinct
  have sw := co.swap (apart_pull _ hyp) left
  have right := exchange_pair co upper i (by unfold Apart at *; grind) sw
  apply co.swap _ right
  apply apart_map (sample_inj S i)
  unfold Apart at *
  grind

end WernQuartets
