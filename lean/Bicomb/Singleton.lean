module

public import Bicomb.Projection

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x s : Labels}

theorem restrict_binary_self {h : Hierarchy} (hb : Binary x h) :
    restrictTree h x = h := by
  ext u
  simp only [restrictTree, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,_⟩
    rwa [Finset.inter_eq_left.mpr (Growth.below hb hv)]
  · intro hu
    obtain ⟨_,_,hg⟩ := Growth.subtree hb hu
    exact ⟨⟨u,hu,Finset.inter_eq_left.mpr (Growth.below hb hu)⟩,Shape.tips hg⟩

theorem sampling_from_singleton (hp : ProbabilityLaw p)
    (hg : ∀ x c, c.card = 1 → c ⊂ x → Eliminate p x c) : SamplingConsistent p := by
  intro x s hs hsub t
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    have hx := hs.mono hsub
    by_cases he : x ⊆ s
    · obtain rfl := Finset.Subset.antisymm he hsub
      refine (hp.mass_congr_binary hx ?_).trans (hp.mass_at hx t)
      intro h hb
      rw [restrict_binary_self hb]
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp he
    have hc : ({i} : Labels) ⊂ x := by
      refine ⟨Finset.singleton_subset_iff.mpr hi, fun h => ?_⟩
      obtain ⟨j,hj⟩ := hs
      exact hn ((Finset.mem_singleton.mp (h (hsub hj))) ▸ hj)
    have hu : s ⊆ x \ {i} := Finset.subset_sdiff.mpr ⟨hsub,Finset.disjoint_singleton_right.mpr hn⟩
    have hd : x \ {i} ⊂ x := ⟨Finset.sdiff_subset, fun h =>
      (Finset.mem_sdiff.mp (h hi)).2 (Finset.mem_singleton_self _)⟩
    have hm : mass p x (fun h => ({i} : Labels) ∈ h) = 1 := by
      refine (hp.mass_congr_binary hx ?_).trans (hp _ hx).2.2
      exact fun _ hb => iff_true_intro (binary_singleton hb hi)
    have e := eliminate_event (hg x {i} rfl hc) (fun h => restrictTree h s = t)
    simp only [nested_restriction _ hu, hm, one_mul, ih _ hd hu] at e
    refine (hp.mass_congr_binary hx ?_).trans e
    exact fun _ hb => (and_iff_right (binary_singleton hb hi)).symm

theorem all_sampling (hp : ProbabilityLaw p) (hg : AllElimination p) : SamplingConsistent p :=
  sampling_from_singleton hp fun x c hc => hg x c (Finset.card_pos.mp (by omega))

end Bicomb
