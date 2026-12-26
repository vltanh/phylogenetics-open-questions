module
public import KruskalLength.Defs
import Mathlib.Tactic.Abel

public section
namespace KruskalLength
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def mixed : (Input K V → K) →ₗ[K] (Dual K V → K) where
  toFun f := fun x => f (x,1) - f (x,0) - f (0,1) + f (0,0)
  map_add' f g := by ext x; simp only [Pi.add_apply]; abel
  map_smul' c f := by ext x; simp [mul_add, mul_sub]

private theorem initial_killed : (initial K V).map mixed = ⊥ := by
  apply le_antisymm _ bot_le
  rw [Submodule.map_le_iff_le_comap, initial, Submodule.span_le]
  rintro f (⟨a,rfl⟩ | h)
  · change mixed (readInput K V a) = 0
    ext x
    simp [mixed, readInput]
  · rcases h with h | h
    · subst f; ext x; simp [mixed]
    · obtain rfl := Set.mem_singleton_iff.mp h
      ext x; simp [mixed]

private theorem dimension_budget {n R} (h : Registers K V n R) :
    Module.Finite K (R.map mixed) ∧ finrank K (R.map mixed) ≤ n := by
  classical
  induction h with
  | start => rw [initial_killed]; exact ⟨inferInstance, by simp⟩
  | @gate n R prev f g hf hg ih =>
    obtain ⟨inst, bound⟩ := ih
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    constructor
    · infer_instance
    · apply (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      have one := finrank_span_le_card (R := K) ({mixed (f * g)} : Set (Dual K V → K))
      simp at one
      omega

private theorem mixed_output_injective : Function.Injective (mixed.comp (output K V)) := by
  intro a b h
  apply (Module.Free.chooseBasis K V).eval_injective
  ext x
  simpa [mixed, output] using congrFun h x

private theorem lower {S : Submodule K V} {n} (h : realizable S n) : finrank K S ≤ n := by
  obtain ⟨R, hR, hS⟩ := h
  obtain ⟨inst, bound⟩ := dimension_budget hR
  have inc := Submodule.map_mono (f := mixed) hS
  rw [← Submodule.map_comp] at inc
  rw [(Submodule.equivMapOfInjective _ mixed_output_injective S).finrank_eq]
  exact (Submodule.finrank_mono inc).trans bound

private theorem initial_le {n R} (h : Registers K V n R) : initial K V ≤ R := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact le_trans ih le_sup_left

private theorem compute_finset (s : Finset V) :
    ∃ R, Registers K V s.card R ∧ ∀ a ∈ s, output K V a ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .start, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨R,hR,hs⟩ := ih
    have hf : readInput K V a ∈ R := initial_le hR (subset_span (Or.inl ⟨a,rfl⟩))
    have hg : (Prod.snd : Input K V → K) ∈ R :=
      initial_le hR (subset_span (Or.inr (by simp)))
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨_, .gate hR hf hg, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · apply Submodule.mem_sup_right
      exact subset_span (Set.mem_singleton _)
    · exact Submodule.mem_sup_left (hs b hb)

theorem length_eq_dimension [Module.Finite K V] (S : Submodule K V) :
    IsLeast {n | realizable S n} (finrank K S) := by
  classical
  refine ⟨?_, fun n hn => lower hn⟩
  let b := Module.finBasis K S
  let f := fun i => (b i : V)
  have hfi : Function.Injective f := S.subtype_injective.comp b.injective
  let s := Finset.univ.image f
  obtain ⟨R,hR,hs⟩ := compute_finset (K := K) s
  have hc : s.card = finrank K S := by simp [s, Finset.card_image_of_injective _ hfi]
  refine ⟨R, hc ▸ hR, ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  have sp : (⊤ : Submodule K S) ≤ ((R.comap (output K V)).comap S.subtype) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hs (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact sp (show (⟨v,hv⟩ : S) ∈ ⊤ from trivial)

end KruskalLength
