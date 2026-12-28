module
public import FlatRecognition.Cycle
public import FlatRecognition.Parity
public import FlatRecognition.Completion
public import FlatRecognition.Links
public section
namespace FlatRecognition

theorem order_certificate {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ w, isOrder w ∧ ∃ s : ι → Bool,
      ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  rw [geometric_bridge M h]
  constructor
  · rintro ⟨s,w,ho,hf⟩
    exact ⟨w,ho,s,(parity_equivalence M w s).mp hf⟩
  · rintro ⟨w,ho,s,hf⟩
    exact ⟨s,w,ho,(parity_equivalence M w s).mpr hf⟩

theorem opposite_proper {ι α : Type} (M : Matrix ι α) : proper (oppositeTaxa M) := by
  intro i
  exact ⟨⟨Sum.inl true,rfl⟩,⟨Sum.inl false,rfl⟩⟩

end FlatRecognition
