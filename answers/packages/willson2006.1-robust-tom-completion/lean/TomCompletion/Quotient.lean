module

public import TomCompletion.Triple
public import Mathlib.Order.Hom.Basic

@[expose] public section
namespace TomCompletion

noncomputable section

/-- A dense class number may encode each distinct pair of previous number and next bit. -/
theorem signature_step {I : Type*} (G : I → I → ℝ) (ε : ℝ)
    (S : Set I) (c : I) (prev next : I × I → ℕ)
    (before : ∀ p q, prev p = prev q ↔ ∀ i ∈ S, belowLabel G ε p i ↔ belowLabel G ε q i)
    (step : ∀ p q, next p = next q ↔ prev p = prev q ∧
      (belowLabel G ε p c ↔ belowLabel G ε q c)) (p q : I × I) :
    next p = next q ↔ ∀ i ∈ insert c S, belowLabel G ε p i ↔ belowLabel G ε q i := by
  rw [step, before, and_comm, Set.forall_mem_insert]

theorem signature_complete {I : Type*} (G : I → I → ℝ) (ε : ℝ)
    (code : I × I → ℕ) (h : ∀ p q, code p = code q ↔
      ∀ i ∈ Set.univ, belowLabel G ε p i ↔ belowLabel G ε q i) (p q : I × I) :
    code p = code q ↔ samePair G ε p q := by
  simp [h, samePair]

/-- Uniqueness of the isomorphism between two labelled realizations of an order table. -/
theorem order_realizations {I V W : Type*} [PartialOrder V] [PartialOrder W]
    (R : I → I → Prop) (f : I → V) (g : I → W)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h₁ : ∀ p q, R p q ↔ f p ≤ f q) (h₂ : ∀ p q, R p q ↔ g p ≤ g q) :
    ∃! e : V ≃o W, ∀ p, e (f p) = g p := by
  choose s hs using hf
  have ord (p q : I) := (h₁ p q).symm.trans (h₂ p q)
  have step (v w : V) : g (s v) ≤ g (s w) ↔ v ≤ w := by
    rw [← ord, hs, hs]
  have lab (p : I) : g (s (f p)) = g p := by
    apply le_antisymm
    · rw [← ord, hs]
    · rw [← ord, hs]
  have bij : Function.Bijective (fun v => g (s v)) := by
    constructor
    · intro v w h
      exact le_antisymm ((step v w).mp h.le) ((step w v).mp h.ge)
    · intro u
      obtain ⟨p, rfl⟩ := hg u
      exact ⟨f p, lab p⟩
  let e : V ≃o W := ⟨Equiv.ofBijective _ bij, fun {a b} => step a b⟩
  refine ⟨e, lab, ?_⟩
  intro d hd
  apply DFunLike.ext
  intro v
  rw [← hs v]
  exact (hd (s v)).trans (lab (s v)).symm

end

end TomCompletion
