module
public import WeightedLoss.SearchDefs

@[expose] public section
namespace WeightedLoss

theorem assign_prune (h : Host) (i : ℕ) (b : Bool) (θ : Switching) :
    (h.assign i b).prune θ = h.prune (Function.update θ i b) := by
  induction h with
  | leaf => rfl
  | unary _ ih => exact ih
  | branch t l r u v =>
    cases t with
    | solid => simp [Host.assign,Tag.resolve,Host.prune,u,v]
    | optionalLeft x | optionalRight x =>
      by_cases he : x.1 = i
      · by_cases hb : b = x.2
        · subst b
          simp [Host.assign,Tag.resolve,he,Host.prune,u,v]
        · simp [Host.assign,Tag.resolve,he,Host.prune,u,v,hb]
      · simp [Host.assign,Tag.resolve,he,Host.prune,u,v]

theorem assign_vars (h : Host) (i : ℕ) (b : Bool) :
    (h.assign i b).vars ⊆ h.vars.erase i := by
  induction h with
  | leaf => simp [Host.assign,Host.vars]
  | unary _ ih => exact ih
  | branch t l r u v =>
    intro j
    have a : j ∈ (l.assign i b).vars → j ≠ i ∧ j ∈ l.vars :=
      fun h => Finset.mem_erase.mp (u h)
    have d : j ∈ (r.assign i b).vars → j ≠ i ∧ j ∈ r.vars :=
      fun h => Finset.mem_erase.mp (v h)
    cases t <;> simp only [Host.assign,Tag.resolve] <;>
      (try split_ifs) <;> simp [Host.vars,Tag.vars] <;> grind

theorem displayed_split (g : Gene) (h : Host) (i : ℕ) :
    displayed g h = displayed g (h.assign i false) ∪ displayed g (h.assign i true) := by
  ext p
  constructor
  · rintro ⟨θ,hθ⟩
    have e : p ∈ displayed g (h.assign i (θ i)) :=
      ⟨θ,by rw [assign_prune,Function.update_eq_self]; exact hθ⟩
    cases hval : θ i
    · exact Or.inl (hval ▸ e)
    · exact Or.inr (hval ▸ e)
  · rintro (⟨θ,hθ⟩|⟨θ,hθ⟩)
    · exact ⟨Function.update θ i false,by rwa [assign_prune] at hθ⟩
    · exact ⟨Function.update θ i true,by rwa [assign_prune] at hθ⟩

end WeightedLoss
