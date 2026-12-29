module

public import LinkedParsimony.Minimum

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

variable {A : Type*}

theorem message_le_cost [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) (hz : HasTreeCost t incoming a z) :
    message t incoming a ≤ z := by
  induction t generalizing incoming a z with
  | fixed b =>
      change z = incoming a b at hz
      simpa only [message] using hz.ge
  | free =>
      rcases hz with ⟨b, rfl⟩
      exact minimum_le (incoming a) b
  | unary c t ih =>
      rcases hz with ⟨b, w, hw, rfl⟩
      exact (minimum_le (fun b => incoming a b + message t c b) b).trans
        (add_le_add_right (ih c b w hw) _)
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      rcases hz with ⟨b, w₁, w₂, hw₁, hw₂, rfl⟩
      exact (minimum_le
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b) b).trans
        (add_le_add (add_le_add_right (ih₁ c₁ b w₁ hw₁) _) (ih₂ c₂ b w₂ hw₂))

theorem message_attained [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ) (a : A) :
    HasTreeCost t incoming a (message t incoming a) := by
  induction t generalizing incoming a with
  | fixed b => rfl
  | free =>
      obtain ⟨b, hb⟩ := minimum_attained (incoming a)
      exact ⟨b, hb.symm⟩
  | unary c t ih =>
      obtain ⟨b, hb⟩ := minimum_attained (fun b => incoming a b + message t c b)
      exact ⟨b, message t c b, ih c b, hb.symm⟩
  | fork c₁ t₁ c₂ t₂ ih₁ ih₂ =>
      obtain ⟨b, hb⟩ := minimum_attained
        (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b)
      exact ⟨b, message t₁ c₁ b, message t₂ c₂ b, ih₁ c₁ b, ih₂ c₂ b, hb.symm⟩

theorem message_characterization [Fintype A] [Nonempty A] (t : Tree A) (incoming : A → A → ℚ)
    (a : A) (z : ℚ) :
    message t incoming a = z ↔
      HasTreeCost t incoming a z ∧
      ∀ w, HasTreeCost t incoming a w → z ≤ w := by
  constructor
  · intro h
    subst z
    exact ⟨message_attained t incoming a, fun w hw => message_le_cost t incoming a w hw⟩
  · rintro ⟨hz, hmin⟩
    exact le_antisymm (message_le_cost t incoming a z hz)
      (hmin _ (message_attained t incoming a))

end LinkedParsimony
