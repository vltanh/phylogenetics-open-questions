module
public import WeightedCleaning.Defs
public section
namespace WeightedCleaning

theorem four_cells : ∀ x y : Fin 4 → Bool,
    (∃ a b, demand x = some a ∧ demand y = some b ∧ a ≠ b) ↔
      Function.Injective (fun i => (x i,y i)) := by
  decide

theorem reach_bound (ws : List ℕ) (a : ℕ) (h : Reach ws a) : a ≤ ws.sum := by
  induction ws generalizing a with
  | nil => simpa [Reach] using (le_of_eq h)
  | cons w ws ih =>
    rcases h with ha | ⟨b, hb, rfl⟩
    · have := ih a ha
      simp only [List.sum_cons]
      omega
    · have := ih b hb
      simp only [List.sum_cons]
      omega

theorem realize_load (ws : List ℕ) (a : ℕ) (h : Reach ws a) : Costs ws a (ws.sum-a) := by
  induction ws generalizing a with
  | nil =>
    have hz : a = 0 := h
    simp [hz, Costs]
  | cons w ws ih =>
    rcases h with ha | ⟨b, hb, rfl⟩
    · refine ⟨a,ws.sum-a,ih a ha,Or.inr (Or.inl ⟨rfl,?_⟩)⟩
      have := reach_bound ws a ha
      simp only [List.sum_cons]
      omega
    · refine ⟨b,ws.sum-b,ih b hb,Or.inl ⟨rfl,?_⟩⟩
      simp only [List.sum_cons]
      omega

theorem pareto_lower (ws : List ℕ) (a b : ℕ) (h : Costs ws a b) :
    ∃ z, Reach ws z ∧ z ≤ a ∧ ws.sum-z ≤ b := by
  induction ws generalizing a b with
  | nil => exact ⟨0,rfl,Nat.zero_le _,by simp⟩
  | cons w ws ih =>
    obtain ⟨x,y,hc,caseH⟩ := h
    obtain ⟨z,hz,hx,hy⟩ := ih x y hc
    have hb := reach_bound ws z hz
    simp only [List.sum_cons]
    rcases caseH with ⟨ha,he⟩ | ⟨ha,he⟩ | ⟨ha,he⟩
    · exact ⟨z+w, Or.inr ⟨z,hz,rfl⟩,by omega,by omega⟩
    · exact ⟨z,Or.inl hz,by omega,by omega⟩
    · exact ⟨z+w, Or.inr ⟨z,hz,rfl⟩,by omega,by omega⟩

theorem interval_test (ws : List ℕ) (s t : ℕ) :
    Confused ws s t ↔ ∃ z, Reach ws z ∧ ws.sum-t ≤ z ∧ z ≤ s := by
  constructor
  · rintro ⟨a,b,hh,ha,hb⟩
    obtain ⟨z,hz,h₁,h₂⟩ := pareto_lower ws a b hh
    exact ⟨z,hz,by omega,by omega⟩
  · rintro ⟨z,hz,hl,hr⟩
    exact ⟨z,ws.sum-z,realize_load ws z hz,hr,by omega⟩

theorem half_test (ws : List ℕ) (t : ℕ) (even : ws.sum=2*t) :
    Confused ws t t ↔ Reach ws t := by
  rw [interval_test]
  constructor
  · rintro ⟨z,hz,l,r⟩
    have : z=t := by omega
    simpa [this] using hz
  · exact fun h => ⟨t,h,by omega,le_rfl⟩

theorem compatible_family {Split Data : Type*} (bad : Split → Split → Prop)
    (pass : Data → Split → Prop) :
    (∀ q a b, pass q a → pass q b → ¬bad a b) ↔
      ∀ a b, bad a b → ¬∃ q, pass q a ∧ pass q b := by
  constructor
  · rintro h a b hab ⟨q,ha,hb⟩
    exact h q a b ha hb hab
  · intro h q a b ha hb hab
    exact h a b hab ⟨q,ha,hb⟩

end WeightedCleaning
