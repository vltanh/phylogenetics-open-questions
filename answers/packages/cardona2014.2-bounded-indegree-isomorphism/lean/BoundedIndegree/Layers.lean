import BoundedIndegree.Defs

namespace BoundedIndegree

universe u v
variable {V : Type u} {E : V → V → Prop} {L : V → Prop}

theorem reach_step {n : ℕ} {x : V} (h : ReachWithin E L n x) :
    ReachWithin E L (n + 1) x := Or.inl h

theorem reach_mono {m n : ℕ} (hmn : m ≤ n) {x : V}
    (h : ReachWithin E L m x) : ReachWithin E L n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa only [Nat.add_zero] using h
  | succ k ih => exact reach_step (ih (by omega))

theorem reach_preserved (f : V ≃ V) (hE : Preserves E f)
    (hL : ∀ x, L x ↔ L (f x)) (n : ℕ) (x : V) :
    ReachWithin E L n x ↔ ReachWithin E L n (f x) := by
  induction n generalizing x with
  | zero => exact hL x
  | succ n ih =>
    constructor
    · intro h
      rcases h with h | ⟨y, hxy, hy⟩
      · exact Or.inl ((ih x).1 h)
      · exact Or.inr ⟨f y, (hE x y).1 hxy, (ih y).1 hy⟩
    · intro h
      rcases h with h | ⟨y, hxy, hy⟩
      · exact Or.inl ((ih x).2 h)
      · obtain ⟨z, rfl⟩ := f.surjective y
        exact Or.inr ⟨z, (hE x z).2 hxy, (ih z).2 hy⟩

/-- Acyclicity is expressed as well-foundedness in the direction of an arc. -/
theorem sinks_cover (hwf : WellFounded (fun y x : V => E x y))
    (hsink : ∀ x, (∀ y, ¬ E x y) → L x) : Covered E L := by
  intro x
  apply hwf.induction x
  intro v ih
  classical
  by_cases h : ∃ w, E v w
  · obtain ⟨w, hvw⟩ := h
    obtain ⟨n, hn⟩ := ih w hvw
    exact ⟨n + 1, Or.inr ⟨w, hvw, hn⟩⟩
  · exact ⟨0, hsink v (fun w hvw => h ⟨w, hvw⟩)⟩

theorem layer_incidence_covers (A : V → Prop)
    (b : {v // NewVertex E A v}) :
    ∃ a : {v // A v}, LayerIncidence E A a b := by
  obtain ⟨a, ha, he⟩ := b.property.2
  exact ⟨⟨a, ha⟩, he⟩

theorem layer_next_iff (n : ℕ) (x : V) :
    ReachWithin E L (n + 1) x ↔
      ReachWithin E L n x ∨ NewVertex E (ReachWithin E L n) x := by
  classical
  constructor
  · intro h
    by_cases hx : ReachWithin E L n x
    · exact Or.inl hx
    · rcases h with h | ⟨a, he, ha⟩
      · exact False.elim (hx h)
      · exact Or.inr ⟨hx, a, ha, he⟩
  · rintro (hx | ⟨_, a, ha, he⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨a, he, ha⟩

theorem no_frontier_means_complete (hcover : Covered E L) (n : ℕ)
    (hempty : ∀ x, ¬ NewVertex E (ReachWithin E L n) x) :
    ∀ x, ReachWithin E L n x := by
  have hclosed : ∀ x y, E x y → ReachWithin E L n y → ReachWithin E L n x := by
    intro x y hxy hy
    classical
    by_contra hx
    exact hempty x ⟨hx, y, hy, hxy⟩
  have hbound : ∀ k x, ReachWithin E L k x → ReachWithin E L n x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact reach_mono (Nat.zero_le n) hx
    | succ k ih =>
      intro x hx
      rcases hx with hx | ⟨y, hxy, hy⟩
      · exact ih x hx
      · exact hclosed x y hxy (ih y hy)
  intro x
  obtain ⟨k, hk⟩ := hcover x
  exact hbound k x hk

theorem frontier_nonempty (hcover : Covered E L) (n : ℕ)
    (hnot : ¬ ∀ x, ReachWithin E L n x) :
    ∃ x, NewVertex E (ReachWithin E L n) x := by
  classical
  by_contra h
  apply hnot
  apply no_frontier_means_complete hcover n
  intro x hx
  exact h ⟨x, hx⟩

/-- Monotone finite exploration makes at most |V| strict enlargements. -/
theorem finite_exploration_bound [Fintype V] (A : ℕ → Finset V)
    (hstep : ∀ k < Fintype.card V + 1, A k ⊂ A (k + 1)) : False := by
  have hgrowth : ∀ k ≤ Fintype.card V + 1, k ≤ (A k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hcard := Finset.card_lt_card (hstep k (by omega))
      omega
  have h := hgrowth (Fintype.card V + 1) le_rfl
  have hcap := Finset.card_le_univ (A (Fintype.card V + 1))
  omega

/-- A simultaneous anchor swap forces a whole-input swap, even for disconnected digraphs. -/
theorem propagate_side_map {S : Type v} (side : V → S) (g : S → S)
    (f : V ≃ V) (hE : Preserves E f) (hcover : Covered E L)
    (hmono : ∀ x y, E x y → side x = side y)
    (hbase : ∀ x, L x → side (f x) = g (side x)) :
    ∀ x, side (f x) = g (side x) := by
  have hreach : ∀ n x, ReachWithin E L n x → side (f x) = g (side x) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      intro x hx
      rcases hx with hx | ⟨y, hxy, hy⟩
      · exact ih x hx
      · calc
          side (f x) = side (f y) := hmono _ _ ((hE x y).1 hxy)
          _ = g (side y) := ih y hy
          _ = g (side x) := congrArg g (hmono x y hxy).symm
  intro x
  obtain ⟨n, hn⟩ := hcover x
  exact hreach n x hn

end BoundedIndegree
