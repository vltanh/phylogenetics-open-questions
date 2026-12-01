import NNINeighborhoods.Defs
namespace NNINeighborhoods

variable {E : Type*} [DecidableEq E]

/-- The extra cost is exactly a missing shared split plus a split outside both
endpoints. This identity, rather than an informal edge-tracking argument, is
what makes the radius-five reduction valid. -/
theorem split_excursion_identity (A B X : Finset E) :
    (A \ X).card + (X \ B).card =
      (A \ B).card + ((A ∩ B) \ X).card + (X \ (A ∪ B)).card := by
  have hL : Disjoint (A \ X) (X \ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_sdiff] at hx hy
    exact hx.2 hy.1
  have hR₁ : Disjoint (A \ B) ((A ∩ B) \ X) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hy
    exact hx.2 hy.1.2
  have hR₂ : Disjoint ((A \ B) ∪ ((A ∩ B) \ X)) (X \ (A ∪ B)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx hy
    rcases hx with h | h
    · exact hy.2 (Or.inl h.1)
    · exact hy.2 (Or.inl h.1.1)
  have hset : (A \ X) ∪ (X \ B) =
      ((A \ B) ∪ ((A ∩ B) \ X)) ∪ (X \ (A ∪ B)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    (A \ X).card + (X \ B).card = ((A \ X) ∪ (X \ B)).card :=
      (Finset.card_union_of_disjoint hL).symm
    _ = (((A \ B) ∪ ((A ∩ B) \ X)) ∪ (X \ (A ∪ B))).card := congrArg Finset.card hset
    _ = (A \ B).card + ((A ∩ B) \ X).card + (X \ (A ∪ B)).card := by
      rw [Finset.card_union_of_disjoint hR₂, Finset.card_union_of_disjoint hR₁]

/-- A maximal compatible intermediate tree missing a shared split has a split
outside the union of the endpoint split sets. -/
theorem outside_split_of_missing_common (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    ∃ c ∈ (A ∩ B) \ X, ∃ x ∈ X \ (A ∪ B), ¬ C c x := by
  classical
  obtain ⟨c, hc, hcX⟩ := Finset.not_subset.mp hmissing
  obtain ⟨x, hxX, hcx⟩ := hX c hcX
  have hcA : c ∈ A := (Finset.mem_inter.mp hc).1
  have hcB : c ∈ B := (Finset.mem_inter.mp hc).2
  refine ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcX⟩, x, ?_, hcx⟩
  refine Finset.mem_sdiff.mpr ⟨hxX, ?_⟩
  intro hx
  rcases Finset.mem_union.mp hx with hxA | hxB
  · exact hcx (hA c hcA x hxA)
  · exact hcx (hB c hcB x hxB)

theorem common_split_excursion_cost (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    (A \ B).card + 2 ≤ (A \ X).card + (X \ B).card := by
  obtain ⟨c, hc, x, hx, _⟩ := outside_split_of_missing_common C A B X hA hB hX hmissing
  have hcpos : 0 < ((A ∩ B) \ X).card := Finset.card_pos.mpr ⟨c, hc⟩
  have hxpos : 0 < (X \ (A ∪ B)).card := Finset.card_pos.mpr ⟨x, hx⟩
  have hid := split_excursion_identity A B X
  omega

theorem sdiff_triangle (A B X : Finset E) :
    (A \ B).card ≤ (A \ X).card + (X \ B).card := by
  have h := split_excursion_identity A B X
  omega

variable {V : Type*} {R : V → V → Prop}

theorem walk_split_budget (f : V → Finset E)
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) : (f a \ f b).card ≤ k := by
  induction w with
  | refl v => simp
  | @cons u v w k huv hvw ih =>
      have h := sdiff_triangle (f u) (f w) (f v)
      have h₁ := hstep u v huv
      omega

theorem walk_fixed_or_excursion (P : V → Prop) {k : ℕ} {a b : V} (w : WalkN R k a b) :
    (P a ∧ P b ∧ WalkN (fun u v => R u v ∧ P u ∧ P v) k a b) ∨
      ∃ i j x, i + j = k ∧ WalkN R i a x ∧ WalkN R j x b ∧ ¬ P x := by
  classical
  induction w with
  | refl v =>
      by_cases h : P v
      · exact Or.inl ⟨h, h, WalkN.refl v⟩
      · exact Or.inr ⟨0, 0, v, rfl, WalkN.refl v, WalkN.refl v, h⟩
  | @cons u v w k huv hvw ih =>
      by_cases hu : P u
      · rcases ih with ⟨hv, hw, hw'⟩ | ⟨i, j, x, hij, hux, hxw, hx⟩
        · exact Or.inl ⟨hu, hw, WalkN.cons ⟨huv, hu, hv⟩ hw'⟩
        · refine Or.inr ⟨i + 1, j, x, ?_, WalkN.cons huv hux, hxw, hx⟩
          omega
      · exact Or.inr ⟨0, k + 1, u, by omega, WalkN.refl u, WalkN.cons huv hvw, hu⟩

/-- New reduction theorem. The small-scaffold premise only concerns at most
three differing splits and follows from the explicitly enumerated 4/5/6-port
cores. It is not a global convexity or distance-formula assumption. -/
theorem radius_five_preserving
    (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) (hk : k ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ∃ q, q ≤ k ∧ WalkN (FixedStep R f (f a ∩ f b)) q a b := by
  classical
  rcases walk_fixed_or_excursion (fun x => f a ∩ f b ⊆ f x) w with
    hfixed | ⟨i, j, x, hij, hax, hxb, hmissing⟩
  · exact ⟨k, le_rfl, hfixed.2.2⟩
  · have hcost := common_split_excursion_cost C (f a) (f b) (f x)
        (hcoherent a) (hcoherent b) (hcomplete x) hmissing
    have hleft := walk_split_budget f hstep hax
    have hright := walk_split_budget f hstep hxb
    have hm : (f a \ f b).card ≤ 3 := by omega
    obtain ⟨q, hq, hpath⟩ := hsmall hm
    refine ⟨q, ?_, hpath⟩
    omega

end NNINeighborhoods
