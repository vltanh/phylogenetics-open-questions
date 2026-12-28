module

public import GalledMinors.FanDefs

@[expose] public section
namespace GalledMinors

noncomputable section

theorem fan_bud {n : ℕ} (x : Fan n) (j : Option (Fin n)) :
    fanArc x (.bud j) ↔ x = support j := by
  cases x <;> simp [fanArc]

theorem fan_root {n : ℕ} (x : Fan n) : ¬ fanArc x .source := by
  cases x <;> simp [fanArc]

theorem fan_arm {n : ℕ} (x : Fan n) (i : Fin n) :
    fanArc x (.arm i) ↔ x = .source := by
  cases x <;> simp [fanArc]

theorem fan_hybrid {n : ℕ} (x : Fan n) :
    fanArc x .merge ↔ ∃ i, x = .arm i := by
  cases x <;> simp [fanArc]

theorem fan_parent_count (n : ℕ) :
    (∀ x : Fan n, x ∈ fanParents n ↔ fanArc x .merge) ∧ (fanParents n).card = n := by
  constructor
  · intro x
    simp [fanParents,fan_hybrid,eq_comm]
  · unfold fanParents
    rw [Finset.card_image_of_injective _ (fun i j he => Fan.arm.inj he)]
    simp

theorem fan_multiple (n : ℕ) (hn : 2 ≤ n) (v : Fan n) :
    Multiple fanArc v ↔ v = .merge := by
  constructor
  · rintro ⟨x,y,hx,hy,hne⟩
    cases v with
    | source => exact False.elim (fan_root x hx)
    | merge => rfl
    | arm i => exact False.elim (hne (((fan_arm x i).mp hx).trans ((fan_arm y i).mp hy).symm))
    | bud j => exact False.elim (hne (((fan_bud x j).mp hx).trans ((fan_bud y j).mp hy).symm))
  · rintro rfl
    exact ⟨.arm ⟨0,by omega⟩,.arm ⟨1,by omega⟩,trivial,trivial,by simp [Fin.ext_iff]⟩

theorem fan_children (n : ℕ) :
    (∀ v : Fan n, fanArc .source v ↔ ∃ i, v = .arm i) ∧
    (∀ i (v : Fan n), fanArc (.arm i) v ↔ v = .merge ∨ v = .bud (some i)) ∧
    (∀ v : Fan n, fanArc .merge v ↔ v = .bud none) ∧
    (∀ j : Option (Fin n), Leaf fanArc (.bud j)) := by
  constructor
  · intro v
    cases v with
    | bud j => cases j <;> simp [fanArc,support]
    | _ => simp [fanArc]
  refine ⟨?_,?_,?_⟩
  · intro i v
    cases v with
    | bud j => cases j <;> simp [fanArc,support,eq_comm]
    | _ => simp [fanArc]
  · intro v
    cases v with
    | bud j => cases j <;> simp [fanArc,support]
    | _ => simp [fanArc]
  · intro j v
    cases v with
    | bud p => cases p <;> simp [fanArc,support]
    | _ => simp [fanArc]

theorem fan_rank (n : ℕ) (x y : Fan n) (h : fanArc x y) : fanRank x < fanRank y := by
  cases x <;> cases y <;> simp_all [fanArc,fanRank]
  rename_i j
  cases j <;> simp [support] at h

theorem fan_structure (n : ℕ) (hn : 2 ≤ n) :
    (∀ v : Fan n, ¬Relation.TransGen fanArc v v) ∧
    (∀ v : Fan n, Relation.ReflTransGen fanArc .source v) ∧
    (∀ v : Fan n, ¬Leaf fanArc v → ∃ w, fanArc v w ∧ ¬Multiple fanArc w) ∧
    (∀ v : Fan n, Leaf fanArc v → fanTime v = 2) ∧
    (∀ x y : Fan n, fanArc x y → (Multiple fanArc y → fanTime x = fanTime y) ∧
      (¬ Multiple fanArc y → fanTime x < fanTime y)) ∧
    (∀ r s : Fan n, Multiple fanArc r → Multiple fanArc s → ¬Relation.TransGen fanArc r s) := by
  let i : Fin n := ⟨0,by omega⟩
  have ha (v : Fan n) : ¬Relation.TransGen fanArc v v := by
    have go (x y : Fan n) (h : Relation.TransGen fanArc x y) : fanRank x < fanRank y := by
      induction h with
      | single h => exact fan_rank n _ _ h
      | tail _ h ih => exact ih.trans (fan_rank n _ _ h)
    exact fun h => lt_irrefl _ (go v v h)
  have h₁ (j : Fin n) : Relation.ReflTransGen fanArc .source (.arm j) :=
    Relation.ReflTransGen.single trivial
  have h₂ : Relation.ReflTransGen fanArc .source (Fan.merge : Fan n) := (h₁ i).tail trivial
  refine ⟨ha,?_,?_,?_,?_,?_⟩
  · rintro (_|j|_|(_|j))
    · exact .refl
    · exact h₁ j
    · exact h₂
    · exact h₂.tail rfl
    · exact (h₁ j).tail rfl
  · intro v h
    cases v with
    | source => exact ⟨.arm i,trivial,by simp [fan_multiple n hn]⟩
    | arm j => exact ⟨.bud (some j),rfl,by simp [fan_multiple n hn]⟩
    | merge => exact ⟨.bud none,rfl,by simp [fan_multiple n hn]⟩
    | bud j => exact False.elim (h ((fan_children n).2.2.2 j))
  · intro v h
    cases v with
    | source => exact False.elim (h (.arm i) trivial)
    | arm j => exact False.elim (h .merge trivial)
    | merge => exact False.elim (h (.bud none) rfl)
    | bud _ => rfl
  · intro x y h
    rw [fan_multiple n hn]
    cases y with
    | source => exact False.elim (fan_root x h)
    | arm j =>
      rw [(fan_arm x j).mp h]
      simp [fanTime]
    | merge =>
      obtain ⟨j,rfl⟩ := (fan_hybrid x).mp h
      simp [fanTime]
    | bud j =>
      rw [(fan_bud x j).mp h]
      cases j <;> simp [support,fanTime]
  · intro r s hr hs
    rw [(fan_multiple n hn r).mp hr,(fan_multiple n hn s).mp hs]
    exact ha .merge

end

end GalledMinors
