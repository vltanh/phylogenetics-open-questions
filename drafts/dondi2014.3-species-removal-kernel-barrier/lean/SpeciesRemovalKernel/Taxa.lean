import SpeciesRemovalKernel.Trees

namespace SpeciesRemovalKernel
open Tree
variable {n : ℕ}

theorem pos_injective : Function.Injective (@pos n) := by
  intro i j hij
  simpa [pos] using hij

theorem neg_injective : Function.Injective (@neg n) := by
  intro i j hij
  simpa [neg] using hij

theorem guard_injective : Function.Injective (@guard n) := by
  intro i j hij
  simpa [guard] using hij

@[simp] theorem card_Z : (Z n).card = n + 1 := by
  rw [Z, Finset.card_image_of_injective _ guard_injective]
  simp

theorem taxon_count : Fintype.card (Taxon n) = 3 * n + 6 := by
  simp only [Taxon, Literal, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  omega

@[simp] theorem support_left : support (leftSpecies n) = P n ∪ (Z n ∪ {a, c}) := by
  ext x
  simp [leftSpecies, support, support_bundle]

@[simp] theorem support_right : support (rightSpecies n) = N n ∪ {b, d} := by
  ext x
  simp [rightSpecies, support, support_bundle]

@[simp] theorem pos_left (i : Fin n) : pos i ∈ support (leftSpecies n) := by
  simp [P, pos]
@[simp] theorem neg_not_left (i : Fin n) : neg i ∉ support (leftSpecies n) := by
  simp [P, Z, pos, neg, guard, a, c]
@[simp] theorem neg_right (i : Fin n) : neg i ∈ support (rightSpecies n) := by
  simp [N, neg]
@[simp] theorem pos_not_right (i : Fin n) : pos i ∉ support (rightSpecies n) := by
  simp [N, pos, neg, b, d]

theorem guards_left : Z n ⊆ support (leftSpecies n) := by
  intro x hx
  simp only [support_left, Finset.mem_union]
  exact Or.inr (Or.inl hx)

@[simp] theorem guard_not_anchor (i : Fin (n + 1)) : guard i ≠ h (n := n) := by
  simp [guard, h]

@[simp] theorem pos_not_Z (i : Fin n) : pos i ∉ Z n := by
  simp [Z, guard, pos]
@[simp] theorem neg_not_Z (i : Fin n) : neg i ∉ Z n := by
  simp [Z, guard, neg]
@[simp] theorem anchor_not_Z : h (n := n) ∉ Z n := by
  simp [Z, guard, h]

@[simp] theorem a_left : a (n := n) ∈ support (leftSpecies n) := by simp
@[simp] theorem c_left : c (n := n) ∈ support (leftSpecies n) := by simp
@[simp] theorem b_right : b (n := n) ∈ support (rightSpecies n) := by simp
@[simp] theorem d_right : d (n := n) ∈ support (rightSpecies n) := by simp
@[simp] theorem b_not_left : b (n := n) ∉ support (leftSpecies n) := by
  simp [P, Z, pos, guard, a, b, c]
@[simp] theorem a_not_right : a (n := n) ∉ support (rightSpecies n) := by
  simp [N, neg, a, b, d]

@[simp] theorem support_base : support (baseSpecies n) = Finset.univ.erase h := by
  ext x
  cases x with
  | inl l =>
      rcases l with ⟨q, i⟩
      cases q <;> simp [baseSpecies, support, P, N, Z, pos, neg, guard, a, b, c, d, h]
  | inr r =>
      cases r with
      | inl i => simp [baseSpecies, support, P, N, Z, pos, neg, guard, a, b, c, d, h]
      | inr j => fin_cases j <;>
          simp [baseSpecies, support, P, N, Z, pos, neg, guard, a, b, c, d, h]

@[simp] theorem support_species : support (species n) = Finset.univ := by
  ext x
  by_cases hx : x = h <;> simp [species, support, hx]

theorem unique_species : Unique (species n) := by
  simp [species, baseSpecies, leftSpecies, rightSpecies, SpeciesRemovalKernel.Tree.Unique,
    unique_bundle, support_bundle, support, P, N, Z, pos, neg, guard,
    a,b,c,d,h, Finset.disjoint_left]

theorem ordinary_species_valid : Unique (tidy (species n)) ∧
    NoUnary (tidy (species n)) ∧ support (tidy (species n)) = Finset.univ := by
  exact ⟨unique_tidy unique_species, noUnary_tidy _, by simp [support_tidy]⟩

theorem clause_subset_base (C : Finset (Literal n)) :
    clauseTaxa C ⊆ support (baseSpecies n) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
  simp [h]

@[simp] theorem anchors_not_clause (C : Finset (Literal n)) :
    a ∉ clauseTaxa C ∧ b ∉ clauseTaxa C ∧ c ∉ clauseTaxa C ∧
      d ∉ clauseTaxa C ∧ h ∉ clauseTaxa C := by
  simp [clauseTaxa, a, b, c, d, h]

theorem base_subtree : Subtree (baseSpecies n) (species n) :=
  Subtree.right (Subtree.here _)

theorem z_subtree : Subtree (bundle (Z n)) (species n) :=
  Subtree.right (Subtree.left (Subtree.right (Subtree.left (Subtree.here _))))

theorem no_sep_base {A B : Finset (Taxon n)}
    (hl : ¬ A ⊆ support (leftSpecies n))
    (hr : ¬ A ⊆ support (rightSpecies n)) : ¬ Sep (baseSpecies n) A B := by
  rintro (hs | hs | hs | hs)
  · exact hl hs.1
  · exact hr hs.1
  · exact hl (sep_support hs).1
  · exact hr (sep_support hs).1

theorem no_sep_species {A B : Finset (Taxon n)}
    (hl : ¬ A ⊆ support (leftSpecies n))
    (hr : ¬ A ⊆ support (rightSpecies n))
    (ha : ¬ A ⊆ {h}) (hb : ¬ B ⊆ {h}) : ¬ Sep (species n) A B := by
  rintro (hs | hs | hs | hs)
  · exact ha hs.1
  · exact hb hs.2
  · exact hs
  · exact no_sep_base hl hr hs

theorem sep_pos_neg (i : Fin n) : Sep (species n) {pos i} {neg i} := by
  apply sep_subtree base_subtree
  exact Or.inl ⟨Finset.singleton_subset_iff.mpr (pos_left i),
    Finset.singleton_subset_iff.mpr (neg_right i)⟩

theorem sep_pos_guards (i : Fin n) {W : Finset (Taxon n)} (hw : W ⊆ Z n) :
    Sep (species n) {pos i} W := by
  apply sep_subtree (Subtree.right (Subtree.left (Subtree.here (leftSpecies n))))
  apply Or.inl
  constructor
  · simp [support_bundle, P, pos]
  · intro x hx
    simp only [support, support_bundle, Finset.mem_union]
    exact Or.inl (hw hx)

theorem sep_neg_guards (i : Fin n) {W : Finset (Taxon n)} (hw : W ⊆ Z n) :
    Sep (species n) {neg i} W := by
  apply sep_subtree base_subtree
  exact Or.inr (Or.inl ⟨Finset.singleton_subset_iff.mpr (neg_right i),
    hw.trans guards_left⟩)

theorem guards_survive (D : Finset (Taxon n)) (hd : D.card ≤ n) :
    (Z n ∩ survivors D).Nonempty := by
  by_contra hn
  have hz : Z n ⊆ D := by
    intro x hx
    by_contra hxd
    exact hn ⟨x, Finset.mem_inter.mpr ⟨hx, by simp [survivors, hxd]⟩⟩
  have hc := Finset.card_le_card hz
  rw [card_Z] at hc
  omega

theorem deletion_function_injective (σ : Fin n → Bool) :
    Function.Injective (fun i => if σ i then neg i else pos i) := by
  intro i j hij
  cases hi : σ i <;> cases hj : σ j <;>
    simp [hi, hj, pos, neg] at hij <;> assumption

@[simp] theorem card_deletions (σ : Fin n → Bool) : (deletions σ).card = n := by
  rw [deletions, Finset.card_image_of_injective _ (deletion_function_injective σ)]
  simp

@[simp] theorem pos_mem_deletions (σ : Fin n → Bool) (i : Fin n) :
    pos i ∈ deletions σ ↔ σ i = false := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    cases hσ : σ j with
    | false =>
        have hji : j = i := by simpa [hσ, pos, neg] using hj
        subst j
        exact hσ
    | true => simp [hσ, pos, neg] at hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩

@[simp] theorem neg_mem_deletions (σ : Fin n → Bool) (i : Fin n) :
    neg i ∈ deletions σ ↔ σ i = true := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    cases hσ : σ j with
    | false => simp [hσ, pos, neg] at hj
    | true =>
        have hji : j = i := by simpa [hσ, pos, neg] using hj
        subst j
        exact hσ
  · intro hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩

@[simp] theorem extra_not_deleted (σ : Fin n → Bool) (x : Fin (n+1) ⊕ Fin 5) :
    Sum.inr x ∉ deletions σ := by
  simp only [deletions, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists]
  intro i
  cases hi : σ i <;> simp [hi, pos, neg]

theorem forced_deletions {D : Finset (Taxon n)} (hd : D.card ≤ n)
    (hf : ∀ i, pos i ∈ D ∨ neg i ∈ D) : D = deletions (decode D) := by
  have hs : deletions (decode D) ⊆ D := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    by_cases hp : pos i ∈ D
    · simpa [decode, hp] using hp
    · have hn : neg i ∈ D := (hf i).resolve_left hp
      simpa [decode, hp] using hn
  exact (Finset.eq_of_subset_of_card_le hs (by simpa using hd)).symm

@[simp] theorem decode_deletions (σ : Fin n → Bool) : decode (deletions σ) = σ := by
  funext i
  cases hi : σ i <;> simp [decode, hi]

theorem deletions_injective : Function.Injective (@deletions n) := by
  intro σ τ heq
  have hh := congrArg decode heq
  simpa using hh

theorem clause_survival_iff (C : Finset (Literal n)) (σ : Fin n → Bool) :
    (clauseTaxa C ∩ survivors (deletions σ)).Nonempty ↔ ∃ l ∈ C, σ l.2 = l.1 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hc, hk⟩
    rcases Finset.mem_image.mp hc with ⟨⟨q,i⟩, hci, rfl⟩
    refine ⟨(q,i), hci, ?_⟩
    cases q with
    | false =>
        change neg i ∈ survivors (deletions σ) at hk
        cases hi : σ i <;> simp_all [survivors]
    | true =>
        change pos i ∈ survivors (deletions σ) at hk
        cases hi : σ i <;> simp_all [survivors]
  · rintro ⟨⟨q,i⟩, hci, hi⟩
    refine ⟨Sum.inl (q,i), Finset.mem_inter.mpr ⟨
      Finset.mem_image.mpr ⟨(q,i), hci, rfl⟩, ?_⟩⟩
    cases q with
    | false =>
        change neg i ∈ survivors (deletions σ)
        simpa [survivors, hi]
    | true =>
        change pos i ∈ survivors (deletions σ)
        simpa [survivors, hi]

end SpeciesRemovalKernel
