module

public import FrequencyUniqueness.Phase

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

open Finset

@[simp] theorem mem_moved {X : Type*} [DecidableEq X] (A : Finset X)
    (σ : Equiv.Perm X) (x : X) : x ∈ moved A σ ↔ σ.symm x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp h
    simpa [← hxy] using hy
  · intro h
    exact Finset.mem_map.mpr ⟨σ.symm x, h, σ.apply_symm_apply x⟩

@[simp] theorem card_moved {X : Type*} [DecidableEq X] (A : Finset X)
    (σ : Equiv.Perm X) : (moved A σ).card = A.card := by simp [moved]

private def postcompose {X : Type*} (τ : Equiv.Perm X) :
    Equiv.Perm (Equiv.Perm X) where
  toFun σ := σ.trans τ
  invFun σ := σ.trans τ.symm
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

def restrictPermutation {X I : Type*} (e : I ↪ X) (σ : Equiv.Perm X) : I ↪ X :=
  e.trans σ.toEmbedding

/-- Uniform random permutations induce a uniform injection on any fixed labelled subset.
    Equal fibers are proved by extending a bijection between two injection images. -/
theorem uniform_restriction {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    (e : I ↪ X) (T : Finset (I ↪ X)) :
    probability (Finset.univ.filter (fun σ : Equiv.Perm X => restrictPermutation e σ ∈ T)) =
      (T.card : ℚ) / Fintype.card (I ↪ X) := by
  classical
  let fiber (f : I ↪ X) := Finset.univ.filter
    (fun σ : Equiv.Perm X => restrictPermutation e σ = f)
  have hequal : ∀ f g : I ↪ X, (fiber f).card = (fiber g).card := by
    intro f g
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
    apply Finset.card_equiv (postcompose τ)
    intro σ
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      ext i
      change τ (σ (e i)) = g i
      have hi : σ (e i) = f i := congrArg (fun z : I ↪ X => z i) h
      rw [hi, hτ]
    · intro h
      ext i
      apply τ.injective
      have hi : τ (σ (e i)) = g i := congrArg (fun z : I ↪ X => z i) h
      exact hi.trans (hτ i).symm
  let z := (fiber e).card
  have hconstant (f : I ↪ X) : (fiber f).card = z := hequal f e
  have htotal : Fintype.card (Equiv.Perm X) = Fintype.card (I ↪ X) * z := by
    calc
      Fintype.card (Equiv.Perm X) =
          ∑ f : I ↪ X, (fiber f).card := by
        symm
        simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ : Finset (Equiv.Perm X)) (Finset.univ : Finset (I ↪ X))
          (restrictPermutation e)
      _ = Fintype.card (I ↪ X) * z := by
        simp only [hconstant, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  have hevent : (Finset.univ.filter
      (fun σ : Equiv.Perm X => restrictPermutation e σ ∈ T)).card = T.card * z := by
    calc
      _ = ∑ f ∈ T, (fiber f).card := by
        symm
        exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ = T.card * z := by
        simp only [hconstant, Finset.sum_const, Nat.nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm X) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm X))
  have hi : (Fintype.card (I ↪ X) : ℚ) ≠ 0 := by
    have : Nonempty (I ↪ X) := ⟨e⟩
    exact_mod_cast (Fintype.card_ne_zero (α := I ↪ X))
  unfold probability
  apply (div_eq_div_iff hp hi).mpr
  exact_mod_cast (show
    (Finset.univ.filter (fun σ : Equiv.Perm X => restrictPermutation e σ ∈ T)).card *
      Fintype.card (I ↪ X) = T.card * Fintype.card (Equiv.Perm X) by
    rw [hevent, htotal]; ring)

private noncomputable def freeEmbeddingEquiv {I : Type*} [Fintype I] (n : ℕ) :
    {e : I ↪ Copy n // Function.Injective (fun i => (e i).1)} ≃
      (I ↪ Fin n) × (I → Bool) where
  toFun e := (⟨fun i => (e.1 i).1, e.2⟩, fun i => (e.1 i).2)
  invFun fg := ⟨⟨fun i => (fg.1 i, fg.2 i), fun i j h =>
    fg.1.injective (congrArg Prod.fst h)⟩, fg.1.injective⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Prod.eta _
  right_inv fg := by
    apply Prod.ext
    · ext i; rfl
    · rfl

private theorem no_hit_range_iff {I : Type*} [Fintype I] {n : ℕ} (e : I ↪ Copy n) :
    ¬Hit (Finset.univ.image e) ↔ Function.Injective (fun i => (e i).1) := by
  classical
  constructor
  · intro hn i j hij
    apply e.injective
    apply Prod.ext hij
    by_contra hbool
    have hp : ∃ t, (t, false) ∈ Finset.univ.image e ∧
        (t, true) ∈ Finset.univ.image e := by
      refine ⟨(e i).1, ?_⟩
      cases hi : (e i).2 <;> cases hj : (e j).2
      · exact (hbool (hi.trans hj.symm)).elim
      · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl hi⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext hij.symm hj⟩⟩
      · exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext hij.symm hj⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl hi⟩⟩
      · exact (hbool (hi.trans hj.symm)).elim
    exact hn hp
  · intro hinj ⟨i, h0, h1⟩
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h0
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h1
    have hxy : x = y := hinj ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
    subst y
    have : (false : Bool) = true :=
      (congrArg Prod.snd hx).symm.trans (congrArg Prod.snd hy)
    cases this

theorem matching_no_hit_exact {n : ℕ} (A : Finset (Copy n)) :
    probability (badShore A) = noHitProbability n A.card := by
  classical
  let e : A ↪ Copy n := ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset (A ↪ Copy n) := Finset.univ.filter
    (fun f => Function.Injective (fun i => (f i).1))
  have hrange (σ : Equiv.Perm (Copy n)) :
      Finset.univ.image (restrictPermutation e σ) = moved A σ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_moved]
    constructor
    · rintro ⟨i, rfl⟩
      simp [restrictPermutation, e]
    · intro hx
      exact ⟨⟨σ.symm x, hx⟩, σ.apply_symm_apply x⟩
  have hevent : badShore A = Finset.univ.filter
      (fun σ : Equiv.Perm (Copy n) => restrictPermutation e σ ∈ T) := by
    ext σ
    simp only [badShore, T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hrange, no_hit_range_iff]
  have hT : T.card = n.descFactorial A.card * 2 ^ A.card := by
    have h := Fintype.card_congr (freeEmbeddingEquiv (I := A) n)
    simpa [T, Fintype.card_subtype, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_embedding_eq, Fintype.card_fun] using h
  rw [hevent, uniform_restriction e T, hT]
  simp only [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_coe]
  rw [Nat.mul_comm n 2]
  have hle : A.card ≤ 2 * n := by simpa [Nat.mul_comm] using A.card_le_univ
  have hc : (Nat.choose (2 * n) A.card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hle))
  have hf : (A.card.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero A.card
  unfold noHitProbability
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp [hf, hc]

theorem probability_mono {X : Type*} [Fintype X] {E F : Finset X} (h : E ⊆ F) :
    probability E ≤ probability F := by
  unfold probability
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

theorem no_hit_probability_le {n : ℕ} (A : Finset (Copy n)) (s : ℕ) (hs : s ≤ A.card) :
    probability (badShore A) ≤ noHitProbability n s := by
  classical
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hs
  have hsub : badShore A ⊆ badShore B := by
    intro σ hσ
    simp only [badShore, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro ⟨i, hi0, hi1⟩
    apply hσ
    exact ⟨i, (mem_moved _ _ _).mpr (hBA ((mem_moved _ _ _).mp hi0)),
      (mem_moved _ _ _).mpr (hBA ((mem_moved _ _ _).mp hi1))⟩
  calc
    probability (badShore A) ≤ probability (badShore B) := probability_mono hsub
    _ = noHitProbability n s := by rw [matching_no_hit_exact, hB]

end FrequencyUniqueness
