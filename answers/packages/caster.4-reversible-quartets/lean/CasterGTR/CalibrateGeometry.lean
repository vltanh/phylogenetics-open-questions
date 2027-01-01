module

public import CasterGTR.ExactClock

/-!
# Quartet comparisons with a reference taxon

Dividing a pair similarity by the product of the similarities to a reference
taxon preserves the order of the quartet products. The normalized similarities
satisfy the ultrametric inequality. A cherry then converts the strict product
comparison to a strict comparison of sums.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Caster Wastral

namespace CasterGTR.Calibration

variable {X : Type*} [Fintype X] [DecidableEq X] {σ : SpeciesTree X}
  {S : X → X → ℝ}

/-- Pair similarity relative to the reference taxon. A pair containing
the reference makes no contribution to a quartet score. -/
def anchor (S : X → X → ℝ) (r a b : X) : ℝ :=
  if a = r ∨ b = r then 0 else S a b / (S a r * S b r)

private def relativeSimilarity (S : X → X → ℝ) (r a b : X) : ℝ := S a b / (S a r * S b r)

private theorem triangle (hsym : ∀ x y, S x y = S y x)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (a b c : X) : S a c ≤ S a b ∨ S b c ≤ S a b := by
  rcases ExactClock.triple_heights σ c a b with h | h
  · rw [pair_comm c a] at h
    exact Or.inl (hle _ _ _ h)
  · rw [pair_comm a b, pair_comm c b] at h
    exact Or.inr ((hle _ _ _ h).trans_eq (hsym b a))

/-- Each triangle bounds at least one of its other entries. Combining
the bounds matches a crossed product to the two factors on the right. -/
private theorem four_point (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (a b c d : X) :
    S a c * S b d ≤ S a b * S c d ∨ S b c * S a d ≤ S a b * S c d := by
  have h₁ := triangle hsym hle a b c
  have h₂ := triangle hsym hle a b d
  have h₃ := triangle hsym hle c d a
  have h₄ := triangle hsym hle c d b
  rw [hsym c a, hsym d a] at h₃
  rw [hsym c b, hsym d b] at h₄
  have cases' : (S a c ≤ S a b ∧ S b d ≤ S c d) ∨ (S a c ≤ S c d ∧ S b d ≤ S a b) ∨
      (S b c ≤ S a b ∧ S a d ≤ S c d) ∨ (S b c ≤ S c d ∧ S a d ≤ S a b) := by grind
  rcases cases' with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl (mul_le_mul h k (hpos _ _).le (hpos _ _).le)
  · exact Or.inl ((mul_le_mul h k (hpos _ _).le (hpos _ _).le).trans_eq (mul_comm _ _))
  · exact Or.inr (mul_le_mul h k (hpos _ _).le (hpos _ _).le)
  · exact Or.inr ((mul_le_mul h k (hpos _ _).le (hpos _ _).le).trans_eq (mul_comm _ _))

private theorem ratio_triangle (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (r a b c : X) :
    relativeSimilarity S r a c ≤ relativeSimilarity S r a b ∨ relativeSimilarity S r b c ≤ relativeSimilarity S r a b := by
  have ha := hpos a r
  have hb := hpos b r
  have hc := hpos c r
  rcases four_point hsym hpos hle a b c r with h | h
  · left
    unfold relativeSimilarity
    field_simp
    exact h.trans_eq (mul_comm _ _)
  · right
    unfold relativeSimilarity
    field_simp
    exact h.trans_eq (mul_comm _ _)

private theorem cherry_similarity (hsym : ∀ x y, S x y = S y x)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    {A : Finset X} (hA : A ∈ σ.clusters) {a b c : X} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    S a c = S b c := by
  have h := (ExactClock.cherry_heights hA ha hb hc).2
  rw [pair_comm a c, pair_comm b c] at h
  rw [hsym a c, hsym b c]
  exact le_antisymm (hle _ _ _ h.ge) (hle _ _ _ h.le)

private theorem cherry_product (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (hlt : ∀ x y z, speciesHeight σ {x,y} < speciesHeight σ {x,z} → S x z < S x y)
    (r : X) {A : Finset X} (hA : A ∈ σ.clusters) {a b c d : X}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    relativeSimilarity S r a c * relativeSimilarity S r b d < relativeSimilarity S r a b * relativeSimilarity S r c d := by
  have h₁ := hlt _ _ _ (ExactClock.cherry_heights hA ha hb hc).1
  have h₂ := hlt _ _ _ (ExactClock.cherry_heights hA ha hb hd).1
  have hp : S a c * S b d < S a b * S c d := by
    rw [← cherry_similarity hsym hle hA ha hb hd]
    have hh := triangle hsym hle c d a
    rw [hsym c a, hsym d a] at hh
    rcases hh with h | h
    · rw [mul_comm]
      exact (mul_lt_mul_of_pos_right h₂ (hpos a c)).trans_le (mul_le_mul_of_nonneg_left h (hpos a b).le)
    · exact (mul_lt_mul_of_pos_right h₁ (hpos a d)).trans_le (mul_le_mul_of_nonneg_left h (hpos a b).le)
  unfold relativeSimilarity
  rw [div_mul_div_comm, div_mul_div_comm,
    show S a r * S c r * (S b r * S d r) = S a r * S b r * (S c r * S d r) by ring]
  exact div_lt_div_of_pos_right hp (mul_pos (mul_pos (hpos _ _) (hpos _ _))
    (mul_pos (hpos _ _) (hpos _ _)))

private theorem sum_lt_of_product_lt {x y u v : ℝ} (hp : x*y < u*v)
    (hx : x ≤ u) (hy : y ≤ u) (hv : x ≤ v ∨ y ≤ v) : x+y < u+v := by
  by_contra! h
  rcases hv with h' | h'
  · rw [show x = v by linarith, show y = u by linarith, mul_comm] at hp
    exact lt_irrefl _ hp
  · rw [show x = u by linarith, show y = v by linarith] at hp
    exact lt_irrefl _ hp

/-- If the reference lies outside the cherry cluster, its tips have the
same similarity to the reference. If it lies inside, the ratios to either
outside tip agree for each cherry tip. -/
private theorem crossed_ratios (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (r : X) {A : Finset X} (hA : A ∈ σ.clusters) {a b c d : X}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    let K := relativeSimilarity S r
    (K a c = K b c ∧ K a d = K b d) ∨ (K a c = K a d ∧ K b c = K b d) := by
  by_cases hr : r ∈ A
  · have he (x y : X) (hx : x ∈ A) (hy : y ∉ A) : relativeSimilarity S r x y = 1 / S x r := by
      rw [relativeSimilarity, hsym y r, ← cherry_similarity hsym hle hA hx hr hy, div_mul_eq_div_div_swap,
        div_self (hpos x y).ne']
    exact Or.inr ⟨(he a c ha hc).trans (he a d ha hd).symm,
      (he b c hb hc).trans (he b d hb hd).symm⟩
  · left
    simp only [relativeSimilarity, cherry_similarity hsym hle hA ha hb hr, cherry_similarity hsym hle hA ha hb hc,
      cherry_similarity hsym hle hA ha hb hd, and_self]

private theorem ratio_comparison (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (hlt : ∀ x y z, speciesHeight σ {x,y} < speciesHeight σ {x,z} → S x z < S x y)
    (r : X) {A : Finset X} (hA : A ∈ σ.clusters) {a b c d : X}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (hd : d ∉ A) :
    let K := relativeSimilarity S r
    K a c + K b d < K a b + K c d ∧ K a c + K b d = K a d + K b c := by
  have hs (x y : X) : relativeSimilarity S r x y = relativeSimilarity S r y x := by
    rw [relativeSimilarity, relativeSimilarity, hsym x y, mul_comm]
  have hp := cherry_product hsym hpos hle hlt r hA ha hb hc hd
  have h₁ := ratio_triangle hsym hpos hle r a b c
  have h₂ := ratio_triangle hsym hpos hle r a b d
  have h₃ := ratio_triangle hsym hpos hle r c d a
  have h₄ := ratio_triangle hsym hpos hle r c d b
  rw [hs c a, hs d a] at h₃
  rw [hs c b, hs d b] at h₄
  dsimp only
  rcases crossed_ratios hsym hpos hle r hA ha hb hc hd with ⟨h, k⟩ | ⟨h, k⟩
  · rw [← h] at h₁
    rw [k] at h₂ h₃
    rw [← h, k]
    exact ⟨sum_lt_of_product_lt hp (h₁.elim id id) (h₂.elim id id) h₃, add_comm _ _⟩
  · rw [← h] at h₃
    rw [k] at h₁ h₄
    rw [← h, k]
    rw [mul_comm (relativeSimilarity S r a b)] at hp
    rw [add_comm (relativeSimilarity S r a b)]
    exact ⟨sum_lt_of_product_lt hp (h₃.elim id id) (h₄.elim id id) h₁, rfl⟩

omit [Fintype X] in
private theorem anchor_eq (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (r : X) {a b : X} (hab : a ≠ b) :
    anchor S r a b = relativeSimilarity S r a b - (if a = r then 1 / S r r else 0) -
      (if b = r then 1 / S r r else 0) := by
  by_cases ha : a = r
  · subst a
    simp [anchor, relativeSimilarity, hab.symm, hsym b r, div_mul_eq_div_div_swap, (hpos r b).ne']
  by_cases hb : b = r
  · subst b
    simp [anchor, relativeSimilarity, ha, div_mul_eq_div_div, (hpos a r).ne']
  simp [anchor, relativeSimilarity, ha, hb]

omit [Fintype X] in
/-- A reference present in the quartet contributes the same term in every
pairing. The contribution vanishes when the reference lies outside it. -/
private theorem quartet_correction (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (r : X) (e : Fin 4 ↪ X) :
    let K := fun i j => anchor S r (e i) (e j)
    let L := fun i j => relativeSimilarity S r (e i) (e j)
    ∃ C, K 0 1 + K 2 3 = L 0 1 + L 2 3 - C ∧
      K 0 2 + K 1 3 = L 0 2 + L 1 3 - C ∧ K 0 3 + K 1 2 = L 0 3 + L 1 2 - C := by
  let f (i : Fin 4) := if e i = r then 1 / S r r else 0
  have h (i j : Fin 4) (hij : i ≠ j) :
      anchor S r (e i) (e j) = relativeSimilarity S r (e i) (e j) - f i - f j :=
    anchor_eq hsym hpos r (e.injective.ne hij)
  dsimp only
  refine ⟨f 0 + f 1 + f 2 + f 3, ?_, ?_, ?_⟩
  · rw [h 0 1 (by decide), h 2 3 (by decide)]
    ring
  · rw [h 0 2 (by decide), h 1 3 (by decide)]
    ring
  · rw [h 0 3 (by decide), h 1 2 (by decide)]
    ring

/-- A decreasing positive similarity gives the displayed quartet a
strict advantage over the tied alternatives for every reference taxon. Paper `lem:geometry`. -/
theorem anchor_comparison (hsym : ∀ x y, S x y = S y x) (hpos : ∀ x y, 0 < S x y)
    (hle : ∀ x y z, speciesHeight σ {x,y} ≤ speciesHeight σ {x,z} → S x z ≤ S x y)
    (hlt : ∀ x y z, speciesHeight σ {x,y} < speciesHeight σ {x,z} → S x z < S x y)
    (r : X) {e : Fin 4 ↪ X} {U : QuartetSpeciesTree} (hS : U.IsInducedBy σ e) :
    let K := fun i j => anchor S r (e i) (e j)
    K 0 2 + K 1 3 < K 0 1 + K 2 3 ∧ K 0 2 + K 1 3 = K 0 3 + K 1 2 := by
  obtain ⟨A, hA, ha, hb, hc, hd⟩ := ExactClock.induced_cherry hS
  have h := ratio_comparison hsym hpos hle hlt r hA ha hb hc hd
  obtain ⟨C, h₁, h₂, h₃⟩ := quartet_correction hsym hpos r e
  dsimp only
  rw [h₁, h₂, h₃]
  exact ⟨sub_lt_sub_right h.1 C, congrArg (· - C) h.2⟩

omit [Fintype X] in
/-- A constant similarity gives equal scores to all pairings. -/
theorem anchor_one (r : X) (e : Fin 4 ↪ X) :
    let K := fun i j => anchor (fun _ _ => 1) r (e i) (e j)
    K 0 2 + K 1 3 = K 0 1 + K 2 3 ∧ K 0 2 + K 1 3 = K 0 3 + K 1 2 := by
  obtain ⟨C, h₁, h₂, h₃⟩ := quartet_correction (S := fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ => one_pos) r e
  dsimp only
  rw [h₁, h₂, h₃]
  simp [relativeSimilarity]

end CasterGTR.Calibration
