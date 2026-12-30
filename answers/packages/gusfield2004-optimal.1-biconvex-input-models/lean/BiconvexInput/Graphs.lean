module

public import BiconvexInput.Defs

@[expose] public section

namespace BiconvexInput

private theorem adj_symm {L R : Type*} {E : BiGraph L R} {a b : L ⊕ R}
    (h : Adj E a b) : Adj E b a := by
  cases a <;> cases b <;> simp [Adj] at h ⊢ <;> assumption

private theorem walk_single {L R : Type*} {E : BiGraph L R} {a b : L ⊕ R}
    (h : Adj E a b) : Walk E a b :=
  .step (.refl a) h

private theorem walk_trans {L R : Type*} {E : BiGraph L R} {a b c : L ⊕ R}
    (h : Walk E a b) (k : Walk E b c) : Walk E a c := by
  induction k with
  | refl => exact h
  | step _ e ih => exact .step ih e

private theorem walk_symm {L R : Type*} {E : BiGraph L R} {a b : L ⊕ R}
    (h : Walk E a b) : Walk E b a := by
  induction h with
  | refl => exact .refl _
  | step _ e ih => exact walk_trans (walk_single (adj_symm e)) ih

theorem connected_of_hub {L R : Type*} {E : BiGraph L R}
    (hub : L ⊕ R) (h : ∀ v, Walk E hub v) : Connected E := by
  intro a b
  exact walk_trans (walk_symm (h a)) (h b)

theorem connected_mono {L R : Type*} {E F : BiGraph L R}
    (h : ∀ x y, E x y → F x y) (hc : Connected E) : Connected F := by
  intro a b
  have ha : ∀ a b, Adj E a b → Adj F a b := by
    intro a b hab
    cases a <;> cases b
    · exact False.elim hab
    · exact h _ _ hab
    · exact h _ _ hab
    · exact False.elim hab
  induction hc a b with
  | refl => exact .refl _
  | step _ e ih => exact .step ih (ha _ _ e)

theorem coverBase_connected (p q : ℕ) : Connected (coverBase p q) := by
  let x₀ : Fin (p+1) := ⟨0, by omega⟩
  let y₀ : Fin (q+1) := ⟨0, by omega⟩
  apply connected_of_hub (.inl x₀)
  intro v
  cases v with
  | inl x =>
    exact .step (walk_single (show Adj (coverBase p q) (.inl x₀) (.inr y₀) by
      simp [Adj, coverBase, x₀])) (by simp [Adj, coverBase, y₀])
  | inr y => exact walk_single (by simp [Adj, coverBase, x₀])

theorem coverPlus_connected {p q : ℕ} (a : Fin p) (b : Fin q) :
    Connected (coverPlus a b) := by
  exact connected_mono (fun _ _ h => Or.inl h) (coverBase_connected p q)

theorem coverBase_chain (p q : ℕ) : Chain (coverBase p q) := by
  intro x x'
  by_cases hx : x.val = 0
  · exact Or.inr (fun _ _ => Or.inl hx)
  · exact Or.inl (fun y h => Or.inr (h.resolve_left hx))

theorem coverPlus_chain {p q : ℕ} (a : Fin p) (b : Fin q) :
    Chain (coverPlus a b) := by
  intro x x'
  by_cases hx : x.val = 0
  · exact Or.inr (fun _ _ => Or.inl (Or.inl hx))
  by_cases hx' : x'.val = 0
  · exact Or.inl (fun _ _ => Or.inl (Or.inl hx'))
  by_cases hxa : x.val = a.val+1
  · right
    intro y hy
    rcases hy with (h | h) | h
    · exact False.elim (hx' h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨hxa, h.2⟩
  · left
    intro y hy
    rcases hy with (h | h) | h
    · exact False.elim (hx h)
    · exact Or.inl (Or.inr h)
    · exact False.elim (hxa h.1)

theorem coverBase_biconvex (p q : ℕ) : Biconvex (coverBase p q) := by
  refine ⟨Fin.val, Fin.val, Fin.val_injective, Fin.val_injective, ?_, ?_⟩
  · intro x a b c hab hbc hxa hxc
    simp only [coverBase] at *
    omega
  · intro y a b c hab hbc hay hcy
    simp only [coverBase] at *
    omega

theorem specialRank_injective {p : ℕ} (a : Fin p) :
    Function.Injective (specialRank a) := by
  intro x y h
  apply Fin.ext
  unfold specialRank at h
  split_ifs at h <;> omega

private theorem specialRank_le_zero {p : ℕ} (a : Fin p) (x : Fin (p+1)) :
    specialRank a x ≤ 0 ↔ x.val = 0 := by
  unfold specialRank
  split_ifs <;> omega

private theorem specialRank_le_one {p : ℕ} (a : Fin p) (x : Fin (p+1)) :
    specialRank a x ≤ 1 ↔ x.val = 0 ∨ x.val = a.val+1 := by
  unfold specialRank
  split_ifs <;> omega

private theorem coverPlus_row_convex {p q : ℕ} (a : Fin p) (b : Fin q) :
    RowConvex (coverPlus a b) (specialRank b) := by
  intro x u v w huv hvw hxu hxw
  by_cases hx : x.val = 0
  · exact Or.inl (Or.inl hx)
  by_cases hxa : x.val = a.val+1
  · have hw : w.val = 0 ∨ w.val = b.val+1 := by
      rcases hxw with (h | h) | h
      · exact False.elim (hx h)
      · exact Or.inl h
      · exact Or.inr h.2
    have hv := (specialRank_le_one b v).mp
      (hvw.trans ((specialRank_le_one b w).mpr hw))
    rcases hv with hv | hv
    · exact Or.inl (Or.inr hv)
    · exact Or.inr ⟨hxa, hv⟩
  · have hw : w.val = 0 := by
      rcases hxw with (h | h) | h
      · exact False.elim (hx h)
      · exact h
      · exact False.elim (hxa h.1)
    exact Or.inl (Or.inr ((specialRank_le_zero b v).mp
      (hvw.trans ((specialRank_le_zero b w).mpr hw))))

theorem coverPlus_biconvex {p q : ℕ} (a : Fin p) (b : Fin q) :
    Biconvex (coverPlus a b) := by
  refine ⟨specialRank a, specialRank b, specialRank_injective a,
    specialRank_injective b, coverPlus_row_convex a b, ?_⟩
  have h := coverPlus_row_convex b a
  simpa only [RowConvex, coverPlus, coverBase, or_comm, and_comm] using h

/-- A matching is a lower-bound certificate for every vertex cover. -/
theorem matching_lower_bound {L R : Type*} [DecidableEq L] [DecidableEq R]
    {E : BiGraph L R} {k : ℕ} (l : Fin k → L) (r : Fin k → R)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (he : ∀ i, E (l i) (r i)) (A : Finset L) (B : Finset R)
    (hc : Covers E A B) : k ≤ A.card + B.card := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun i => l i ∈ A)
  have hA : S.card ≤ A.card := by
    rw [← Finset.card_image_of_injective S hl]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hB : (Finset.univ \ S).card ≤ B.card := by
    rw [← Finset.card_image_of_injective (Finset.univ \ S) hr]
    apply Finset.card_le_card
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hnot : l i ∉ A := by
      intro hmem
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact (hc (l i) (r i) (he i)).resolve_left hnot
  have hsum : (Finset.univ \ S).card + S.card = k := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

theorem coverBase_number {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    CoverNumber (coverBase p q) 2 := by
  let x₀ : Fin (p+1) := ⟨0, by omega⟩
  let x₁ : Fin (p+1) := ⟨1, by omega⟩
  let y₀ : Fin (q+1) := ⟨0, by omega⟩
  let y₁ : Fin (q+1) := ⟨1, by omega⟩
  constructor
  · refine ⟨{x₀}, {y₀}, ?_, by simp⟩
    intro x y h
    rcases h with hx | hy
    · left
      apply Finset.mem_singleton.mpr
      apply Fin.ext
      exact hx
    · right
      apply Finset.mem_singleton.mpr
      apply Fin.ext
      exact hy
  · intro A B h
    apply matching_lower_bound ![x₀, x₁] ![y₁, y₀] _ _ _ A B h
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x₀, x₁, Fin.ext_iff]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [y₀, y₁, Fin.ext_iff]
    · intro i
      fin_cases i <;> simp [coverBase, x₀, x₁, y₀, y₁]

theorem coverPlus_number {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) : CoverNumber (coverPlus a b) 3 := by
  let a' : Fin p := ⟨if a.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  let b' : Fin q := ⟨if b.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have ha' : a'.val ≠ a.val := by dsimp [a']; split_ifs <;> omega
  have hb' : b'.val ≠ b.val := by dsimp [b']; split_ifs <;> omega
  let x₀ : Fin (p+1) := ⟨0, by omega⟩
  let xa : Fin (p+1) := ⟨a.val+1, by omega⟩
  let xa' : Fin (p+1) := ⟨a'.val+1, by omega⟩
  let y₀ : Fin (q+1) := ⟨0, by omega⟩
  let yb : Fin (q+1) := ⟨b.val+1, by omega⟩
  let yb' : Fin (q+1) := ⟨b'.val+1, by omega⟩
  constructor
  · refine ⟨{x₀, xa}, {y₀}, ?_, ?_⟩
    · intro x y h
      rcases h with (hx | hy) | ⟨hx, _⟩
      · left
        apply Finset.mem_insert.mpr
        left
        apply Fin.ext
        exact hx
      · right
        apply Finset.mem_singleton.mpr
        apply Fin.ext
        exact hy
      · left
        apply Finset.mem_insert_of_mem
        apply Finset.mem_singleton.mpr
        apply Fin.ext
        exact hx
    · have hne : x₀ ≠ xa := by
        intro heq
        have heqv := congrArg Fin.val heq
        dsimp [x₀, xa] at heqv
        omega
      simp [hne]
  · intro A B h
    apply matching_lower_bound ![xa', xa, x₀] ![y₀, yb, yb'] _ _ _ A B h
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [xa', xa, x₀, Fin.ext_iff]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [yb', yb, y₀, Fin.ext_iff]
    · intro i
      fin_cases i <;> simp [coverPlus, coverBase, xa', xa, x₀, yb', yb, y₀]

theorem recognitionBase_biconvex (p q : ℕ) :
    Biconvex (recognitionBase p q) := by
  refine ⟨Fin.val, Fin.val, Fin.val_injective, Fin.val_injective, ?_, ?_⟩
  · intro x a b c hab hbc hxa hxc
    simp only [recognitionBase] at *
    omega
  · intro y a b c hab hbc hay hcy
    simp only [recognitionBase] at *
    omega

theorem recognitionBase_connected (p q : ℕ) :
    Connected (recognitionBase p q) := by
  let u : Fin (p+2) := ⟨p, by omega⟩
  let v : Fin (p+2) := ⟨p+1, by omega⟩
  let s : Fin (q+2) := ⟨0, by omega⟩
  let t : Fin (q+2) := ⟨1, by omega⟩
  have hut : Walk (recognitionBase p q) (.inl u) (.inr t) :=
    walk_single (by simp [Adj, recognitionBase, u, t])
  have huv : Walk (recognitionBase p q) (.inl u) (.inl v) :=
    .step hut (by simp [Adj, recognitionBase, v, t])
  apply connected_of_hub (.inl u)
  intro z
  cases z with
  | inl x =>
    by_cases hx : x.val ≤ p
    · exact .step (walk_single (show Adj (recognitionBase p q) (.inl u) (.inr s) by
        simp [Adj, recognitionBase, u, s])) (by
          dsimp [Adj, recognitionBase, s]
          omega)
    · have hxeq : x = v := by apply Fin.ext; have := x.isLt; dsimp [v]; omega
      simpa [hxeq] using huv
  | inr y =>
    by_cases hy : y.val ≤ 1
    · exact walk_single (by simp [Adj, recognitionBase, u, hy])
    · exact .step huv (by dsimp [Adj, recognitionBase, v]; omega)

theorem recognitionPlus_connected {p q : ℕ} (a : Fin p) (b : Fin q) :
    Connected (recognitionPlus a b) := by
  exact connected_mono (fun _ _ h => Or.inl h) (recognitionBase_connected p q)

/-- Three rows containing the three different two-subsets of three columns
cannot all have interval neighborhoods, in any column order. -/
theorem six_cycle_obstruction {L R : Type*} {E : BiGraph L R}
    (x₀ x₁ x₂ : L) (y₀ y₁ y₂ : R)
    (h00 : E x₀ y₀) (h02 : E x₀ y₂) (h01 : ¬ E x₀ y₁)
    (h10 : E x₁ y₀) (h11 : E x₁ y₁) (h12 : ¬ E x₁ y₂)
    (h21 : E x₂ y₁) (h22 : E x₂ y₂) (h20 : ¬ E x₂ y₀) : ¬ Biconvex E := by
  rintro ⟨l, r, hl, hr, hc, hc'⟩
  have hA : ¬ (r y₀ ≤ r y₁ ∧ r y₁ ≤ r y₂) :=
    fun h => h01 (hc x₀ y₀ y₁ y₂ h.1 h.2 h00 h02)
  have hB : ¬ (r y₂ ≤ r y₁ ∧ r y₁ ≤ r y₀) :=
    fun h => h01 (hc x₀ y₂ y₁ y₀ h.1 h.2 h02 h00)
  have hC : ¬ (r y₀ ≤ r y₂ ∧ r y₂ ≤ r y₁) :=
    fun h => h12 (hc x₁ y₀ y₂ y₁ h.1 h.2 h10 h11)
  have hD : ¬ (r y₁ ≤ r y₂ ∧ r y₂ ≤ r y₀) :=
    fun h => h12 (hc x₁ y₁ y₂ y₀ h.1 h.2 h11 h10)
  have hE : ¬ (r y₁ ≤ r y₀ ∧ r y₀ ≤ r y₂) :=
    fun h => h20 (hc x₂ y₁ y₀ y₂ h.1 h.2 h21 h22)
  have hF : ¬ (r y₂ ≤ r y₀ ∧ r y₀ ≤ r y₁) :=
    fun h => h20 (hc x₂ y₂ y₀ y₁ h.1 h.2 h22 h21)
  omega

theorem recognitionPlus_not_biconvex {p q : ℕ} (a : Fin p) (b : Fin q) :
    ¬ Biconvex (recognitionPlus a b) := by
  let x₀ : Fin (p+2) := ⟨a.val, by omega⟩
  let x₁ : Fin (p+2) := ⟨p, by omega⟩
  let x₂ : Fin (p+2) := ⟨p+1, by omega⟩
  let y₀ : Fin (q+2) := ⟨0, by omega⟩
  let y₁ : Fin (q+2) := ⟨1, by omega⟩
  let y₂ : Fin (q+2) := ⟨b.val+2, by omega⟩
  have ha := a.isLt
  have hb := b.isLt
  apply six_cycle_obstruction x₀ x₁ x₂ y₀ y₁ y₂ <;>
    dsimp [recognitionPlus, recognitionBase, x₀, x₁, x₂, y₀, y₁, y₂]
  all_goals simp only [Nat.mod_eq_of_lt (show 1 < q + 2 by omega)]
  all_goals simp_all
  all_goals omega

/-- An approximation factor below 3/2 separates the two cover values. -/
theorem approximation_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) (ρ : ℝ) (hρ : ρ < 3/2)
    (A₀ A₁ : Finset (Fin (p+1))) (B₀ B₁ : Finset (Fin (q+1)))
    (h₀ : ((A₀.card+B₀.card : ℕ) : ℝ) ≤ ρ*2)
    (h₁ : Covers (coverPlus a b) A₁ B₁) :
    A₀.card+B₀.card < 3 ∧ 3 ≤ A₁.card+B₁.card := by
  constructor
  · have hlt : ((A₀.card+B₀.card : ℕ) : ℝ) < 3 := by linarith
    exact_mod_cast hlt
  · exact (coverPlus_number hp hq a b).2 A₁ B₁ h₁

end BiconvexInput
