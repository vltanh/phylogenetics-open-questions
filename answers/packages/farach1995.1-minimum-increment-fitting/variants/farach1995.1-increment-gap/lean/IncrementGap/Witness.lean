import IncrementGap.Proof

namespace IncrementGap

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

theorem third_ne_left (k p : Fin 3) (h : k ≠ p) : third k p ≠ k := by
  fin_cases k <;> fin_cases p <;> simp_all [third]

theorem third_ne_right (k p : Fin 3) (h : k ≠ p) : third k p ≠ p := by
  fin_cases k <;> fin_cases p <;> simp_all [third]

theorem third_remaining (k p l : Fin 3) (hkp : k ≠ p) (hlk : l ≠ k)
    (hlt : l ≠ third k p) : l = p := by
  fin_cases k <;> fin_cases p <;> fin_cases l <;> simp_all [third]

theorem third_injective (k l p : Fin 3) (hk : k ≠ p) (hl : l ≠ p)
    (hkl : k ≠ l) : third k p ≠ third l p := by
  fin_cases k <;> fin_cases l <;> fin_cases p <;> simp_all [third]

theorem witness_same (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (x y : Label V C)
    (h : branch cl f p x = branch cl f p y) :
    (witness cl f p).d x y = |depth f p x - depth f p y| :=
  star_same _ _ _ _ _ h

theorem witness_diff (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (x y : Label V C)
    (h : branch cl f p x ≠ branch cl f p y) :
    (witness cl f p).d x y = depth f p x + depth f p y :=
  star_diff _ _ _ _ _ h

-- The table lemma covers the two possible ray relationships for every pair.
-- The concrete interval checks are established by witness_complete below.
theorem witness_table (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3)
    (same : ∀ x y, branch cl f p x = branch cl f p y →
      lower cl x y ≤ |depth f p x - depth f p y| ∧
      |depth f p x - depth f p y| ≤ lower cl x y + 4)
    (diff : ∀ x y, branch cl f p x ≠ branch cl f p y →
      lower cl x y ≤ depth f p x + depth f p y ∧
      depth f p x + depth f p y ≤ lower cl x y + 4) :
    Fits (lower cl) (witness cl f p) 4 := by
  intro x y
  by_cases h : branch cl f p x = branch cl f p y
  · rw [witness_same cl f p x y h]
    exact same x y h
  · rw [witness_diff cl f p x y h]
    exact diff x y h


theorem lower_symm (cl : C → Fin 3 → V × Bool) (x y : Label V C) :
    lower cl x y = lower cl y x := by
  classical
  cases x <;> cases y <;> simp [lower, eq_comm]

theorem wdist (cl : C → Fin 3 → V × Bool) (f : V → Bool) (p : C → Fin 3)
    (x y : Label V C) :
    (witness cl f p).d x y =
      if branch cl f p x = branch cl f p y then
        |depth f p x - depth f p y|
      else depth f p x + depth f p y := by
  split_ifs with h
  · exact witness_same cl f p x y h
  · exact witness_diff cl f p x y h

private theorem swap_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool) (p : C → Fin 3)
    (x y : Label V C)
    (h : lower cl x y ≤ (witness cl f p).d x y ∧
      (witness cl f p).d x y ≤ lower cl x y + 4) :
    lower cl y x ≤ (witness cl f p).d y x ∧
      (witness cl f p).d y x ≤ lower cl y x + 4 := by
  rw [lower_symm cl y x, (witness cl f p).d_symm y x]
  exact h

private theorem root_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool) (p : C → Fin 3)
    (x : Label V C) :
    lower cl .root x ≤ (witness cl f p).d .root x ∧
      (witness cl f p).d .root x ≤ lower cl .root x + 4 := by
  classical
  cases x <;> simp [wdist, lower, depth, branch] <;>
    split_ifs <;> norm_num at * <;> simp_all

private theorem hub_hub_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (i j : V) :
    lower cl (.hub i) (.hub j) ≤ (witness cl f p).d (.hub i) (.hub j) ∧
      (witness cl f p).d (.hub i) (.hub j) ≤ lower cl (.hub i) (.hub j) + 4 := by
  classical
  by_cases h : i = j
  · subst j
    norm_num [wdist, lower, depth, branch]
  · norm_num [wdist, lower, depth, branch, h]

private theorem hub_lit_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (i j : V) (b : Bool) :
    lower cl (.hub i) (.lit j b) ≤ (witness cl f p).d (.hub i) (.lit j b) ∧
      (witness cl f p).d (.hub i) (.lit j b) ≤ lower cl (.hub i) (.lit j b) + 4 := by
  classical
  by_cases h : i = j
  · subst j
    by_cases hb : b = f i
    · norm_num [wdist, lower, depth, branch, hb]
    · have hb' : f i ≠ b := Ne.symm hb
      norm_num [wdist, lower, depth, branch, hb, hb']
  · by_cases hb : b = f j <;> norm_num [wdist, lower, depth, branch, h, hb]

private theorem hub_aux_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (i : V) (c : C) (k : Fin 3) :
    lower cl (.hub i) (.aux c k) ≤ (witness cl f p).d (.hub i) (.aux c k) ∧
      (witness cl f p).d (.hub i) (.aux c k) ≤ lower cl (.hub i) (.aux c k) + 4 := by
  classical
  by_cases hk : k = p c
  · norm_num [wdist, lower, depth, branch, hk]
  · simp [wdist, lower, depth, branch, hk] <;> split_ifs <;> norm_num

private theorem lit_lit_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (i j : V) (b b' : Bool) :
    lower cl (.lit i b) (.lit j b') ≤ (witness cl f p).d (.lit i b) (.lit j b') ∧
      (witness cl f p).d (.lit i b) (.lit j b') ≤ lower cl (.lit i b) (.lit j b') + 4 := by
  classical
  by_cases hi : i = j
  · subst j
    cases b <;> cases b' <;> cases hf : f i <;>
      norm_num [wdist, lower, depth, branch, hf]
  · by_cases hb : b = f i <;> by_cases hb' : b' = f j <;>
      norm_num [wdist, lower, depth, branch, hi, hb, hb']

private theorem aux_lit_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (pivot : ∀ c, (cl c (p c)).2 ≠ f (cl c (p c)).1)
    (c : C) (k : Fin 3) (i : V) (b : Bool) :
    lower cl (.aux c k) (.lit i b) ≤ (witness cl f p).d (.aux c k) (.lit i b) ∧
      (witness cl f p).d (.aux c k) (.lit i b) ≤ lower cl (.aux c k) (.lit i b) + 4 := by
  classical
  by_cases hk : k = p c
  · by_cases hc : covered cl c k i b <;> by_cases hb : b = f i <;>
      norm_num [wdist, lower, depth, branch, hk, hc, hb] <;> simp_all <;> norm_num
  · by_cases hr : cl c (third k (p c)) = (i,b)
    · have hc : covered cl c k i b := ⟨third k (p c), third_ne_left k (p c) hk, hr⟩
      by_cases hb : b = f i <;>
        norm_num [wdist, lower, depth, branch, hk, hr, hc, hb] <;> simp_all <;> norm_num
    · by_cases hc : covered cl c k i b
      · obtain ⟨l, hl, heq⟩ := hc
        have hlt : l ≠ third k (p c) := by
          intro e
          apply hr
          simpa [e] using heq
        have hp : l = p c := third_remaining k (p c) l hk hl hlt
        have hp' : cl c (p c) = (i,b) := by simpa [hp] using heq
        have hb : b ≠ f i := by
          have h := pivot c
          rw [hp'] at h
          exact h
        have hc' : covered cl c k i b := ⟨l,hl,heq⟩
        norm_num [wdist, lower, depth, branch, hk, hr, hc', hb]
      · by_cases hb : b = f i <;>
          norm_num [wdist, lower, depth, branch, hk, hr, hc, hb] <;> simp_all <;> norm_num

private theorem aux_aux_bounds (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (c c' : C) (k l : Fin 3) :
    lower cl (.aux c k) (.aux c' l) ≤ (witness cl f p).d (.aux c k) (.aux c' l) ∧
      (witness cl f p).d (.aux c k) (.aux c' l) ≤ lower cl (.aux c k) (.aux c' l) + 4 := by
  classical
  by_cases hc : c = c'
  · subst c'
    by_cases hkl : k = l
    · subst l
      norm_num [lower, Geometry.d_self]
    · by_cases hk : k = p c
      · have hl : l ≠ p c := by intro e; exact hkl (hk.trans e.symm)
        norm_num [wdist, lower, depth, branch, hkl, hk, hl, Ne.symm hl]
      · by_cases hl : l = p c
        · norm_num [wdist, lower, depth, branch, hkl, hk, hl]
        · have ht := third_injective k l (p c) hk hl hkl
          have hr : cl c (third k (p c)) ≠ cl c (third l (p c)) :=
            fun h => distinct c _ _ ht (congrArg Prod.fst h)
          norm_num [wdist, lower, depth, branch, hkl, hk, hl, hr]
  · by_cases hk : k = p c <;> by_cases hl : l = p c' <;>
      simp [wdist, lower, depth, branch, hc, hk, hl] <;>
      (try split_ifs) <;> norm_num

/-- All pair classes of the explicit star satisfy the exact input intervals. -/
theorem witness_complete (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (pivot : ∀ c, (cl c (p c)).2 ≠ f (cl c (p c)).1)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1) :
    Fits (lower cl) (witness cl f p) 4 := by
  intro x y
  cases x with
  | root => exact root_bounds cl f p y
  | hub i =>
    cases y with
    | root => exact swap_bounds cl f p _ _ (root_bounds cl f p (.hub i))
    | hub j => exact hub_hub_bounds cl f p i j
    | lit j b => exact hub_lit_bounds cl f p i j b
    | aux c k => exact hub_aux_bounds cl f p i c k
  | lit i b =>
    cases y with
    | root => exact swap_bounds cl f p _ _ (root_bounds cl f p (.lit i b))
    | hub j => exact swap_bounds cl f p _ _ (hub_lit_bounds cl f p j i b)
    | lit j b' => exact lit_lit_bounds cl f p i j b b'
    | aux c k => exact swap_bounds cl f p _ _ (aux_lit_bounds cl f p pivot c k i b)
  | aux c k =>
    cases y with
    | root => exact swap_bounds cl f p _ _ (root_bounds cl f p (.aux c k))
    | hub i => exact swap_bounds cl f p _ _ (hub_aux_bounds cl f p i c k)
    | lit i b => exact aux_lit_bounds cl f p pivot c k i b
    | aux c' l => exact aux_aux_bounds cl f p distinct c c' k l

/-- The yes-direction and the entire strict no-gap interval. -/
theorem gap_characterization (cl : C → Fin 3 → V × Bool)
    (other : ∀ i : V, ∃ j : V, i ≠ j)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (δ : ℝ) (hδ : 0 ≤ δ) (gap : δ < 1/8) :
    (∃ f, Satisfies cl f) ↔
      ∃ G : Geometry (Label V C), G.h .root = 0 ∧ Fits (lower cl) G (4+δ) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    unfold Satisfies at hf
    choose p hp using hf
    refine ⟨witness cl f p, rfl, ?_⟩
    intro x y
    obtain ⟨h1,h2⟩ := witness_complete cl f p hp distinct x y
    exact ⟨h1, by linarith⟩
  · rintro ⟨G,hroot,hfit⟩
    exact gap_soundness G cl hroot δ hδ gap other distinct hfit

end IncrementGap
