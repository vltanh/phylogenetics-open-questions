import IncrementGap.Defs

namespace IncrementGap

variable {A : Type*}

theorem Geometry.d_symm (G : Geometry A) (x y : A) : G.d x y = G.d y x := by
  unfold Geometry.d
  rw [G.g_symm x y]
  ring

theorem Geometry.d_self (G : Geometry A) (x : A) : G.d x x = 0 := by
  simp [Geometry.d, G.g_diag]
  ring

theorem Geometry.chain (G : Geometry A) (x y z : A) (b : ℝ)
    (hxy : b < G.g x y) (hyz : b < G.g y z) : b < G.g x z := by
  have ht := G.g_trans x y z
  by_cases h : G.g x y ≤ G.g y z
  · rw [min_eq_left h] at ht
    linarith
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))] at ht
    linarith

theorem Geometry.separated (G : Geometry A) (x a y b : A) (e : ℝ)
    (hxa : e < G.g x a) (hyb : e < G.g y b) (hab : G.g a b ≤ e) :
    G.g x y ≤ e := by
  by_contra! h
  have hax : e < G.g a x := by simpa only [G.g_symm a x] using hxa
  have h1 := G.chain a x y e hax h
  have h2 := G.chain a y b e h1 hyb
  linarith

theorem Geometry.max_height (G : Geometry A) (x y a : A) (r δ : ℝ)
    (hxy : 2*r ≤ G.d x y) (hxa : G.d x a ≤ r+δ)
    (hya : G.d y a ≤ r+δ) :
    r + G.h a - δ ≤ max (G.h x) (G.h y) := by
  have ht := G.g_trans x a y
  rw [G.g_symm a y] at ht
  unfold Geometry.d at hxy hxa hya
  by_cases h : G.g x a ≤ G.g y a
  · rw [min_eq_left h] at ht
    have h' : r + G.h a - δ ≤ G.h y := by linarith
    exact le_trans h' (le_max_right _ _)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))] at ht
    have h' : r + G.h a - δ ≤ G.h x := by linarith
    exact le_trans h' (le_max_left _ _)

theorem soundness {V C : Type*} (G : Geometry A)
    (lit : V → Bool → A) (hub : V → A)
    (cl : C → Fin 3 → V × Bool) (aux : C → Fin 3 → A)
    (r δ : ℝ) (hδ : 0 ≤ δ) (gap : δ < 1/8)
    (other : ∀ i : V, ∃ j : V, i ≠ j)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (H : Constraints G lit hub cl aux r δ) :
    ∃ f, Satisfies cl f := by
  classical
  let f : V → Bool := fun i =>
    if G.h (lit i false) ≤ G.h (lit i true) then true else false
  have fmax : ∀ i b, G.h (lit i b) ≤ G.h (lit i (f i)) := by
    intro i b
    by_cases h : G.h (lit i false) ≤ G.h (lit i true)
    · have hf : f i = true := if_pos h
      rw [hf]
      cases b
      · exact h
      · exact le_rfl
    · have hf : f i = false := if_neg h
      rw [hf]
      cases b
      · exact le_rfl
      · exact le_of_lt (lt_of_not_ge h)
  have maxlow : ∀ i, r+G.h (hub i)-δ ≤ G.h (lit i (f i)) := by
    intro i
    exact le_trans (G.max_height _ _ _ r δ (H.opposite i)
      (H.hub_upper i false) (H.hub_upper i true))
      (max_le (fmax i false) (fmax i true))
  have hubHi : ∀ i, G.h (hub i) ≤ 1+2*δ := by
    intro i
    linarith [maxlow i, H.tip_upper i (f i)]
  have hubLo : ∀ i, 1-2*δ ≤ G.h (hub i) := by
    intro i
    obtain ⟨j,hij⟩ := other i
    have hs := H.hub_sep i j hij
    unfold Geometry.d at hs
    linarith [hubHi j, G.g_nonneg (hub i) (hub j)]
  have hubOverlap : ∀ i j, i ≠ j → G.g (hub i) (hub j) ≤ 2*δ := by
    intro i j hij
    have hs := H.hub_sep i j hij
    unfold Geometry.d at hs
    linarith [hubHi i, hubHi j]
  have falseLo : ∀ i, r+1-3*δ ≤ G.h (lit i (f i)) := by
    intro i
    linarith [maxlow i, hubLo i]
  have falseHub : ∀ i, 2*δ < G.g (lit i (f i)) (hub i) := by
    intro i
    have hu := H.hub_upper i (f i)
    unfold Geometry.d at hu
    linarith [falseLo i, hubLo i]
  have falseSep : ∀ i j, i ≠ j → G.g (lit i (f i)) (lit j (f j)) ≤ 2*δ := by
    intro i j hij
    exact G.separated _ _ _ _ _ (falseHub i) (falseHub j) (hubOverlap i j hij)
  have auxSmall (a : A) (i j : V) (hij : i ≠ j)
      (hi : G.d a (lit i (f i)) ≤ r+1+δ)
      (hj : G.d a (lit j (f j)) ≤ r+1+δ) :
      G.h a ≤ 8*δ := by
    by_contra! hh
    unfold Geometry.d at hi hj
    have hi' : 2*δ < G.g (lit i (f i)) a := by
      rw [G.g_symm (lit i (f i)) a]
      linarith [falseLo i]
    have hj' : 2*δ < G.g a (lit j (f j)) := by linarith [falseLo j]
    have hc := G.chain (lit i (f i)) a (lit j (f j)) (2*δ) hi' hj'
    linarith [falseSep i j hij]
  refine ⟨f, ?_⟩
  intro c
  by_contra h
  have eq : ∀ k : Fin 3, (cl c k).2 = f (cl c k).1 := by
    intro k
    by_contra hk
    exact h ⟨k,hk⟩
  have a0 : G.h (aux c 0) ≤ 8*δ := by
    apply auxSmall (aux c 0) (cl c 1).1 (cl c 2).1 (distinct c 1 2 (by decide))
    · simpa only [eq 1] using H.clause_upper c 0 1 (by decide)
    · simpa only [eq 2] using H.clause_upper c 0 2 (by decide)
  have a1 : G.h (aux c 1) ≤ 8*δ := by
    apply auxSmall (aux c 1) (cl c 0).1 (cl c 2).1 (distinct c 0 2 (by decide))
    · simpa only [eq 0] using H.clause_upper c 1 0 (by decide)
    · simpa only [eq 2] using H.clause_upper c 1 2 (by decide)
  have hs := H.clause_sep c 0 1 (by decide)
  unfold Geometry.d at hs
  linarith [G.g_nonneg (aux c 0) (aux c 1)]

theorem fit_constraints {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : Geometry (Label V C)) (cl : C → Fin 3 → V × Bool)
    (rooted : G.h Label.root = 0) (δ : ℝ)
    (H : Fits (lower cl) G (4+δ)) :
    Constraints G Label.lit Label.hub cl Label.aux 10 δ := by
  classical
  constructor
  · intro i
    have h := (H (.lit i false) (.lit i true)).1
    simpa [lower] using h
  · intro i b
    have h := (H (.lit i b) (.hub i)).2
    simp [lower] at h
    linarith
  · intro i b
    have h := (H .root (.lit i b)).2
    have g0 : G.g .root (.lit i b) = 0 := by
      linarith [G.g_nonneg .root (.lit i b), G.g_le .root (.lit i b)]
    simp [lower, Geometry.d, rooted, g0] at h
    linarith
  · intro i j hij
    simpa [lower, hij] using (H (.hub i) (.hub j)).1
  · intro c k l hkl
    have hc : covered cl c k (cl c l).1 (cl c l).2 :=
      ⟨l, Ne.symm hkl, by cases cl c l; rfl⟩
    have h := (H (.aux c k) (.lit (cl c l).1 (cl c l).2)).2
    simp [lower, hc] at h
    linarith
  · intro c k l hkl
    simpa [lower, hkl] using (H (.aux c k) (.aux c l)).1

theorem gap_soundness {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : Geometry (Label V C)) (cl : C → Fin 3 → V × Bool)
    (rooted : G.h Label.root = 0) (δ : ℝ) (hδ : 0 ≤ δ) (gap : δ < 1/8)
    (other : ∀ i : V, ∃ j : V, i ≠ j)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (H : Fits (lower cl) G (4+δ)) : ∃ f, Satisfies cl f :=
  soundness G Label.lit Label.hub cl Label.aux 10 δ hδ gap other distinct
    (fit_constraints G cl rooted δ H)

noncomputable def star {B : Type*} [DecidableEq B] (h : A → ℝ)
    (ray : A → B) (hn : ∀ a, 0 ≤ h a) : Geometry A where
  h := h
  g := fun x y => if ray x = ray y then min (h x) (h y) else 0
  h_nonneg := hn
  g_nonneg := by
    intro x y
    split_ifs
    · exact le_min (hn x) (hn y)
    · exact le_rfl
  g_symm := by
    intro x y
    by_cases e : ray x = ray y
    · simp [e, min_comm]
    · simp [e, Ne.symm e]
  g_le := by
    intro x y
    split_ifs
    · exact min_le_left _ _
    · exact hn x
  g_diag := by intro x; simp
  g_trans := by
    intro x y z
    by_cases hxy : ray x = ray y
    · by_cases hyz : ray y = ray z
      · simp only [hxy, hyz, if_true]
        exact le_min (le_trans (min_le_left _ _) (min_le_left _ _))
          (le_trans (min_le_right _ _) (min_le_right _ _))
      · have hxz : ray x ≠ ray z := fun h => hyz (hxy.symm.trans h)
        simp only [hxy, hyz, hxz, if_true, if_false]
        exact min_le_right _ _
    · by_cases hyz : ray y = ray z
      · have hxz : ray x ≠ ray z := fun h => hxy (h.trans hyz.symm)
        simp only [hxy, hyz, hxz, if_true, if_false]
        exact min_le_left _ _
      · by_cases hxz : ray x = ray z
        · simp only [hxy, hyz, hxz, if_true, if_false, min_self]
          exact le_min (hn x) (hn z)
        · simp [hxy, hyz, hxz]

theorem star_same {B : Type*} [DecidableEq B] (h : A → ℝ) (ray : A → B)
    (hn : ∀ a, 0 ≤ h a) (x y : A) (e : ray x = ray y) :
    (star h ray hn).d x y = |h x - h y| := by
  unfold Geometry.d star
  simp only [e, if_true]
  rcases le_total (h x) (h y) with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

theorem star_diff {B : Type*} [DecidableEq B] (h : A → ℝ) (ray : A → B)
    (hn : ∀ a, 0 ≤ h a) (x y : A) (e : ray x ≠ ray y) :
    (star h ray hn).d x y = h x + h y := by
  simp [Geometry.d, star, e]

theorem centered_interval {a t d : ℝ} :
    (d ≤ a ∧ a ≤ d+t) ↔ |a-(d+t/2)| ≤ t/2 := by
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem shift_gap {d a s t : ℝ} (hs : 0 ≤ s)
    (h : d+s ≤ a ∧ a ≤ d+s+t) : d ≤ a ∧ a ≤ d+(t+s) := by
  constructor <;> linarith [h.1,h.2]

end IncrementGap
