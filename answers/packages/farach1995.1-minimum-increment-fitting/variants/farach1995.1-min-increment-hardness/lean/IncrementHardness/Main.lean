import IncrementHardness.Defs
namespace IncrementHardness
universe u v w

theorem clipped_complete {X : Type*} (D T : X → X → ℝ) (e : ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (h : Centered D T e) :
    Increment (clip D e) T (2*e) := by
  intro x y
  have hxy := h x y
  constructor
  · exact max_le (hT x y) hxy.1
  · change T x y ≤ max 0 (D x y - e) + 2*e
    have hm := le_max_right (0 : ℝ) (D x y - e)
    linarith [hxy.2]

/-- Lemma 1: the midpoint is close to the marker and root. -/
theorem midpoint_bounds (δ l a h dx dy hx hy : ℝ)
    (hl : 10 ≤ l)
    (ha : a+l = max dx dy) (hh : h+l = max hx hy)
    (hdx : dx ≤ 11+δ) (hdy : dy ≤ 11+δ)
    (hhx : hx ≤ 10+δ) (hhy : hy ≤ 10+δ) :
    a ≤ 1+δ ∧ h ≤ δ := by
  have h1 : max dx dy ≤ 11+δ := max_le hdx hdy
  have h2 : max hx hy ≤ 10+δ := max_le hhx hhy
  constructor <;> linarith

/-- Lemma 2: the cancellation of the midpoint depth of the selected
    endpoint gives radius 4*δ, rather than the crude 8*δ. -/
theorem false_pair_radius (δ a b l₁ l₂ md w z g₁ g₂ : ℝ)
    (hδ : δ < 1/4) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ 1+δ) (hb : b ≤ 1+δ)
    (hl₁ : 10 ≤ l₁) (hl₂ : 10 ≤ l₂)
    (hmd : 2-2*δ ≤ md)
    (hm : md = a+b-2*min w (min a b))
    (hz₁ : z+a+l₁-2*g₁ ≤ 11+δ)
    (hz₂ : z+b+l₂-2*g₂ ≤ 11+δ)
    (hg : min g₁ g₂ ≤ w) :
    z ≤ 4*δ := by
  have hwm : w < min a b := by
    by_contra! hn
    rw [min_eq_right hn] at hm
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hm
      linarith
    · rw [min_eq_right hba] at hm
      linarith
  rw [min_eq_left (le_of_lt hwm)] at hm
  rcases le_total g₁ g₂ with h12 | h21
  · rw [min_eq_left h12] at hg
    linarith
  · rw [min_eq_right h21] at hg
    linarith

/-- Lemma 3: a fitted relaxed gadget determines a satisfying assignment. -/
theorem gadget_soundness {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C) (δ : ℝ) (hδ : δ < 1/4)
    (H : Fits G I δ) : Satisfiable I.clause := by
  classical
  choose m hm using fun i => G.midpoint (I.literal i false) (I.literal i true)
  let l : V → ℝ := fun i => G.d (I.literal i false) (I.literal i true) / 2
  let f : V → Bool := fun i =>
    if G.d G.root (I.literal i false) ≤ G.d G.root (I.literal i true)
    then true else false
  have hl : ∀ i, 10 ≤ l i := by
    intro i
    dsimp [l]
    linarith [H.pair i]
  have hb : ∀ i, G.d G.root (m i) ≤ 1+δ ∧
      G.d (I.marker i) (m i) ≤ δ := by
    intro i
    exact midpoint_bounds δ (l i) (G.d G.root (m i))
      (G.d (I.marker i) (m i))
      (G.d G.root (I.literal i false)) (G.d G.root (I.literal i true))
      (G.d (I.marker i) (I.literal i false)) (G.d (I.marker i) (I.literal i true))
      (hl i) ((hm i).1 G.root) ((hm i).1 (I.marker i))
      (H.root_upper i false) (H.root_upper i true)
      (H.marker_upper i false) (H.marker_upper i true)
  have hf : ∀ i, G.d G.root (I.literal i (f i)) = G.d G.root (m i) + l i := by
    intro i
    have hh := (hm i).1 G.root
    dsimp [f, l]
    split_ifs with he
    · rw [max_eq_right he] at hh
      exact hh.symm
    · rw [max_eq_left (le_of_not_ge he)] at hh
      exact hh.symm
  have hml : ∀ i, G.d (m i) (I.literal i (f i)) = l i := by
    intro i
    dsimp [f, l]
    split_ifs
    · exact (hm i).2.2
    · exact (hm i).2.1
  have hpath : ∀ i, G.d G.root (I.literal i (f i)) =
      G.d G.root (m i) + G.d (m i) (I.literal i (f i)) := by
    intro i
    rw [hml i]
    exact hf i
  have hsep : ∀ i j, i ≠ j → 2-2*δ ≤ G.d (m i) (m j) := by
    intro i j hij
    have t1 := G.triangle (I.marker i) (m i) (I.marker j)
    have t2 := G.triangle (m i) (m j) (I.marker j)
    rw [G.symm (m j) (I.marker j)] at t2
    linarith [H.marker_sep i j hij, (hb i).2, (hb j).2]
  have radius : ∀ i j, i ≠ j → ∀ z,
      G.d z (I.literal i (f i)) ≤ 11+δ →
      G.d z (I.literal j (f j)) ≤ 11+δ →
      G.d G.root z ≤ 4*δ := by
    intro i j hij z hz₁ hz₂
    let w0 := overlap G.d G.root (I.literal i (f i)) (I.literal j (f j))
    let g₁ := overlap G.d G.root z (I.literal i (f i))
    let g₂ := overlap G.d G.root z (I.literal j (f j))
    have hp := G.prefix_formula (I.literal i (f i)) (I.literal j (f j))
      (m i) (m j) (hpath i) (hpath j)
    change overlap G.d G.root (m i) (m j) =
      min w0 (min (G.d G.root (m i)) (G.d G.root (m j))) at hp
    have hp' : G.d (m i) (m j) =
        G.d G.root (m i) + G.d G.root (m j) -
          2*min w0 (min (G.d G.root (m i)) (G.d G.root (m j))) := by
      unfold overlap at hp
      linarith
    have hz₁' : G.d G.root z + G.d G.root (m i) + l i - 2*g₁ ≤ 11+δ := by
      dsimp [g₁, overlap]
      linarith [hf i]
    have hz₂' : G.d G.root z + G.d G.root (m j) + l j - 2*g₂ ≤ 11+δ := by
      dsimp [g₂, overlap]
      linarith [hf j]
    exact false_pair_radius δ (G.d G.root (m i)) (G.d G.root (m j))
      (l i) (l j) (G.d (m i) (m j)) w0 (G.d G.root z) g₁ g₂ hδ
      (G.nonneg _ _) (G.nonneg _ _) (hb i).1 (hb j).1 (hl i) (hl j)
      (hsep i j hij) hp' hz₁' hz₂'
      (G.overlap_min z (I.literal i (f i)) (I.literal j (f j)))
  refine ⟨fun i => !(f i), ?_⟩
  intro c
  by_contra h
  have hfalse : ∀ k : Fin 3, (I.clause c k).2 = f (I.clause c k).1 := by
    intro k
    have hn : (!(f (I.clause c k).1)) ≠ (I.clause c k).2 :=
      fun he => h ⟨k, he⟩
    cases hf0 : f (I.clause c k).1 <;>
      cases hs0 : (I.clause c k).2 <;> simp_all
  have ne12 : (I.clause c (1:Fin 3)).1 ≠ (I.clause c (2:Fin 3)).1 :=
    fun he => (by decide : (1:Fin 3) ≠ 2) (I.distinct c he)
  have ne02 : (I.clause c (0:Fin 3)).1 ≠ (I.clause c (2:Fin 3)).1 :=
    fun he => (by decide : (0:Fin 3) ≠ 2) (I.distinct c he)
  have hu01 := H.clause_upper c 0 1 (by decide)
  have hu02 := H.clause_upper c 0 2 (by decide)
  have hu10 := H.clause_upper c 1 0 (by decide)
  have hu12 := H.clause_upper c 1 2 (by decide)
  rw [hfalse 1] at hu01
  rw [hfalse 2] at hu02
  rw [hfalse 0] at hu10
  rw [hfalse 2] at hu12
  have r0 := radius _ _ ne12 (I.clausePoint c 0) hu01 hu02
  have r1 := radius _ _ ne02 (I.clausePoint c 1) hu10 hu12
  have ht := G.triangle (I.clausePoint c 0) G.root (I.clausePoint c 1)
  rw [G.symm (I.clausePoint c 0) G.root] at ht
  linarith [H.clause_sep c 0 1 (by decide)]

/-- The one-sided interval fit implies all required gadget inequalities. -/
theorem encoding_fits {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C)
    (L : Tag V C → Tag V C → ℝ) (E : Encoding I.clause L)
    (δ : ℝ)
    (H : Increment L (fun a b => G.d (point G I a) (point G I b)) (4+δ)) :
    Fits G I δ := by
  constructor
  · intro i
    have h := (H (.literal i false) (.literal i true)).1
    rw [E.pair i] at h
    exact h
  · intro i b
    have h := (H (.marker i) (.literal i b)).2
    rw [E.marker_upper i b] at h
    change G.d (I.marker i) (I.literal i b) ≤ 6+(4+δ) at h
    linarith
  · intro i b
    have h := (H .root (.literal i b)).2
    rw [E.root_upper i b] at h
    change G.d G.root (I.literal i b) ≤ 7+(4+δ) at h
    linarith
  · intro i j hij
    have h := (H (.marker i) (.marker j)).1
    rw [E.marker_sep i j hij] at h
    exact h
  · intro c j k hjk
    have h := (H (.clausePoint c j) (.literal (I.clause c k).1 (I.clause c k).2)).2
    rw [E.clause_upper c j k hjk] at h
    change G.d (I.clausePoint c j)
      (I.literal (I.clause c k).1 (I.clause c k).2) ≤ 7+(4+δ) at h
    linarith
  · intro c j k hjk
    have h := (H (.clausePoint c j) (.clausePoint c k)).1
    rw [E.clause_sep c j k hjk] at h
    exact h

theorem encoded_gap {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C)
    (L : Tag V C → Tag V C → ℝ) (E : Encoding I.clause L)
    (δ : ℝ) (hδ : δ < 1/4)
    (H : Increment L (fun a b => G.d (point G I a) (point G I b)) (4+δ)) :
    Satisfiable I.clause := by
  exact gadget_soundness G I δ hδ (encoding_fits G I L E δ H)

end IncrementHardness
