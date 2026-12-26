import Mathlib

namespace OneSided

structure Rooted (α : Type*) where
  rad : α → ℝ
  p : α → α → ℝ
  psym : ∀ x y, p x y = p y x
  pnonneg : ∀ x y, 0 ≤ p x y
  ple : ∀ x y, p x y ≤ rad x
  pdiag : ∀ x, p x x = rad x
  chain : ∀ x y z, min (p x y) (p y z) ≤ p x z

def Rooted.d {α : Type*} (T : Rooted α) (x y : α) : ℝ :=
  T.rad x + T.rad y - 2 * T.p x y

def TwoFit {α : Type*} (D : α → α → ℝ) (T : Rooted α) (e : ℝ) : Prop :=
  ∀ x y, |T.d x y - D x y| ≤ e

def OneFit {α : Type*} (M : α → α → ℝ) (T : Rooted α) (w : ℝ) : Prop :=
  ∀ x y, M x y ≤ T.d x y ∧ T.d x y ≤ M x y + w

def clipLower {α : Type*} (D : α → α → ℝ) (x y : α) : ℝ :=
  max 0 (D x y - 2)

def Sat {ι κ : Type*} (F : κ → Fin 3 → ι × Bool) : Prop :=
  ∃ a : ι → Bool, ∀ c, ∃ k, (F c k).2 = a (F c k).1

def DistinctVars {ι κ : Type*} (F : κ → Fin 3 → ι × Bool) : Prop :=
  ∀ c j k, j ≠ k → (F c j).1 ≠ (F c k).1

def value {α ι κ : Type*} (F : κ → Fin 3 → ι × Bool)
    (lit : ι → Bool → α) (c : κ) (k : Fin 3) : α :=
  lit (F c k).1 (F c k).2

structure Relaxed {α ι κ : Type*} (T : Rooted α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (η : ℝ) : Prop where
  opposite : ∀ i, 20 ≤ T.d (lit i false) (lit i true)
  nearHub : ∀ i b, T.d (hub i) (lit i b) ≤ 10 + η
  nearRoot : ∀ i b, T.rad (lit i b) ≤ 11 + η
  hubs : ∀ i j, i ≠ j → 2 ≤ T.d (hub i) (hub j)
  clUpper : ∀ c j k, j ≠ k → T.d (cl c j) (value F lit c k) ≤ 11 + η
  clLower : ∀ c j k, j ≠ k → 2 ≤ T.d (cl c j) (cl c k)

structure Encodes {α ι κ : Type*} (D : α → α → ℝ) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) : Prop where
  opposite : ∀ i, D (lit i false) (lit i true) = 22
  nearHub : ∀ i b, D (hub i) (lit i b) = 8
  nearRoot : ∀ i b, D v (lit i b) = 9
  hubs : ∀ i j, i ≠ j → D (hub i) (hub j) = 4
  clUpper : ∀ c j k, j ≠ k → D (cl c j) (value F lit c k) = 9
  clLower : ∀ c j k, j ≠ k → D (cl c j) (cl c k) = 4

end OneSided


namespace OneSided

variable {α ι κ : Type*}

theorem Rooted.d_nonneg (T : Rooted α) (x y : α) : 0 ≤ T.d x y := by
  have h₁ := T.ple x y
  have h₂ := T.ple y x
  rw [T.psym y x] at h₂
  unfold Rooted.d
  linarith

theorem Rooted.root_dist (T : Rooted α) (v x : α) (h : T.rad v = 0) :
    T.d v x = T.rad x := by
  have h₁ := T.ple v x
  have h₂ := T.pnonneg v x
  unfold Rooted.d
  linarith

-- Clipping only enlarges intervals that touch the negative half-line.
theorem clip_complete (D : α → α → ℝ) (T : Rooted α)
    (h : TwoFit D T 2) : OneFit (clipLower D) T 4 := by
  intro x y
  have hxy := abs_le.mp (h x y)
  constructor
  · exact max_le (T.d_nonneg x y) (by linarith [hxy.1])
  · have hm := le_max_right (0 : ℝ) (D x y - 2)
    unfold clipLower
    linarith [hxy.2]

theorem guarded_interval (D : α → α → ℝ) (T : Rooted α)
    (η : ℝ) (h : OneFit (clipLower D) T (4 + η))
    (x y : α) (hd : 2 ≤ D x y) :
    D x y - 2 ≤ T.d x y ∧ T.d x y ≤ D x y + 2 + η := by
  have hxy := h x y
  have hm : max 0 (D x y - 2) = D x y - 2 :=
    max_eq_right (by linarith)
  change max 0 (D x y - 2) ≤ T.d x y ∧
    T.d x y ≤ max 0 (D x y - 2) + (4 + η) at hxy
  rw [hm] at hxy
  exact ⟨hxy.1, by linarith [hxy.2]⟩

-- Select one literal that must be false in each variable gadget.
theorem false_choice (T : Rooted α) (h x y : α) (η : ℝ)
    (hopp : 20 ≤ T.d x y)
    (hx : T.d h x ≤ 10 + η) (hy : T.d h y ≤ 10 + η) :
    (10 + T.rad h - η ≤ T.rad x ∧ T.rad h - η ≤ T.p h x) ∨
    (10 + T.rad h - η ≤ T.rad y ∧ T.rad h - η ≤ T.p h y) := by
  have ht := T.chain x h y
  rw [T.psym x h] at ht
  unfold Rooted.d at hopp hx hy
  rcases le_total (T.p h x) (T.p h y) with hp | hp
  · rw [min_eq_left hp] at ht
    right
    constructor <;> linarith
  · rw [min_eq_right hp] at ht
    left
    constructor <;> linarith

-- If a product is small, a strictly larger product cannot propagate past it.
theorem propagate_small (T : Rooted α) (a b c : α) (s : ℝ)
    (h : T.p a b ≤ s) (hb : s < T.p a c) : T.p c b ≤ s := by
  have hc := T.chain a c b
  by_contra! hn
  rcases le_total (T.p a c) (T.p c b) with hle | hle
  · rw [min_eq_left hle] at hc
    linarith
  · rw [min_eq_right hle] at hc
    linarith

theorem small_radius (T : Rooted α) (c x y : α) (η : ℝ)
    (hxy : T.p x y ≤ 2 * η)
    (hx : 11 - 3 * η ≤ T.rad x) (hy : 11 - 3 * η ≤ T.rad y)
    (hcx : T.d c x ≤ 11 + η) (hcy : T.d c y ≤ 11 + η) :
    T.rad c ≤ 8 * η := by
  have ht := T.chain x c y
  rw [T.psym x c] at ht
  unfold Rooted.d at hcx hcy
  rcases le_total (T.p c x) (T.p c y) with hle | hle
  · rw [min_eq_left hle] at ht
    linarith
  · rw [min_eq_right hle] at ht
    linarith

theorem relaxed_sound (T : Rooted α) (hub : ι → α) (lit : ι → Bool → α)
    (cl : κ → Fin 3 → α) (F : κ → Fin 3 → ι × Bool) (η : ℝ)
    (hη : η < 1 / 8) (hdist : DistinctVars F)
    (H : Relaxed T hub lit cl F η) : Sat F := by
  classical
  have hchoice (i : ι) : ∃ b : Bool,
      10 + T.rad (hub i) - η ≤ T.rad (lit i b) ∧
      T.rad (hub i) - η ≤ T.p (hub i) (lit i b) := by
    rcases false_choice T (hub i) (lit i false) (lit i true) η
      (H.opposite i) (H.nearHub i false) (H.nearHub i true) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose f hf using hchoice
  have hu (i : ι) : T.rad (hub i) ≤ 1 + 2 * η := by
    have h₁ := (hf i).1
    have h₂ := H.nearRoot i (f i)
    linarith
  have hpair (i j : ι) (hne : i ≠ j) :
      T.p (lit i (f i)) (lit j (f j)) ≤ 2 * η ∧
      11 - 3 * η ≤ T.rad (lit i (f i)) ∧
      11 - 3 * η ≤ T.rad (lit j (f j)) := by
    have hh := H.hubs i j hne
    unfold Rooted.d at hh
    have hp := T.pnonneg (hub i) (hub j)
    have hi : 1 - 2 * η ≤ T.rad (hub i) := by linarith [hu j]
    have hj : 1 - 2 * η ≤ T.rad (hub j) := by linarith [hu i]
    have hpij : T.p (hub i) (hub j) ≤ 2 * η := by linarith [hu i, hu j]
    have hpi : 2 * η < T.p (hub i) (lit i (f i)) := by
      linarith [(hf i).2]
    have hpj : 2 * η < T.p (hub j) (lit j (f j)) := by
      linarith [(hf j).2]
    have hmid := propagate_small T (hub i) (hub j) (lit i (f i))
      (2 * η) hpij hpi
    have hmid' : T.p (hub j) (lit i (f i)) ≤ 2 * η := by
      rw [T.psym (hub j) (lit i (f i))]
      exact hmid
    have hend := propagate_small T (hub j) (lit i (f i)) (lit j (f j))
      (2 * η) hmid' hpj
    refine ⟨?_, ?_, ?_⟩
    · rw [T.psym (lit i (f i)) (lit j (f j))]
      exact hend
    · linarith [(hf i).1]
    · linarith [(hf j).1]
  refine ⟨fun i => !(f i), ?_⟩
  intro c
  by_contra hn
  have hall (k : Fin 3) : (F c k).2 = f (F c k).1 := by
    have hk : (F c k).2 ≠ !(f (F c k).1) := by
      intro he
      exact hn ⟨k, he⟩
    cases hb : (F c k).2 <;> cases hf' : f (F c k).1 <;> simp [hb, hf'] at hk ⊢
  have hval (j k : Fin 3) (hne : j ≠ k) :
      T.p (value F lit c j) (value F lit c k) ≤ 2 * η ∧
      11 - 3 * η ≤ T.rad (value F lit c j) ∧
      11 - 3 * η ≤ T.rad (value F lit c k) := by
    unfold value
    rw [hall j, hall k]
    exact hpair (F c j).1 (F c k).1 (hdist c j k hne)
  have h12 := hval 1 2 (by decide)
  have h02 := hval 0 2 (by decide)
  have hc0 := small_radius T (cl c 0) (value F lit c 1) (value F lit c 2) η
    h12.1 h12.2.1 h12.2.2 (H.clUpper c 0 1 (by decide))
    (H.clUpper c 0 2 (by decide))
  have hc1 := small_radius T (cl c 1) (value F lit c 0) (value F lit c 2) η
    h02.1 h02.2.1 h02.2.2 (H.clUpper c 1 0 (by decide))
    (H.clUpper c 1 2 (by decide))
  have hsep := H.clLower c 0 1 (by decide)
  have hp := T.pnonneg (cl c 0) (cl c 1)
  unfold Rooted.d at hsep
  linarith

theorem clipped_sound (D : α → α → ℝ) (T : Rooted α) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (η : ℝ)
    (hroot : T.rad v = 0) (hη : η < 1 / 8)
    (hdist : DistinctVars F) (E : Encodes D v hub lit cl F)
    (h : OneFit (clipLower D) T (4 + η)) : Sat F := by
  apply relaxed_sound T hub lit cl F η hη hdist
  constructor
  · intro i
    have hd := E.opposite i
    have hh := (guarded_interval D T η h (lit i false) (lit i true) (by rw [hd]; norm_num)).1
    linarith
  · intro i b
    have hd := E.nearHub i b
    have hh := (guarded_interval D T η h (hub i) (lit i b) (by rw [hd]; norm_num)).2
    linarith
  · intro i b
    have hd := E.nearRoot i b
    have hh := (guarded_interval D T η h v (lit i b) (by rw [hd]; norm_num)).2
    rw [T.root_dist v (lit i b) hroot] at hh
    linarith
  · intro i j hij
    have hd := E.hubs i j hij
    have hh := (guarded_interval D T η h (hub i) (hub j) (by rw [hd]; norm_num)).1
    linarith
  · intro c j k hjk
    have hd := E.clUpper c j k hjk
    have hh := (guarded_interval D T η h (cl c j) (value F lit c k) (by rw [hd]; norm_num)).2
    linarith
  · intro c j k hjk
    have hd := E.clLower c j k hjk
    have hh := (guarded_interval D T η h (cl c j) (cl c k) (by rw [hd]; norm_num)).1
    linarith

-- The completeness input is the published 3SAT witness layout, not an axiom.
-- The theorem establishes both the exact decision equivalence and the new gap.
theorem gap_transfer (D : α → α → ℝ) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (hdist : DistinctVars F)
    (E : Encodes D v hub lit cl F)
    (source_complete : Sat F → ∃ T : Rooted α, T.rad v = 0 ∧ TwoFit D T 2) :
    (Sat F ↔ ∃ T : Rooted α, T.rad v = 0 ∧ OneFit (clipLower D) T 4) ∧
    (∀ (T : Rooted α) (η : ℝ), T.rad v = 0 → η < 1 / 8 →
      OneFit (clipLower D) T (4 + η) → Sat F) := by
  have hs (T : Rooted α) (η : ℝ) (hr : T.rad v = 0) (he : η < 1 / 8)
      (h : OneFit (clipLower D) T (4 + η)) : Sat F :=
    clipped_sound D T v hub lit cl F η hr he hdist E h
  refine ⟨⟨?_, ?_⟩, hs⟩
  · intro h
    obtain ⟨T, hr, ht⟩ := source_complete h
    exact ⟨T, hr, clip_complete D T ht⟩
  · rintro ⟨T, hr, ht⟩
    exact hs T 0 hr (by norm_num) (by simpa using ht)

end OneSided
