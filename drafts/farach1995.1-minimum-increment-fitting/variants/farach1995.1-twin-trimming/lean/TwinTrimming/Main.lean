import TwinTrimming.Defs

namespace TwinTrimming

/-- It suffices to check four-point on distinct quadruples; repetitions follow from triangle. -/
theorem four_of_distinct {α : Type*} (d : α → α → ℝ)
    (hz : ∀ a, d a a = 0) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hf : ∀ a b c z, a ≠ b → a ≠ c → a ≠ z → b ≠ c → b ≠ z → c ≠ z →
      d a b + d c z ≤ max (d a c + d b z) (d a z + d b c)) :
    ∀ a b c z, d a b + d c z ≤ max (d a c + d b z) (d a z + d b c) := by
  intro a b c z
  by_cases hab : a = b
  · subst b
    rw [hz a, zero_add]
    calc
      d c z ≤ d c a + d a z := ht c a z
      _ = d a c + d a z := by rw [hs c a]
      _ ≤ _ := le_max_left _ _
  by_cases hac : a = c
  · subst c
    calc
      d a b + d a z = d a z + d b a := by rw [hs b a]; ring
      _ ≤ _ := le_max_right _ _
  by_cases haz : a = z
  · subst z
    calc
      d a b + d c a = d a c + d b a := by rw [hs c a, hs b a]; ring
      _ ≤ _ := le_max_left _ _
  by_cases hbc : b = c
  · subst c
    exact le_max_left _ _
  by_cases hbz : b = z
  · subst z
    calc
      d a b + d c b = d a b + d b c := by rw [hs c b]
      _ ≤ _ := le_max_right _ _
  by_cases hcz : c = z
  · subst z
    rw [hz c, add_zero]
    calc
      d a b ≤ d a c + d c b := ht a c b
      _ = d a c + d b c := by rw [hs c b]
      _ ≤ _ := le_max_left _ _
  exact hf a b c z hab hac haz hbc hbz hcz

/-- Adding the same pendant length to all cloned leaves preserves additivity. -/
theorem lift_tree {α : Type*} [DecidableEq α] {d : α → α → ℝ}
    (hd : TreeMatrix d) {M : ℝ} (hM : 0 ≤ M) : TreeMatrix (lift d M) := by
  have hn : ∀ a b, 0 ≤ lift d M a b := by
    intro a b
    by_cases h : a = b
    · simp [lift, h]
    · simp only [lift, if_neg h]
      linarith [hd.nonneg a.1 b.1]
  have hz : ∀ a, lift d M a a = 0 := by intro a; simp [lift]
  have hs : ∀ a b, lift d M a b = lift d M b a := by
    intro a b
    by_cases h : a = b
    · subst b; rfl
    · simp only [lift, if_neg h, if_neg (Ne.symm h), hd.symm a.1 b.1]
  have ht : ∀ a b c, lift d M a c ≤ lift d M a b + lift d M b c := by
    intro a b c
    by_cases hac : a = c
    · subst c; rw [hz a]; exact add_nonneg (hn a b) (hn b a)
    by_cases hab : a = b
    · subst b; rw [hz a, zero_add]
    by_cases hbc : b = c
    · subst c; rw [hz b, add_zero]
    simp only [lift, if_neg hac, if_neg hab, if_neg hbc]
    linarith [hd.triangle a.1 b.1 c.1]
  refine ⟨hn, hz, hs, ht, four_of_distinct _ hz hs ht ?_⟩
  intro a b c z hab hac haz hbc hbz hcz
  simp only [lift, if_neg hab, if_neg hac, if_neg haz, if_neg hbc, if_neg hbz, if_neg hcz]
  have h := hd.four a.1 b.1 c.1 z.1
  rcases le_total (d a.1 c.1 + d b.1 z.1) (d a.1 z.1 + d b.1 c.1) with hle | hle
  · rw [max_eq_right hle] at h
    exact le_trans (by linarith : d a.1 b.1 + 2*M + (d c.1 z.1 + 2*M) ≤
      d a.1 z.1 + 2*M + (d b.1 c.1 + 2*M)) (le_max_right _ _)
  · rw [max_eq_left hle] at h
    exact le_trans (by linarith : d a.1 b.1 + 2*M + (d c.1 z.1 + 2*M) ≤
      d a.1 c.1 + 2*M + (d b.1 z.1 + 2*M)) (le_max_left _ _)

/-- Every non-diagonal lower bound is in a common interval of ratio at most two. -/
theorem target_bounds {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ M) (he : 0 ≤ e) (hm : e ≤ M)
    {a b : α × Bool} (hab : a ≠ b) :
    2*M-e ≤ target D M e a b ∧ target D M e a b ≤ 3*M-e := by
  by_cases h : a.1 = b.1
  · simp only [target, if_neg hab, if_pos h]
    constructor <;> linarith
  · simp only [target, if_neg hab, if_neg h]
    have hD := hb a.1 b.1
    constructor <;> linarith [hD.1, hD.2]

theorem target_metric {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hs : ∀ i j, D i j = D j i) (hb : ∀ i j, 0 ≤ D i j ∧ D i j ≤ M)
    (he : 0 ≤ e) (hm : e ≤ M) (hM : 0 < M) :
    (∀ a, target D M e a a = 0) ∧
    (∀ a b, target D M e a b = target D M e b a) ∧
    (∀ a b, a ≠ b → 0 < target D M e a b) ∧
    (∀ a b c, target D M e a c ≤ target D M e a b + target D M e b c) := by
  have hz : ∀ a, target D M e a a = 0 := by intro a; simp [target]
  have hsym : ∀ a b, target D M e a b = target D M e b a := by
    intro a b
    by_cases h : a = b
    · subst b; rfl
    by_cases h' : a.1 = b.1
    · simp only [target, if_neg h, if_neg (Ne.symm h), if_pos h', if_pos h'.symm]
    · simp only [target, if_neg h, if_neg (Ne.symm h), if_neg h', if_neg (Ne.symm h')]
      rw [hs a.1 b.1]
  have hp : ∀ a b, a ≠ b → 0 < target D M e a b := by
    intro a b hab
    have hh := (target_bounds D M e hb he hm hab).1
    linarith
  refine ⟨hz, hsym, hp, ?_⟩
  intro a b c
  by_cases hac : a = c
  · subst c; rw [hz a]
    by_cases hab : a = b
    · subst b; simp [hz]
    · exact add_nonneg (le_of_lt (hp a b hab)) (le_of_lt (hp b a (Ne.symm hab)))
  by_cases hab : a = b
  · subst b; rw [hz a, zero_add]
  by_cases hbc : b = c
  · subst c; rw [hz b, add_zero]
  have h1 := (target_bounds D M e hb he hm hac).2
  have h2 := (target_bounds D M e hb he hm hab).1
  have h3 := (target_bounds D M e hb he hm hbc).1
  linarith

theorem forward {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    TwoSidedFit D e → IncrementFit (target D M e) (2 * e) := by
  rintro ⟨d, hd, hf⟩
  refine ⟨lift d M, lift_tree hd hM, ?_⟩
  intro a b hab
  by_cases h : a.1 = b.1
  · simp only [target, lift, if_neg hab, if_pos h]
    rw [h, hd.diag, zero_add]
    constructor <;> linarith
  · simp only [target, lift, if_neg hab, if_neg h]
    have hh := hf a.1 b.1 h
    constructor <;> linarith [hh.1, hh.2]

/-- A point on a tree segment has at least one endpoint in the direction away from z.
The four-point inequality and triangle inequalities give this even for coincident points. -/
theorem extend_segment {β : Type*} {g : β → β → ℝ}
    (hg : TreeMatrix g) {a b x z : β}
    (hseg : g a x + g x b = g a b) :
    g a z = g a x + g x z ∨ g b z = g b x + g x z := by
  have h := hg.four a b x z
  rw [← hseg, hg.symm x b] at h
  have ha := hg.triangle a x z
  have hb := hg.triangle b x z
  have hbx : g x b = g b x := hg.symm x b
  rcases le_total (g a x + g b z) (g a z + g b x) with hc | hc
  · rw [max_eq_right hc] at h
    left; linarith
  · rw [max_eq_left hc] at h
    right; linarith

theorem reverse {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e t : ℝ)
    (hM : 0 ≤ M)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q) :
    IncrementFit (target D M e) t → TwoSidedFit D (max e (t - e)) := by
  rintro ⟨q, hq, hfit⟩
  obtain ⟨β, g, f, hg, hsegments, hreal⟩ := realize q hq
  have hpair : ∀ i : α, 2*M ≤ g (f (i,false)) (f (i,true)) := by
    intro i
    have hh : (i,false) ≠ (i,true) := by simp
    have h := (hfit (i,false) (i,true) hh).1
    rw [hreal]
    simpa [target, hh] using h
  have hex : ∀ i : α, ∃ x : β, g (f (i,false)) x = M ∧
      g (f (i,false)) x + g x (f (i,true)) = g (f (i,false)) (f (i,true)) := by
    intro i
    apply hsegments
    · exact hM
    · linarith [hpair i]
  choose p hp hseg using hex
  have hfar : ∀ (i : α) (z : β), ∃ b : Bool,
      M ≤ g (f (i,b)) (p i) ∧
      g (f (i,b)) z = g (f (i,b)) (p i) + g (p i) z := by
    intro i z
    rcases extend_segment hg (z := z) (hseg i) with ha | hb
    · exact ⟨false, le_of_eq (hp i).symm, ha⟩
    · refine ⟨true, ?_, hb⟩
      have hs := hg.symm (f (i,true)) (p i)
      linarith [hpair i, hp i, hseg i]
  let d : α → α → ℝ := fun i j => g (p i) (p j)
  have hd : TreeMatrix d :=
    ⟨fun i j => hg.nonneg _ _, fun i => hg.diag _,
      fun i j => hg.symm _ _, fun i j k => hg.triangle _ _ _,
      fun i j k l => hg.four _ _ _ _⟩
  refine ⟨d, hd, ?_⟩
  intro i j hij
  have hcross : ∀ b c : Bool,
      D i j + 2*M-e ≤ g (f (i,b)) (f (j,c)) ∧
        g (f (i,b)) (f (j,c)) ≤ D i j + 2*M-e+t := by
    intro b c
    have hab : (i,b) ≠ (j,c) := fun h => hij (congrArg Prod.fst h)
    rw [hreal]
    simpa [target, hab, hij] using hfit (i,b) (j,c) hab
  have hlower : D i j-e ≤ d i j := by
    have h1 := (hcross false false).1
    have h2 := hg.triangle (f (i,false)) (p i) (f (j,false))
    have h3 := hg.triangle (p i) (p j) (f (j,false))
    have hs := hg.symm (p j) (f (j,false))
    change D i j-e ≤ g (p i) (p j)
    linarith [hp i, hp j]
  obtain ⟨b, hbM, hb⟩ := hfar i (p j)
  obtain ⟨c, hcM, hc⟩ := hfar j (f (i,b))
  have hupper : d i j ≤ D i j-e+t := by
    have h1 := (hcross b c).2
    have h2 := hg.symm (f (i,b)) (f (j,c))
    have h3 := hg.symm (p j) (f (i,b))
    change g (p i) (p j) ≤ D i j-e+t
    linarith
  constructor
  · linarith [le_max_left e (t-e)]
  · linarith [le_max_right e (t-e)]

theorem equivalence {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q) :
    TwoSidedFit D e ↔ IncrementFit (target D M e) (2 * e) := by
  constructor
  · exact forward D M e hM he
  · intro h
    have hr := reverse D M e (2*e) hM realize h
    have hm : 2*e-e = e := by ring
    simpa only [hm, max_self] using hr

theorem gap_transfer {α : Type} [DecidableEq α] (D : α → α → ℝ) (M e G t : ℝ)
    (hM : 0 ≤ M) (heg : e < G) (ht : t < e + G)
    (realize : ∀ q : (α × Bool) → (α × Bool) → ℝ, TreeMatrix q → Realization q)
    (hno : ∀ δ : ℝ, δ < G → ¬ TwoSidedFit D δ) :
    ¬ IncrementFit (target D M e) t := by
  intro h
  have hlt : t-e < G := by linarith
  have hmax : max e (t-e) < G := max_lt_iff.mpr ⟨heg, hlt⟩
  exact hno _ hmax (reverse D M e t hM realize h)

end TwinTrimming
