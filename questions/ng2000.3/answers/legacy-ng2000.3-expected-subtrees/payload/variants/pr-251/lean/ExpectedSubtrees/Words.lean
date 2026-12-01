module

public import ExpectedSubtrees.Defs

@[expose] public section

namespace ExpectedSubtrees

theorem lcp_comm (x y : List Bool) : lcp x y = lcp y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      by_cases h : a = b
      · subst b; simp [lcp, ih]
      · simp [lcp, h, Ne.symm h]

theorem lcp_le_right (x y : List Bool) : lcp x y ≤ y.length := by
  induction x generalizing y with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      by_cases h : a = b
      · simpa [lcp, h] using Nat.add_le_add_right (ih ys) 1
      · simp [lcp, h]

/-- The elementary three-word geometry of a rooted binary prefix tree. -/
theorem lcp_of_lt (x y z : List Bool) (h : lcp x z < lcp y z) :
    lcp x y = lcp x z := by
  induction x generalizing y z with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases z with
    | nil => simp [lcp] at h
    | cons c zs =>
      cases y with
      | nil => simp [lcp] at h
      | cons b ys =>
        by_cases hac : a = c
        · by_cases hbc : b = c
          · have hab : a = b := hac.trans hbc.symm
            have h' : lcp xs zs < lcp ys zs := by
              simpa [lcp, hac, hbc] using h
            simpa [lcp, hab, hac] using
              congrArg (fun v : ℕ => v + 1) (ih ys zs h')
          · simp [lcp, hac, hbc] at h
        · by_cases hbc : b = c
          · have hab : a ≠ b := fun hab => hac (hab.trans hbc)
            simp [lcp, hab, hac]
          · simp [lcp, hac, hbc] at h

theorem anchor_iff {n : ℕ} (T : LeafTree n) (a b : Fin n) :
    Displays T (anchorQuery a b) ↔ rank T a < rank T b := by
  constructor
  · exact fun h => h.2
  · intro h
    have he := lcp_of_lt (T.address (some a)) (T.address (some b))
      (T.address none) h
    exact ⟨by simpa [anchorQuery, Displays, he, rank] using h, h⟩

theorem lcp_eq_min {n : ℕ} (T : LeafTree n) (a b : Fin n)
    (h : rank T a ≠ rank T b) :
    lcp (T.address (some a)) (T.address (some b)) = min (rank T a) (rank T b) := by
  rcases lt_or_gt_of_ne h with hab | hba
  · rw [lcp_of_lt (T.address (some a)) (T.address (some b)) (T.address none) hab]
    exact (Nat.min_eq_left (Nat.le_of_lt hab)).symm
  · rw [lcp_comm, lcp_of_lt (T.address (some b)) (T.address (some a))
      (T.address none) hba]
    exact (Nat.min_eq_right (Nat.le_of_lt hba)).symm

theorem rank_triplet_iff {n : ℕ} (T : LeafTree n) (a b c : Fin n)
    (hab : rank T a ≠ rank T b) (hac : rank T a ≠ rank T c)
    (hbc : rank T b ≠ rank T c) :
    Displays T ⟨some a, some b, some c⟩ ↔
      rank T a < rank T b ∧ rank T a < rank T c := by
  unfold Displays
  simp only
  rw [lcp_eq_min T a b hab, lcp_eq_min T a c hac, lcp_eq_min T b c hbc]
  omega

theorem end_queries_disjoint {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n) :
    ¬ (Displays T (firstQuery t) ∧ Displays T (lastQuery t)) := by
  intro h
  have h₁ := h.1.1
  have h₂ := h.2.2
  simp only [Displays, firstQuery, lastQuery] at h₁ h₂
  rw [lcp_comm (T.address (some t.last)) (T.address (some t.middle))] at h₂
  omega

theorem lcp_spine_replicate (a b : ℕ) (h : a < b) :
    lcp (spineWord a) (List.replicate b true) = a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => simp [spineWord, lcp, List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have h' : a < b := by omega
      simpa [spineWord, lcp, List.replicate_succ] using
        congrArg (fun v : ℕ => v + 1) (ih b h')

theorem lcp_spine_spine (a b : ℕ) (h : a ≠ b) :
    lcp (spineWord a) (spineWord b) = min a b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (h rfl)
    | succ b => simp [spineWord, lcp, List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [spineWord, lcp, List.replicate_succ]
    | succ b =>
      have h' : a ≠ b := by omega
      have hm : min (a + 1) (b + 1) = min a b + 1 := by omega
      simpa [spineWord, lcp, List.replicate_succ, hm] using
        congrArg (fun v : ℕ => v + 1) (ih b h')

def caterpillar {n : ℕ} (r : Ranking n) : LeafTree n where
  address := caterpillarAddress r
  separated := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (hab rfl)
      | some b =>
        simp only [caterpillarAddress, List.length_replicate]
        rw [lcp_comm, lcp_spine_replicate _ _ (r.below b)]
        exact r.below b
    | some a =>
      cases b with
      | none =>
        simp only [caterpillarAddress]
        rw [lcp_spine_replicate _ _ (r.below a)]
        simp [spineWord]
      | some b =>
        have hab' : a ≠ b := fun h => hab (congrArg some h)
        have hr : r.position a ≠ r.position b := fun h => hab' (r.injective h)
        simp only [caterpillarAddress]
        rw [lcp_spine_spine _ _ hr]
        simp only [spineWord, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil]
        omega

theorem caterpillar_rank {n : ℕ} (r : Ranking n) (a : Fin n) :
    rank (caterpillar r) a = r.position a := by
  exact lcp_spine_replicate _ _ (r.below a)

def reverseRanking {n : ℕ} (r : Ranking n) : Ranking n where
  ceiling := r.ceiling
  position := fun a => r.ceiling - 1 - r.position a
  below := by intro a; have := r.below a; omega
  injective := by
    intro a b h
    have ha := r.below a
    have hb := r.below b
    apply r.injective
    dsimp at h
    omega

theorem reverse_lt {n : ℕ} (r : Ranking n) (a b : Fin n) :
    (reverseRanking r).position a < (reverseRanking r).position b ↔
      r.position b < r.position a := by
  have ha := r.below a
  have hb := r.below b
  simp only [reverseRanking]
  omega

theorem bit_complement (P Q : Prop) (h : P ↔ ¬ Q) : bit P + bit Q = 1 := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp_all [bit]

theorem coOccurs_symm {n : ℕ} {I : Finset (BetweenConstraint n)} {a b : Fin n}
    (h : CoOccurs I a b) : CoOccurs I b a := by
  rcases h with ⟨hab, t, ht, ha, hb⟩
  exact ⟨Ne.symm hab, t, ht, hb, ha⟩

/-- Break rank ties on unrelated taxa without changing any strict comparison. -/
def tieBreak {n : ℕ} (p : Fin n → ℕ) (a : Fin n) : ℕ := (n + 1) * p a + a.val

theorem tieBreak_injective {n : ℕ} (p : Fin n → ℕ) :
    Function.Injective (tieBreak p) := by
  intro a b h
  have ha : a.val < n + 1 := by omega
  have hb : b.val < n + 1 := by omega
  have hm := congrArg (fun v => v % (n + 1)) h
  have he : a.val = b.val := by
    simpa [tieBreak, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] using hm
  exact Fin.ext he

theorem tieBreak_lt {n : ℕ} (p : Fin n → ℕ) (a b : Fin n)
    (h : p a < p b) : tieBreak p a < tieBreak p b := by
  have hm := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
  have ha := a.isLt
  simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
  unfold tieBreak
  omega

end ExpectedSubtrees
