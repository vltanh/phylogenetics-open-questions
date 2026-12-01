module

public import CommonSupport.Support

@[expose] public section

namespace CommonSupport

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem mem_step_iff (R : A → A → Prop) (E : Finset (A × Finset A))
    (p : A × Finset A) : p ∈ step (B := B) R E ↔ CanStep (B := B) R E p := by
  classical
  simp [step]

theorem step_mono (R : A → A → Prop) : Monotone (step (B := B) R) := by
  intro E F hEF p hp
  obtain ⟨c, s, hc, hs⟩ := (mem_step_iff R E p).mp hp
  exact (mem_step_iff R F p).mpr ⟨c, s, fun b => ⟨(hc b).1, hEF (hc b).2⟩, hs⟩

theorem step_initial_subset (R : A → A → Prop) :
    step (B := B) R initial ⊆ initial := by
  intro p hp
  obtain ⟨c, s, hc, hs⟩ := (mem_step_iff R initial p).mp hp
  simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  intro ha
  obtain ⟨b, hb⟩ := hs p.1 ha
  exact (hc b).2 (hb (c b) (hc b).1)

theorem exclusions_succ_subset (R : A → A → Prop) (n : ℕ) :
    exclusions (B := B) R (n + 1) ⊆ exclusions (B := B) R n := by
  induction n with
  | zero => exact step_initial_subset R
  | succ n ih => exact step_mono R ih

theorem exclusions_antitone (R : A → A → Prop) :
    Antitone (exclusions (B := B) R) :=
  antitone_nat_of_succ_le (exclusions_succ_subset R)

theorem stationary_add (R : A → A → Prop) (k : ℕ)
    (hk : exclusions (B := B) R (k + 1) = exclusions (B := B) R k) (m : ℕ) :
    exclusions (B := B) R (k + m) = exclusions (B := B) R k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      exclusions (B := B) R (k + (m + 1)) =
          step (B := B) R (exclusions (B := B) R (k + m)) := by
            rw [← Nat.add_assoc]; rfl
      _ = step (B := B) R (exclusions (B := B) R k) := congrArg _ ih
      _ = exclusions (B := B) R k := hk

theorem exists_stationary (R : A → A → Prop) :
    ∃ k ≤ heightBound (A := A),
      exclusions (B := B) R (k + 1) = exclusions (B := B) R k := by
  classical
  by_contra h
  push_neg at h
  have drop : ∀ n ≤ heightBound (A := A) + 1,
      (exclusions (B := B) R n).card + n ≤ heightBound (A := A) := by
    intro n
    induction n with
    | zero => intro _; simp [exclusions, heightBound]
    | succ n ih =>
      intro hn
      have hn' : n ≤ heightBound (A := A) := by omega
      have hi := ih (by omega)
      have hs : exclusions (B := B) R (n + 1) ⊂ exclusions (B := B) R n :=
        Finset.ssubset_iff_subset_ne.mpr ⟨exclusions_succ_subset R n, h n hn'⟩
      have hc := Finset.card_lt_card hs
      omega
  have hc := drop (heightBound (A := A) + 1) le_rfl
  omega

theorem stationary_at_bound (R : A → A → Prop) :
    exclusions (B := B) R (heightBound (A := A) + 1) =
      exclusions (B := B) R (heightBound (A := A)) := by
  obtain ⟨k, hk, heq⟩ := exists_stationary (B := B) R
  have h0 := stationary_add R k heq (heightBound (A := A) - k)
  have h1 := stationary_add R k heq (heightBound (A := A) - k + 1)
  have hn : k + (heightBound (A := A) - k) = heightBound (A := A) := Nat.add_sub_of_le hk
  rw [← Nat.add_assoc, hn] at h1
  rw [hn] at h0
  exact h1.trans h0.symm

theorem bound_subset_all (R : A → A → Prop) (n : ℕ) :
    exclusions (B := B) R (heightBound (A := A)) ⊆ exclusions (B := B) R n := by
  by_cases hn : n ≤ heightBound (A := A)
  · exact exclusions_antitone R hn
  · have hn' : heightBound (A := A) ≤ n := by omega
    have heq := stationary_add (B := B) R (heightBound (A := A))
      (stationary_at_bound (B := B) R)
      (n - heightBound (A := A))
    rw [Nat.add_sub_of_le hn'] at heq
    exact le_of_eq heq.symm

/-- The unbounded support-equality question is a single finite test. -/
theorem eventual_common_iff (R : A → A → Prop) :
    (∃ n, CommonAt (B := B) R n) ↔ CommonAt (B := B) R (heightBound (A := A)) := by
  constructor
  · rintro ⟨n, hn⟩
    rw [common_iff_no_singleton] at hn ⊢
    intro a a' ha
    exact hn a a' (bound_subset_all R n ha)
  · intro h
    exact ⟨heightBound (A := A), h⟩

theorem postfixed_subset_all (R : A → A → Prop) (E : Finset (A × Finset A))
    (h0 : E ⊆ initial) (h1 : E ⊆ step (B := B) R E) (n : ℕ) :
    E ⊆ exclusions (B := B) R n := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h1.trans (step_mono R ih)

/-- A finite local certificate is equivalent to failure at every depth. -/
theorem no_eventual_common_iff_blocking (R : A → A → Prop) :
    (¬ ∃ n, CommonAt (B := B) R n) ↔
      ∃ E : Finset (A × Finset A), BlockingFamily (B := B) R E := by
  classical
  constructor
  · intro h
    have hn : ¬ CommonAt (B := B) R (heightBound (A := A)) := by
      intro hc
      exact h ⟨_, hc⟩
    rw [common_iff_no_singleton] at hn
    push_neg at hn
    refine ⟨exclusions (B := B) R (heightBound (A := A)), ?_, ?_, hn⟩
    · exact exclusions_antitone R (Nat.zero_le _)
    · exact le_of_eq (stationary_at_bound (B := B) R).symm
  · rintro ⟨E, h0, h1, a, a', hmem⟩ ⟨n, hn⟩
    exact (common_iff_no_singleton R n).mp hn a a'
      (postfixed_subset_all R E h0 h1 n hmem)

theorem heightBound_le : heightBound (A := A) ≤ Fintype.card A * 2 ^ Fintype.card A := by
  have h := Finset.card_le_card (Finset.filter_subset (fun p : A × Finset A => p.1 ∉ p.2)
    Finset.univ)
  simpa [heightBound, initial, Fintype.card_prod, Fintype.card_finset] using h

end CommonSupport
