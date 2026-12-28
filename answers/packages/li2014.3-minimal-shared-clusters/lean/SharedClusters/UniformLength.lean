import SharedClusters.RunDefs

/-!
A terminating one-step diamond has a unique terminal path length.
This module is generic. The application must prove both the rank decrease
and the diamond for the literal contraction relation.
-/

namespace SharedClusters.UniformLength

variable {α : Type*}

theorem terminal_run_exists (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a) (a : α) :
    ∃ n, TerminalRun R a n := by
  classical
  have aux : ∀ k, ∀ a, rank a = k → ∃ n, TerminalRun R a n := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha
      by_cases hnext : ∃ b, R a b
      · obtain ⟨b, hab⟩ := hnext
        have hlt : rank b < k := by simpa [ha] using decreases hab
        obtain ⟨n, hn⟩ := ih (rank b) hlt b rfl
        exact ⟨n + 1, b, hab, hn⟩
      · exact ⟨0, fun b hab => hnext ⟨b, hab⟩⟩
  exact aux (rank a) a rfl

theorem terminal_length_unique (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R) (a : α) {n m : ℕ}
    (hn : TerminalRun R a n) (hm : TerminalRun R a m) : n = m := by
  have aux : ∀ k, ∀ a, rank a = k → ∀ n m,
      TerminalRun R a n → TerminalRun R a m → n = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha n m hn hm
      cases n with
      | zero =>
        cases m with
        | zero => rfl
        | succ m =>
          obtain ⟨c, hac, _⟩ := hm
          exact False.elim (hn c hac)
      | succ n =>
        obtain ⟨b, hab, hbn⟩ := hn
        cases m with
        | zero => exact False.elim (hm b hab)
        | succ m =>
          obtain ⟨c, hac, hcm⟩ := hm
          have hbk : rank b < k := by simpa [ha] using decreases hab
          have hck : rank c < k := by simpa [ha] using decreases hac
          rcases diamond a b c hab hac with hbc | ⟨d, hbd, hcd⟩
          · subst c
            exact congrArg Nat.succ (ih (rank b) hbk b rfl n m hbn hcm)
          · obtain ⟨l, hdl⟩ := terminal_run_exists R rank decreases d
            have hbl : TerminalRun R b (l + 1) := ⟨d, hbd, hdl⟩
            have hcl : TerminalRun R c (l + 1) := ⟨d, hcd, hdl⟩
            have hn' := ih (rank b) hbk b rfl n (l + 1) hbn hbl
            have hm' := ih (rank c) hck c rfl m (l + 1) hcm hcl
            omega
  exact aux (rank a) a rfl n m hn hm

theorem steps_append_terminal (R : α → α → Prop) {a b : α} {n m : ℕ}
    (h : Steps R a b n) (ht : TerminalRun R b m) :
    TerminalRun R a (n + m) := by
  induction n generalizing a with
  | zero =>
    change a = b at h
    subst a
    simpa using ht
  | succ n ih =>
    obtain ⟨c, hac, hcb⟩ := h
    have htail := ih hcb
    have hrun : TerminalRun R a (n + m + 1) := ⟨c, hac, htail⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun

theorem steps_trans (R : α → α → Prop) {a b c : α} {n m : ℕ}
    (hab : Steps R a b n) (hbc : Steps R b c m) :
    Steps R a c (n + m) := by
  induction n generalizing a with
  | zero =>
    change a = b at hab
    subst a
    simpa using hbc
  | succ n ih =>
    obtain ⟨d, had, hdb⟩ := hab
    have htail := ih hdb
    have hpath : Steps R a c (n + m + 1) := ⟨d, had, htail⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpath

/-- If every coarse step has a nonempty refinement by diamond steps,
every terminal coarse run is no longer than a terminal diamond run.
The concrete application must supply this refinement, not merely posit it. -/
theorem refined_run_bound (R S : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R)
    (refines : ∀ {a b}, S a b → ∃ k, 0 < k ∧ Steps R a b k)
    (terminal : ∀ a, Terminal S a → Terminal R a)
    (a : α) {n m : ℕ} (hn : TerminalRun S a n)
    (hm : TerminalRun R a m) : n ≤ m := by
  have convert : ∀ n a, TerminalRun S a n →
      ∃ k, n ≤ k ∧ TerminalRun R a k := by
    intro n
    induction n with
    | zero =>
      intro a ha
      exact ⟨0, le_rfl, terminal a ha⟩
    | succ n ih =>
      intro a ha
      obtain ⟨b, hab, hbn⟩ := ha
      obtain ⟨k, hk, hkb⟩ := refines hab
      obtain ⟨l, hl, hbl⟩ := ih b hbn
      exact ⟨k + l, by omega, steps_append_terminal R hkb hbl⟩
  obtain ⟨k, hnk, hak⟩ := convert n a hn
  have hkm := terminal_length_unique R rank decreases diamond a hak hm
  omega

end SharedClusters.UniformLength
