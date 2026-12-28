module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

/-- `lem:shell` The shifted binomial bound is superadditive. -/
theorem amplification_superadd (s t : ℕ) :
    amplification s + amplification t ≤ amplification (s + t) := by
  induction t with
  | zero => simp [amplification]
  | succ t ih =>
    have hmono := Nat.choose_le_choose 3 (show t + 3 ≤ s + t + 3 by omega)
    have ht : amplification (t + 1) =
        (t + 3).choose 3 + amplification t := by
      simpa [amplification, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (t + 3) 3)
    have hst : amplification (s + (t + 1)) =
        (s + t + 3).choose 3 + amplification (s + t) := by
      simpa [amplification, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' (s + t + 3) 3)
    omega

theorem amplification_mono {s t : ℕ} (h : s ≤ t) :
    amplification s ≤ amplification t :=
  Nat.choose_le_choose 4 (by omega)

/-- `lem:shell` Its successive increments are positive. -/
theorem amplification_lt_succ (s : ℕ) :
    amplification s < amplification (s + 1) := by
  have hp : 0 < (s + 3).choose 3 := Nat.choose_pos (by omega)
  have he : amplification (s + 1) =
      (s + 3).choose 3 + amplification s := by
    simpa [amplification, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.choose_succ_succ' (s + 3) 3)
  omega

theorem mergeAt_good {F : Forest α} (hF : Good F)
    {b c : Block α} (hb : b ∈ F) (hc : c ∈ F)
    (hoverlap : 3 ≤ (b.1 ∩ c.1).card) : Good (mergeAt F b c) := by
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · have hb' := hF b hb
    have hc' := hF c hc
    have hcard := Finset.card_union_add_card_inter b.1 c.1
    simp only [merged]
    constructor <;> omega
  · exact hF d (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))

theorem mergeAt_refines (F : Forest α) (b c : Block α) :
    Refines F (mergeAt F b c) := by
  intro d hd
  by_cases hdb : d = b
  · subst d
    exact ⟨merged b c, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
  by_cases hdc : d = c
  · subst d
    exact ⟨merged b c, Finset.mem_insert_self _ _, Finset.subset_union_right⟩
  · refine ⟨d, Finset.mem_insert_of_mem ?_, Finset.Subset.refl _⟩
    simp [hd, hdb, hdc]

omit [DecidableEq α] in
theorem refines_trans {F G H : Forest α} (hFG : Refines F G)
    (hGH : Refines G H) : Refines F H := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := hFG b hb
  obtain ⟨d, hd, hcd⟩ := hGH c hc
  exact ⟨d, hd, hbc.trans hcd⟩

theorem mergeAt_mass_le {F : Forest α} {b c : Block α}
    (hb : b ∈ F) (hc : c ∈ F) (hbc : b ≠ c) :
    mass (mergeAt F b c) ≤ mass F := by
  have hc' : c ∈ F.erase b := by simp [hc, hbc.symm]
  have h1 := Finset.sum_erase_add F (fun d : Block α => d.2) hb
  have h2 := Finset.sum_erase_add (F.erase b) (fun d : Block α => d.2) hc'
  have h3 : mass (mergeAt F b c) ≤
      mass ((F.erase b).erase c) + b.2 + c.2 := by
    by_cases hm : merged b c ∈ (F.erase b).erase c
    · simp only [mass, mergeAt, Finset.insert_eq_of_mem hm]
      omega
    · unfold mass mergeAt
      rw [Finset.sum_insert hm]
      change b.2 + c.2 + ∑ d ∈ (F.erase b).erase c, d.2 ≤
        (∑ d ∈ (F.erase b).erase c, d.2) + b.2 + c.2
      omega
  unfold mass at *
  omega

theorem mergeAt_card_lt {F : Forest α} {b c : Block α}
    (hb : b ∈ F) (hc : c ∈ F) (hbc : b ≠ c) :
    (mergeAt F b c).card < F.card := by
  have hc' : c ∈ F.erase b := by simp [hc, hbc.symm]
  have h1 := Finset.card_erase_add_one hb
  have h2 := Finset.card_erase_add_one hc'
  have h3 := Finset.card_insert_le (merged b c) ((F.erase b).erase c)
  unfold mergeAt
  omega

/-- `lem:envelope` Merging yields a stable cover with bounded total weight. -/
theorem stable_envelope_exists (F : Forest α) (hF : Good F) :
    ∃ G : Forest α, Good G ∧ Stable G ∧ Refines F G ∧ mass G ≤ mass F := by
  classical
  have aux : ∀ k : ℕ, ∀ F : Forest α, F.card = k → Good F →
      ∃ G : Forest α, Good G ∧ Stable G ∧ Refines F G ∧ mass G ≤ mass F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hcard hgood
      by_cases hstable : Stable F
      · exact ⟨F, hgood, hstable, fun b hb => ⟨b, hb, Finset.Subset.refl _⟩,
          Nat.le_refl _⟩
      · simp only [Stable] at hstable
        push Not at hstable
        obtain ⟨b, hb, c, hc, hbc, hbad⟩ := hstable
        have hshort : (mergeAt F b c).card < k := by
          simpa [hcard] using mergeAt_card_lt hb hc hbc
        obtain ⟨G, hG, hsG, hrG, hmG⟩ :=
          ih (mergeAt F b c).card hshort (mergeAt F b c) rfl
            (mergeAt_good hgood hb hc (by omega))
        exact ⟨G, hG, hsG, refines_trans (mergeAt_refines F b c) hrG,
          hmG.trans (mergeAt_mass_le hb hc hbc)⟩
  exact aux F.card F rfl hF

theorem initialForest_good (seeds : Finset (Finset α))
    (hseeds : ∀ q ∈ seeds, q.card = 4) : Good (initialForest seeds) := by
  intro b hb
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨by omega, by simp [hseeds q hq]⟩

theorem initialForest_mass (seeds : Finset (Finset α)) :
    mass (initialForest seeds) = seeds.card := by
  unfold mass initialForest
  rw [Finset.sum_image]
  · simp
  · intro q hq r hr heq
    exact congrArg Prod.fst heq

theorem mem_shell_iff {F : Forest α} {q : Finset α} :
    q ∈ shell F ↔ ∃ b ∈ F, q ⊆ b.1 ∧ q.card = 4 := by
  simp [shell, quartets, Finset.mem_powersetCard]

/-- `lem:shell` The total weight bounds the entire shell. -/
theorem shell_card_bound (F : Forest α) :
    Good F → (shell F).card ≤ amplification (mass F) := by
  classical
  induction F using Finset.induction_on with
  | empty => intro _; simp [shell, mass, amplification]
  | @insert b F hb ih =>
    intro hgood
    have hbG := hgood b (Finset.mem_insert_self _ _)
    have hFG : Good F := fun c hc => hgood c (Finset.mem_insert_of_mem hc)
    have hFbound := ih hFG
    have hbBound : b.1.card.choose 4 ≤ amplification b.2 :=
      Nat.choose_le_choose 4 hbG.2
    have hshell : shell (insert b F) = quartets b.1 ∪ shell F := by
      simp [shell]
    have hmass : mass (insert b F) = b.2 + mass F := by
      simp [mass, hb]
    calc
      (shell (insert b F)).card ≤ (quartets b.1).card + (shell F).card := by
        rw [hshell]
        exact Finset.card_union_le _ _
      _ = b.1.card.choose 4 + (shell F).card := by
        simp [quartets, Finset.card_powersetCard]
      _ ≤ amplification b.2 + amplification (mass F) :=
        Nat.add_le_add hbBound hFbound
      _ ≤ amplification (mass (insert b F)) := by
        rw [hmass]
        exact amplification_superadd _ _

end BlobAmplification
