module

public import BlobAmplification.Envelope

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

theorem mem_closure_iff {U : Finset α} {T : Table α}
    {seeds : Finset (Finset α)} {q : Finset α} :
    q ∈ closure U T seeds ↔ q ∈ quartets U ∧
      ∀ B : Finset (Finset α), seeds ⊆ B → Closed U T B → q ∈ B := by
  classical
  simp [closure]

/-- `lem:least` Every closed extension contains the closure. -/
theorem closure_least {U : Finset α} {T : Table α}
    {seeds B : Finset (Finset α)} (hseed : seeds ⊆ B) (hB : Closed U T B) :
    closure U T seeds ⊆ B := by
  intro q hq
  exact (mem_closure_iff.mp hq).2 B hseed hB

theorem seeds_subset_closure {U : Finset α} {T : Table α}
    {seeds : Finset (Finset α)} (hseed : seeds ⊆ quartets U) :
    seeds ⊆ closure U T seeds := by
  intro q hq
  exact mem_closure_iff.mpr ⟨hseed hq, fun B hB _ => hB hq⟩

/-- `lem:least` The universal closure satisfies every five-taxon rule. -/
theorem closure_closed (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) : Closed U T (closure U T seeds) := by
  intro S hSU hS a ha b hb hab hA hB hw q hq
  obtain ⟨hqS, hq4⟩ := Finset.mem_powersetCard.mp hq
  refine mem_closure_iff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hqS.trans hSU, hq4⟩, ?_⟩
  intro C hseedC hC
  apply hC S hSU hS a ha b hb hab
  · exact (mem_closure_iff.mp hA).2 C hseedC hC
  · exact (mem_closure_iff.mp hB).2 C hseedC hC
  · obtain ⟨c, hc, hca, hcb, hcB | hcut⟩ := hw
    · exact ⟨c, hc, hca, hcb, Or.inl ((mem_closure_iff.mp hcB).2 C hseedC hC)⟩
    · exact ⟨c, hc, hca, hcb, Or.inr hcut⟩
  · exact Finset.mem_powersetCard.mpr ⟨hqS, hq4⟩

theorem closure_mono {U : Finset α} {T : Table α}
    {seeds seeds' : Finset (Finset α)} (h : seeds ⊆ seeds') :
    closure U T seeds ⊆ closure U T seeds' := by
  intro q hq
  obtain ⟨hqU, hqC⟩ := mem_closure_iff.mp hq
  exact mem_closure_iff.mpr ⟨hqU, fun B hB hc => hqC B (h.trans hB) hc⟩

/-- `lem:least` Closing a family twice gives the same family. -/
theorem closure_idempotent {U : Finset α} {T : Table α}
    {seeds : Finset (Finset α)} (hs : seeds ⊆ quartets U) :
    closure U T (closure U T seeds) = closure U T seeds := by
  apply Finset.Subset.antisymm
  · exact closure_least (Finset.Subset.refl _) (closure_closed U T seeds)
  · exact closure_mono (seeds_subset_closure hs)

/-- `lem:shell` A rule cannot leave the union of terminal block quartets. -/
theorem stable_shell_closed {F : Forest α} (hF : Stable F)
    (U : Finset α) (T : Table α) : Closed U T (shell F) := by
  intro S _ hS a ha b hb hab hA hB _ q hq
  obtain ⟨C, hC, hAC, _⟩ := mem_shell_iff.mp hA
  obtain ⟨D, hD, hBD, _⟩ := mem_shell_iff.mp hB
  have hb' : b ∈ S.erase a := by simp [hb, hab.symm]
  have hi : S.erase a ∩ S.erase b = (S.erase a).erase b := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  have hthree : (S.erase a ∩ S.erase b).card = 3 := by
    rw [hi, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hS]
  have hlarge : 3 ≤ (C.1 ∩ D.1).card := by
    rw [← hthree]
    exact Finset.card_le_card (Finset.inter_subset_inter hAC hBD)
  have hCD : C = D := by
    by_contra hne
    have hsmall := hF C hC D hD hne
    omega
  subst D
  have hSC : S ⊆ C.1 := by
    intro x hx
    by_cases hxa : x = a
    · have hxb : x ≠ b := fun h => hab (hxa.symm.trans h)
      exact hBD (Finset.mem_erase.mpr ⟨hxb, hx⟩)
    · exact hAC (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  obtain ⟨hqS, hq4⟩ := Finset.mem_powersetCard.mp hq
  exact mem_shell_iff.mpr ⟨C, hC, hqS.trans hSC, hq4⟩

/-- `thm:bound` The total seed count bounds the least closure. -/
theorem closure_card_bound (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    (closure U T seeds).card ≤ (seeds.card + 3).choose 4 := by
  have hfour : ∀ q ∈ seeds, q.card = 4 := by
    intro q hq
    exact (Finset.mem_powersetCard.mp (hs hq)).2
  obtain ⟨G, hG, hstable, href, hmass⟩ :=
    stable_envelope_exists (initialForest seeds) (initialForest_good seeds hfour)
  have hseedShell : seeds ⊆ shell G := by
    intro q hq
    have hqF : (q, 1) ∈ initialForest seeds :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    obtain ⟨b, hb, hqb⟩ := href (q, 1) hqF
    exact mem_shell_iff.mpr ⟨b, hb, hqb, hfour q hq⟩
  have hcl := closure_least hseedShell (stable_shell_closed hstable U T)
  have hm : mass G ≤ seeds.card := by
    simpa [initialForest_mass] using hmass
  exact (Finset.card_le_card hcl).trans
    ((shell_card_bound G hG).trans (amplification_mono hm))

/-- `thm:bound` All output quartets belong to the taxon universe. -/
theorem closure_card_universe_bound (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) :
    (closure U T seeds).card ≤ U.card.choose 4 := by
  have h : closure U T seeds ⊆ quartets U :=
    fun q hq => (mem_closure_iff.mp hq).1
  simpa [quartets] using Finset.card_le_card h

/-- `thm:bound` Complete collapse needs at least n minus three total seeds. -/
theorem complete_collapse_requires_seeds (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hn : 4 ≤ U.card)
    (hs : seeds ⊆ quartets U) (hfull : closure U T seeds = quartets U) :
    U.card - 3 ≤ seeds.card := by
  have hbound := closure_card_bound U T seeds hs
  rw [hfull] at hbound
  simp only [quartets, Finset.card_powersetCard] at hbound
  by_contra hnot
  have hsmall : seeds.card + 4 ≤ U.card := by omega
  have hmono := Nat.choose_le_choose 4 hsmall
  have hstrict := amplification_lt_succ seeds.card
  unfold amplification at hstrict
  have he : seeds.card + 1 + 3 = seeds.card + 4 := by omega
  rw [he] at hstrict
  omega

/-- `thm:bound` Only taxa in initial B rows can occur. -/
theorem support_locality (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    closure U T seeds ⊆ quartets (activeTaxa seeds) := by
  let F : Forest α := {(activeTaxa seeds, 1)}
  have hF : Stable F := by
    intro b hb c hc hbc
    simp only [F, Finset.mem_singleton] at hb hc
    exact (hbc (hb.trans hc.symm)).elim
  have hseeds : seeds ⊆ shell F := by
    intro q hq
    refine mem_shell_iff.mpr ⟨(activeTaxa seeds, 1), by simp [F], ?_, ?_⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨q, hq, hx⟩
    · exact (Finset.mem_powersetCard.mp (hs hq)).2
  have hc := closure_least hseeds (stable_shell_closed hF U T)
  simpa [F, shell] using hc

/-- `thm:bound` Each initial quartet contributes at most four taxa. -/
theorem activeTaxa_card_bound (seeds : Finset (Finset α))
    (hs : ∀ q ∈ seeds, q.card = 4) : (activeTaxa seeds).card ≤ 4 * seeds.card := by
  calc
    (activeTaxa seeds).card ≤ seeds.sum (fun q => q.card) := Finset.card_biUnion_le
    _ = seeds.sum (fun _ => 4) := Finset.sum_congr rfl hs
    _ = 4 * seeds.card := by simp [Nat.mul_comm]

end BlobAmplification
