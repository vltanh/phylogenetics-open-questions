module

public import FixingExtremum.Degree
public import FixingExtremum.Equal
public import FixingExtremum.Arithmetic

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

theorem restrict_uniform {k : ℕ} {U Y : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) : Uniform k Y (D.filter (· ⊆ Y)) := by
  intro F h
  exact ⟨(Finset.mem_filter.mp h).2, (un _ (Finset.mem_filter.mp h).1).2⟩

/-- **Lemma 2.1** (`lem:restriction`), first part: stability passes to a restriction. -/
theorem restrict_stable {U Y : Finset α} {D : Finset (Finset α)}
    (yu : Y ⊆ U) (st : Stable U D) : Stable Y (D.filter (· ⊆ Y)) := by
  intro F h y hy hf
  obtain ⟨hD,s⟩ := Finset.mem_filter.mp h
  obtain ⟨x,hx,hr⟩ := st F hD y (yu hy) hf
  exact ⟨x,hx,Finset.mem_filter.mpr ⟨hr,Finset.insert_subset hy ((Finset.erase_subset ..).trans s)⟩⟩

theorem partition_card_sum {k : ℕ} {U : Finset α} {P : Finset (Finset α)}
    (part : IsPartition k U P) : U.card = ∑ B ∈ P, B.card := by
  have hunion : P.biUnion id = U := by
    ext x
    simpa only [Finset.mem_biUnion, id_eq] using
      (show (∃ B ∈ P, x ∈ B) ↔ x ∈ U from
        ⟨fun ⟨B,hB,hx⟩ => part.2.2.1 B hB hx, part.2.2.2.2 x⟩)
  rw [← hunion, Finset.card_biUnion (t := id) (by
    intro B hB C hC hBC
    exact part.2.2.2.1 B hB C hC hBC)]
  rfl

theorem partition_excess {k : ℕ} {U A : Finset α} {P : Finset (Finset α)}
    {v : α} (hv : v ∈ U) (part : IsPartition k (U.erase v) P) (ha : A ∈ P) :
    U.card = k + A.card + ∑ B ∈ P.erase A, (B.card-1) := by
  have sum := partition_card_sum part
  have sizes := Finset.add_sum_erase P Finset.card ha
  have sc := sum_card_eq_parts_add_excess (P.erase A)
    (fun B h => part.2.1 B (Finset.mem_of_mem_erase h))
  rw [Finset.card_erase_of_mem hv] at sum
  rw [Finset.card_erase_of_mem ha, part.1] at sc
  have : 0 < k := part.1 ▸ Finset.card_pos.mpr ⟨A,ha⟩
  have : 0 < U.card := Finset.card_pos.mpr ⟨v,hv⟩
  omega

theorem restriction_complement_count {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (v : α) :
    (D.filter (· ⊆ U.erase v)).card + (D.filter (v ∈ ·)).card = D.card := by
  have eq : (D.filter (· ⊆ U.erase v)) = D.filter (v ∉ ·) := by
    ext F
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hf => ?_)
    exact ⟨fun h hin => Finset.notMem_erase v U (h hin),
      fun h x hx => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hx), (un F hf).1 hx⟩⟩
  rw [eq, Nat.add_comm, Finset.card_filter_add_card_filter_not]

/-- The full induction step when all vertices of a block have the same profile. -/
theorem compress_bound {k : ℕ} {U A : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (st : Stable U D) (nc : NoCut k U D)
    (inside : A ⊆ U) (large : 2 ≤ A.card) {x₀ : α} (rep : x₀ ∈ A)
    (same : ∀ x ∈ A, profile U A D x = profile U A D x₀)
    (lower : ∀ x ∈ A, 3 ≤ (profile U A D x).card)
    (ih : ∀ Y : Finset α, Y.card < U.card → ∀ E : Finset (Finset α),
      Uniform k Y E → Stable Y E → NoCut k Y E → E.Nonempty → 3*Y.card ≤ E.card + 3*k+1) :
    3*U.card ≤ D.card + 3*k+1 := by
  let Y := insert x₀ (U \ A)
  let E := D.filter (· ⊆ Y)
  have yu : Y ⊆ U := Finset.insert_subset (inside rep) Finset.sdiff_subset
  have yc : Y.card + (A.card-1) = U.card := by
    have no : x₀ ∉ U \ A := fun h => (Finset.mem_sdiff.mp h).2 rep
    have eq := Finset.card_sdiff_add_card_eq_card inside
    dsimp [Y]
    rw [Finset.card_insert_of_notMem no]
    omega
  have ne : E.Nonempty := by
    have pos : 0 < (profile U A D x₀).card := by have := lower x₀ rep; omega
    obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
    obtain ⟨out,hit⟩ := mem_profile_iff.mp ht
    exact ⟨insert x₀ t, Finset.mem_filter.mpr ⟨hit,
      Finset.insert_subset_insert _ out⟩⟩
  have h := ih Y (by omega) E (restrict_uniform un) (restrict_stable yu st)
    (equal_profiles_noCut inside rep same nc) ne
  have d := deleted_profile_count rep lower
  change E.card + (A.card - 1)*3 ≤ D.card at d
  omega

end FixingExtremum
