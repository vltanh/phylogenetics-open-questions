import Mathlib

/-! Counting local witnesses for complete quartet systems. The two inputs from
the testing literature are visible in the hypotheses: anchored local recognition
(in six-taxon form) and soundness of a uniform padded sample. -/
namespace QuartetSoundness
open Finset
variable {α : Type*} [DecidableEq α]

/-- Number of k-subsets of U containing a prescribed j-subset. -/
theorem supersets_card (U Z : Finset α) (hZU : Z ⊆ U) (k : ℕ) (hk : Z.card ≤ k) :
    ((U.powersetCard k).filter (Z ⊆ ·)).card = (U.card - Z.card).choose (k - Z.card) := by
  classical
  rw [← card_sdiff hZU, ← card_powersetCard]
  apply card_bij' (fun S _ => S \ Z) (fun R _ => R ∪ Z)
  · intro S h
    obtain ⟨⟨hSU,hkS⟩,hZS⟩ := (mem_filter.mp h).imp_left mem_powersetCard.mp
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩, by rw [card_sdiff hZS,hkS]⟩
  · intro R h
    obtain ⟨hr,hc⟩ := mem_powersetCard.mp h
    have hd : Disjoint R Z := by
      rw [disjoint_left]
      exact fun x hx => (mem_sdiff.mp (hr hx)).2
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, subset_union_right⟩
    · exact union_subset (hr.trans sdiff_subset) hZU
    · rw [card_union_of_disjoint hd,hc]; omega
  · intro S h
    exact sdiff_union_of_subset (mem_filter.mp h).2
  · intro R h
    obtain ⟨hr,-⟩ := mem_powersetCard.mp h
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun z => z.1.resolve_right z.2, fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hr hx)).2⟩⟩

/-- A bad five-set stays detectable through any sixth taxon, on their six-set. -/
def Propagates (U : Finset α) (B : Finset (Finset α)) : Prop :=
  ∀ Z ∈ B, ∀ x ∈ U, x ∉ Z → ∃ W ∈ B, x ∈ W ∧ W ⊆ insert x Z

/-- One bad quintet forces at least |S|−4 distinct bad quintets inside S. -/
theorem witnesses_in_sample (U S : Finset α) (B : Finset (Finset α))
    (uniform : B ⊆ U.powersetCard 5) (prop : Propagates U B)
    (hSU : S ⊆ U) {Z : Finset α} (hZ : Z ∈ B) (hZS : Z ⊆ S) :
    S.card - 4 ≤ (B.filter (· ⊆ S)).card := by
  classical
  have hz5 := (mem_powersetCard.mp (uniform hZ)).2
  let others := (B.filter (· ⊆ S)).erase Z
  have H (x : α) (hx : x ∈ S \ Z) :
      ∃ W ∈ others, x ∈ W ∧ W ⊆ insert x Z := by
    obtain ⟨W, hw, hxw, hsub⟩ := prop Z hZ x (hSU (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
    refine ⟨W, mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hw,hsub.trans ?_⟩⟩, hxw,hsub⟩
    · rintro rfl; exact (mem_sdiff.mp hx).2 hxw
    · exact insert_subset (mem_sdiff.mp hx).1 hZS
  choose f hf using H
  have hcard := card_le_card_of_injOn (s := S \ Z) (t := others)
    (fun x => if hx : x ∈ S \ Z then f x hx else Z)
    (by intro x hx; simpa only [dif_pos hx] using (hf x hx).1)
    (by
      intro x hx y hy he
      change x ∈ S \ Z at hx
      change y ∈ S \ Z at hy
      simp only [dif_pos hx, dif_pos hy] at he
      have mem := (hf y hy).2.2 (he ▸ (hf x hx).2.1)
      exact (mem_insert.mp mem).resolve_right (mem_sdiff.mp hx).2)
  have hZ' : Z ∈ B.filter (· ⊆ S) := mem_filter.mpr ⟨hZ,hZS⟩
  rw [card_sdiff hZS, hz5] at hcard
  have hothers : others.card + 1 = (B.filter (· ⊆ S)).card := card_erase_add_one hZ'
  omega

/-- The counting form of the upper density bound for any disagreement set E. -/
theorem upper_incidence (U : Finset α) (E B : Finset (Finset α))
    (hE : E ⊆ U.powersetCard 4) (hB : B ⊆ U.powersetCard 5)
    (hits : ∀ Z ∈ B, ∃ Y ∈ E, Y ⊆ Z) : B.card ≤ E.card * (U.card - 4) := by
  classical
  have hh := card_mul_le_card_mul (s := B) (t := E) (m := 1) (n := U.card - 4)
    (fun Z Y => Y ⊆ Z) (fun Z hz => by
      obtain ⟨Y,hy,hYZ⟩ := hits Z hz
      exact card_pos.mpr ⟨Y,mem_filter.mpr ⟨hy,hYZ⟩⟩) (fun Y hy => by
        obtain ⟨hYU, h4⟩ := mem_powersetCard.mp (hE hy)
        calc (bipartiteBelow (fun Z Y => Y ⊆ Z) B Y).card
           ≤ ((U.powersetCard 5).filter (Y ⊆ ·)).card := card_le_card
              (fun Z hz => mem_filter.mpr ⟨hB (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
          _ = U.card - 4 := by rw [supersets_card U Y hYU 5 (by omega),h4]; simp)
  simpa using hh

def badSamples (U : Finset α) (B : Finset (Finset α)) (k : ℕ) : Finset (Finset α) :=
  (U.powersetCard k).filter (fun S => ∃ Z ∈ B, Z ⊆ S)

/-- Exact finite amplification from fixed-size-sample soundness to quintet density. -/
theorem sampling_transfer (U : Finset α) (B : Finset (Finset α)) (k : ℕ)
    (h5 : 5 ≤ k) (hkn : k ≤ U.card) (uniform : B ⊆ U.powersetCard 5)
    (prop : Propagates U B) :
    (badSamples U B k).card * U.card.choose 5 * 5 ≤
      U.card.choose k * B.card * k.choose 4 := by
  classical
  have hh := card_mul_le_card_mul (s := badSamples U B k) (t := B)
    (m := k-4) (n := (U.card-5).choose (k-5)) (fun S Z => Z ⊆ S)
    (fun S hs => by
      obtain ⟨hsk,Z,hz,hsz⟩ := mem_filter.mp hs
      obtain ⟨hSU,hcard⟩ := mem_powersetCard.mp hsk
      simpa only [bipartiteAbove, ← hcard] using witnesses_in_sample U S B uniform prop hSU hz hsz)
    (fun Z hz => by
      obtain ⟨hZU,hc⟩ := mem_powersetCard.mp (uniform hz)
      calc (bipartiteBelow _ _ Z).card
           ≤ ((U.powersetCard k).filter (Z ⊆ ·)).card := card_le_card
               (fun S hs => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,(mem_filter.mp hs).2⟩)
         _ = _ := by rw [supersets_card U Z hZU k (by omega),hc])
  have hchoose := Nat.choose_mul hkn h5
  have hstep : k.choose 5 * 5 = k.choose 4 * (k-4) := Nat.choose_succ_right_eq k 4
  have hn := Nat.mul_le_mul_right (U.card.choose 5 * 5) hh
  apply Nat.le_of_mul_le_mul_right (c := k-4) _ (by omega)
  calc _ = ((badSamples U B k).card * (k-4)) * (U.card.choose 5 * 5) := by ring
       _ ≤ _ := hn
       _ = B.card * (U.card.choose 5 * (U.card-5).choose (k-5)) * 5 := by ring
       _ = _ := by rw [← hchoose]; rw [show B.card * (U.card.choose k * k.choose 5) * 5 =
             U.card.choose k * B.card * (k.choose 5 * 5) by ring,hstep]; ring

/-- From sample rejection probability at least two thirds, quintet density
is at least (10/3)/choose(k,4). No independence of the adaptive queries enters. -/
theorem soundness_bound (U : Finset α) (B : Finset (Finset α)) (k : ℕ)
    (h5 : 5 ≤ k) (hkn : k ≤ U.card) (uniform : B ⊆ U.powersetCard 5)
    (prop : Propagates U B)
    (sound : 2 * U.card.choose k ≤ 3 * (badSamples U B k).card) :
    10 * U.card.choose 5 ≤ 3 * k.choose 4 * B.card := by
  have hh := sampling_transfer U B k h5 hkn uniform prop
  apply Nat.le_of_mul_le_mul_right (c := U.card.choose k) _ (Nat.choose_pos hkn)
  calc _ = (2 * U.card.choose k) * (U.card.choose 5 * 5) := by ring
       _ ≤ (3 * (badSamples U B k).card) * (U.card.choose 5 * 5) := Nat.mul_le_mul_right _ sound
       _ = 3 * ((badSamples U B k).card * U.card.choose 5 * 5) := by ring
       _ ≤ 3 * (U.card.choose k * B.card * k.choose 4) := Nat.mul_le_mul_left 3 hh
       _ = _ := by ring

theorem upper_density (U : Finset α) (E B : Finset (Finset α))
    (hE : E ⊆ U.powersetCard 4) (hB : B ⊆ U.powersetCard 5)
    (hits : ∀ Z ∈ B, ∃ Y ∈ E, Y ⊆ Z) :
    B.card * U.card.choose 4 ≤ 5 * E.card * U.card.choose 5 := by
  calc _ ≤ (E.card * (U.card - 4)) * U.card.choose 4 :=
          Nat.mul_le_mul_right _ (upper_incidence U E B hE hB hits)
       _ = E.card * (U.card.choose 4 * (U.card - 4)) := by ring
       _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

end QuartetSoundness
