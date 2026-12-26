module
public import CompartmentProfiles.Scenario

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

def extra {A : Type} [DecidableEq A] (B S : Finset A) : ℕ :=
  if (S \ B).Nonempty then 1 else 0

def miss {A : Type} [DecidableEq A] (B : Finset A) (p : A) : ℕ :=
  if p ∈ B then 0 else 1

lemma box_point {A J : Type} [Fintype A] [DecidableEq A] (B S : J → Finset A) (j : J) (p : A) :
    miss (B j) p ≤ extra (B j) (S j) + miss (S j) p ∧
    (miss (B j) p = extra (B j) (S j) + miss (S j) p ↔ p ∈ minimumBox B S j) := by
  by_cases hb : p ∈ B j <;> by_cases hs : p ∈ S j <;> by_cases he : (S j \ B j).Nonempty <;>
    simp [miss,extra,minimumBox,hb,hs,he]
  exact False.elim (he ⟨p,mem_sdiff.mpr ⟨hs,hb⟩⟩)

lemma box_nonempty {A J : Type} [Fintype A] [DecidableEq A] (B S : J → Finset A)
    (h : ∀ j, (S j).Nonempty) (j : J) : (minimumBox B S j).Nonempty := by
  unfold minimumBox
  split
  · assumption
  · exact (h j).mono subset_union_left

lemma box_sum {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (B S : J → Finset A) (x : J → A) :
    unitProfile (violations B S) S x ≥ unitProfile 0 B x ∧
    (unitProfile (violations B S) S x = unitProfile 0 B x ↔ ∀ j, x j ∈ minimumBox B S j) := by
  have he : violations B S = ∑ j, extra (B j) (S j) := by simp [violations,extra]
  have hle (j) (_ : j ∈ univ) := (box_point B S j (x j)).1
  unfold unitProfile
  rw [he,← sum_add_distrib,zero_add]
  exact ⟨sum_le_sum hle,eq_comm.trans ((sum_eq_sum_iff_of_le hle).trans
    (by simp only [mem_univ,forall_true_left, (box_point B S _ _).2]))⟩

lemma profile_exact {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (a c : ℕ) (B S : J → Finset A) (h : a + violations B S ≤ c) (x : J → A) :
    unitProfile a B x ≤ unitProfile c S x ∧
      (unitProfile c S x = unitProfile a B x ↔
        c = a + violations B S ∧ ∀ j, x j ∈ minimumBox B S j) := by
  obtain ⟨h1,h2⟩ := box_sum B S x
  rw [← h2]
  unfold unitProfile at *
  omega

lemma pick_coordinate {A J : Type} (S : J → Finset A) (h : ∀ j, (S j).Nonempty)
    (j : J) (p : A) (hp : p ∈ S j) : ∃ x : J → A, x j = p ∧ ∀ i, x i ∈ S i := by
  classical
  choose x hx using h
  refine ⟨fun i => if i = j then p else x i,by simp,fun i => ?_⟩
  dsimp only
  split
  · subst i; exact hp
  · exact hx i

lemma unit_floor {A J T : Type} [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (x : J → A) :
    unitEnvelope offset roots x = minimumOffset offset ↔
      ∃ t, offset t = minimumOffset offset ∧ ∀ j, x j ∈ roots t j := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := min_at (fun t => unitProfile (offset t) (roots t) x)
    have he : unitProfile (offset t) (roots t) x = minimumOffset offset := ht.symm.trans h
    have ho : offset t = minimumOffset offset :=
      le_antisymm ((profile_lb ..).trans_eq he) (min_le_at _ t)
    exact ⟨t,ho,(profile_zero ..).mp (he.trans ho.symm)⟩
  · rintro ⟨t,ho,hx⟩
    exact le_antisymm ((min_le_at _ t).trans_eq (((profile_zero ..).mpr hx).trans ho))
      (envelope_lb ..)

lemma unit_floor_identity {A J T : Type} [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (h : ∀ t j, (roots t j).Nonempty)
    (a : ℕ) (B : J → Finset A) (hB : ∀ j, (B j).Nonempty)
    (same : ∀ x, unitEnvelope offset roots x = unitProfile a B x) :
    a = minimumOffset offset ∧ B = unionAtFloor offset roots := by
  have ha : a = minimumOffset offset := by
    choose x hx using hB
    obtain ⟨t,ht⟩ := min_at offset
    choose y hy using h t
    exact le_antisymm ((profile_lb a B y).trans_eq ((same y).symm.trans
      ((unit_floor ..).mpr ⟨t,ht.symm,hy⟩))) ((envelope_lb offset roots x).trans_eq
        ((same x).trans ((profile_zero ..).mpr hx)))
  have iff_at (x) := unit_floor offset roots x
  simp_rw [same,← ha,profile_zero] at iff_at
  refine ⟨ha,?_⟩
  ext j p
  simp only [unionAtFloor,mem_biUnion,mem_filter,mem_univ,true_and,← ha]
  constructor
  · intro hp
    obtain ⟨x,he,hx⟩ := pick_coordinate B hB j p hp
    obtain ⟨t,ht,hr⟩ := (iff_at x).mp hx
    exact ⟨t,ht,he ▸ hr j⟩
  · rintro ⟨t,ht,hp⟩
    obtain ⟨x,he,hx⟩ := pick_coordinate (roots t) (h t) j p hp
    exact he ▸ (iff_at x).mpr ⟨t,ht,hx⟩ j

/-- `boxes` Exact unit terminals require the floor projections, sufficient offsets and covering boxes. -/
theorem unit_box_criterion {A J T : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (h : ∀ t j, (roots t j).Nonempty)
    (a : ℕ) (B : J → Finset A) (hB : ∀ j, (B j).Nonempty) :
    (∀ x, unitEnvelope offset roots x = unitProfile a B x) ↔
      a = minimumOffset offset ∧ B = unionAtFloor offset roots ∧
      (∀ t, a + violations B (roots t) ≤ offset t) ∧
      (∀ x : J → A, ∃ t, offset t = a + violations B (roots t) ∧
        ∀ j, x j ∈ minimumBox B (roots t) j) := by
  constructor
  · intro same
    obtain ⟨ha,hb⟩ := unit_floor_identity offset roots h a B hB same
    have hd (t) : a + violations B (roots t) ≤ offset t := by
      choose x hx using box_nonempty B (roots t) (h t)
      have h1 : unitProfile a B x ≤ unitProfile (offset t) (roots t) x :=
        (same x).symm.le.trans (min_le_at _ t)
      have h2 := (box_sum _ _ x).2.mpr hx
      unfold unitProfile at *
      omega
    refine ⟨ha,hb,hd,fun x => ?_⟩
    obtain ⟨t,ht⟩ := min_at (fun t => unitProfile (offset t) (roots t) x)
    exact ⟨t,(profile_exact _ _ _ _ (hd t) x).2.mp (ht.symm.trans (same x))⟩
  · rintro ⟨_,_,hd,hx⟩ x
    obtain ⟨t,ht⟩ := hx x
    exact le_antisymm ((min_le_at _ t).trans_eq ((profile_exact _ _ _ _ (hd t) x).2.mpr ht))
      (le_min_at _ fun u => (profile_exact _ _ _ _ (hd u) x).1)

end CompartmentProfilesProof
