module
public import GhostSurvival.Identify

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

def singletonLaw {X : Type} (G : GhostModel X) : BasalMixture X where
  base := G.base
  recipient := G.recipient
  ages := {G.donorAge}
  mass t := if t = G.donorAge then G.inheritance else 0
  older := by simp [G.donor_old]
  nonneg := by simp [G.inheritance_pos.le]
  outside := by intro g h; simp at h; simp [h]
  positive := by simpa using G.inheritance_pos
  subunit := by simpa using G.inheritance_lt

lemma observed_eq {X : Type} [DecidableEq X] (G : GhostModel X) :
    observedSurvival G = mixedSurvival (singletonLaw G) := by
  funext p t
  simp [singletonLaw,observedSurvival,mixedSurvival,BasalMixture.total,route,ghostRoute]

lemma observed_range {X : Type} [DecidableEq X] (G : GhostModel X) :
    boundedSurvival (observedSurvival G) := by
  rw [observed_eq]
  exact fun p t => ⟨(mixed_range _ p t).1.le,(mixed_range _ p t).2⟩

theorem onset_preserved {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) :
    observedSurvival G p t < 1 ↔ G.base.onset p < t := by
  rw [observed_eq]
  exact mixed_onsets (singletonLaw G) p t

theorem ghost_determinant {X : Type} [DecidableEq X] (G : GhostModel X)
    (p q : Pair X) (hp : G.recipient ∉ p.1) (hq : G.recipient ∈ q.1)
    (s t : ℝ) (hs : G.base.root ≤ s) (hst : s < t) (ht : t ≤ G.donorAge) :
    crossProduct (observedSurvival G) p q s t =
      G.base.native p G.base.root * G.inheritance *
        (G.base.ancestral s - G.base.ancestral t) ∧
    0 < crossProduct (observedSurvival G) p q s t := by
  have formula : crossProduct (observedSurvival G) p q s t =
      G.base.native p G.base.root * G.inheritance *
        (G.base.ancestral s - G.base.ancestral t) := by
    have ht' := hs.trans hst.le
    unfold GhostSurvival.crossProduct
    simp only [observedSurvival,hp,hq,ite_true,ite_false,ghostRoute,hst.le.trans ht,ht,
      G.base.factors p s hs,G.base.factors p t ht',G.base.factors q s hs,G.base.factors q t ht']
    ring
  refine ⟨formula,?_⟩
  rw [formula]
  exact mul_pos (mul_pos (G.base.native_range _ _).1 G.inheritance_pos)
    (sub_pos.mpr (G.base.ancestral_decreases hs (hs.trans hst.le) hst))

theorem recipient_by_conditional_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) (ht : G.base.root < t) (unadmixed : ∃ q : Pair X, G.recipient ∉ q.1) :
    (G.recipient ∈ p.1 ↔
      ∃ q, rootNormalized (observedSurvival G) G.base.root q t <
        rootNormalized (observedSurvival G) G.base.root p t) ∧
    (∃ q, rootNormalized (observedSurvival G) G.base.root q t = G.base.ancestral t) ∧
    ∀ q, G.base.ancestral t ≤ rootNormalized (observedSurvival G) G.base.root q t := by
  rw [observed_eq]
  let A := singletonLaw G
  obtain ⟨q,clean⟩ := unadmixed
  have eq := clean_ratio A q clean t ht
  refine ⟨⟨fun hit => ⟨q,lt_of_eq_of_lt eq ((mixed_normalized A p _ ht).2.mp hit)⟩,?_⟩,
    ⟨q,eq⟩,fun r => (mixed_normalized A r t ht).1⟩
  rintro ⟨r,h⟩
  exact (mixed_normalized A p t ht).2.mpr ((mixed_normalized A r t ht).1.trans_lt h)

lemma centered_single {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.val) (t : ℝ) (ht : G.base.root ≤ t) :
    profileRatio G q t = observedSurvival G q G.base.root +
      G.inheritance * transformed G.base (min t G.donorAge) := by
  have h := centered_profile (singletonLaw G) q hq t ht
  rw [profileRatio,observed_eq]
  exact sub_eq_iff_eq_add'.mp (by simpa [singletonLaw] using h)

theorem full_plateau {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) :
    StrictMonoOn (profileRatio G q) (Set.Icc G.base.root G.donorAge) ∧
      ∀ t ≥ G.donorAge, profileRatio G q t = profileRatio G q G.donorAge := by
  constructor
  · intro s hs t ht lt
    rw [centered_single G q hq s hs.1,centered_single G q hq t ht.1,
      min_eq_left hs.2,min_eq_left ht.2]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (axis_strict G.base hs.1 ht.1 lt)
      G.inheritance_pos) _
  · intro t ht
    rw [centered_single G q hq t (G.donor_old.le.trans ht),
      centered_single G q hq _ G.donor_old.le,min_eq_right ht,min_self]

theorem donor_age_ratio_plateau {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (_rootPair : G.base.onset q = G.base.root) :
    StrictMonoOn (profileRatio G q) (Set.Icc G.base.root G.donorAge) ∧
      ∀ t ≥ G.donorAge, profileRatio G q t = profileRatio G q G.donorAge := by
  exact full_plateau G q hq

theorem centered_inheritance {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1)
    (t : ℝ) (ht : G.base.root < t) (hghost : t ≤ G.donorAge) :
    (observedSurvival G q t - observedSurvival G q G.base.root * G.base.ancestral t) /
      (1 - G.base.ancestral t) = G.inheritance := by
  apply (div_eq_iff (sub_pos.mpr (ancestry_lt G.base t ht)).ne').mpr
  simp only [observedSurvival,hq,ite_true,ghostRoute,G.donor_old.le,hghost,
    G.base.factors q t ht.le]
  ring

theorem inheritance_from_pre_donor_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (rootPair : G.base.onset q = G.base.root)
    (t : ℝ) (ht : G.base.root < t) (hghost : t ≤ G.donorAge) :
    (observedSurvival G q t - G.base.ancestral t) / (1 - G.base.ancestral t) =
      G.inheritance := by
  have high : 1 ≤ G.base.native q G.base.root :=
    not_lt.mp fun v => (G.base.native_onset _ _ |>.mp v).ne rootPair
  have eq : observedSurvival G q G.base.root = 1 := by
    simp only [observedSurvival,hq,ite_true,ghostRoute,G.donor_old.le,
      le_antisymm (G.base.native_range _ _).2 high]
    ring
  simpa [eq] using centered_inheritance G q hq t ht hghost

theorem exact_identification {X : Type} [DecidableEq X] [Fintype X] (size : 3 ≤ Fintype.card X)
    (G H : GhostModel X) (hg : rootAttained G.base) (hh : rootAttained H.base)
    (same : observedSurvival G = observedSurvival H) :
    G.base.onset = H.base.onset ∧ G.base.root = H.base.root ∧
    G.recipient = H.recipient ∧ G.donorAge = H.donorAge ∧ G.inheritance = H.inheritance ∧
    G.base.native = H.base.native ∧
    ∀ t ≥ G.base.root, G.base.ancestral t = H.base.ancestral t := by
  rw [observed_eq,observed_eq] at same
  obtain ⟨onsets,root,recpt,mass,native,tail⟩ :=
    mixture_identifiable size (singletonLaw G) (singletonLaw H) hg hh same
  have x := congrFun mass G.donorAge
  simp [singletonLaw] at x
  split at x
  · rename_i h
    exact ⟨onsets,root,recpt,h,x,native,tail⟩
  exact (G.inheritance_pos.ne' x).elim

theorem pure_excluded {X : Type} [DecidableEq X] [Fintype X] (size : 3 ≤ Fintype.card X)
    (A : BasalMixture X) (M : PureRoot X) (root : rootAttained M) :
    mixedSurvival A ≠ M.native := by
  intro same
  obtain ⟨q,hq⟩ := root
  have start : M.root ≤ A.base.root := by
    by_contra! bad
    have early := (mixed_onsets A q M.root).mpr ((A.base.onset_le q).trans_lt bad)
    rw [same] at early
    exact (M.native_onset _ _ |>.mp early).ne hq
  obtain ⟨t,ht⟩ := exists_gt A.base.root
  have clean := clean_pair size A.recipient
  obtain ⟨hit,h⟩ := hit_pair _ clean
  obtain ⟨p,hp⟩ := clean
  have greater := lt_of_eq_of_lt (clean_ratio A p hp t ht) ((mixed_normalized A hit t ht).2.mp h)
  rw [same,rootNormalized,rootNormalized] at greater
  have det := (div_lt_div_iff₀ (M.native_range _ _).1 (M.native_range _ _).1).mp greater
  have zero := native_determinant_vanishes M p hit _ _ start (start.trans ht.le)
  unfold GhostSurvival.crossProduct at zero
  linarith

end GhostSurvivalProof
