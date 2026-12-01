module

public import NMCBalls.Productions

@[expose] public section

namespace NMCBalls

open GDLCount
open GDLCount.Tree

theorem trace_sound (s : SpeciesTree) (t : GDLCount.Tree) :
    ∀ (b : Assignment s.State t) (c : s.State) (k : ℕ) (tr : Trace s t k),
      validTrace s t b c k tr → decode s t c k tr ∈ sphere s t b c k := by
  induction t with
  | leaf x =>
      intro b c k tr h
      exact (sphere_leaf s x b c c k).mpr ⟨rfl, h.1, h.2⟩
  | fork l r il ir =>
      intro b c k tr h
      apply production_sound s l r b (decode s (.fork l r) c k tr) c k tr.1 h.1
      exact ⟨rfl, il b.2.1 _ _ _ h.2.1, ir b.2.2 _ _ _ h.2.2⟩

theorem trace_complete (s : SpeciesTree) (t : GDLCount.Tree) :
    ∀ (b a : Assignment s.State t) (c : s.State) (k : ℕ),
      a ∈ sphere s t b c k →
      ∃ tr : Trace s t k, validTrace s t b c k tr ∧ decode s t c k tr = a := by
  induction t with
  | leaf x =>
      intro b a c k ha
      have h := (sphere_leaf s x b a c k).mp ha
      exact ⟨PUnit.unit, ⟨h.2.1, h.2.2⟩, h.1.symm⟩
  | fork l r il ir =>
      intro b a c k ha
      obtain ⟨p, hp, hg⟩ := production_complete s l r b a c k ha
      obtain ⟨tl, htl, hdl⟩ := il b.2.1 a.2.1 p.leftCell p.leftCost hg.2.1
      obtain ⟨tr, htr, hdr⟩ := ir b.2.2 a.2.2 p.rightCell p.rightCost hg.2.2
      refine ⟨⟨p, tl, tr⟩, ⟨hp, htl, htr⟩, ?_⟩
      change (c, decode s l p.leftCell p.leftCost tl,
        decode s r p.rightCell p.rightCost tr) = a
      rw [hdl, hdr]
      exact Prod.ext hg.1.symm rfl

/-- Different valid production traces cannot emit the same mapping. -/
theorem trace_unique (s : SpeciesTree) (t : GDLCount.Tree) :
    ∀ (b : Assignment s.State t) (c : s.State) (k : ℕ) (tr ur : Trace s t k),
      validTrace s t b c k tr → validTrace s t b c k ur →
      decode s t c k tr = decode s t c k ur → tr = ur := by
  induction t with
  | leaf x =>
      intro b c k tr ur htr hur h
      exact Subsingleton.elim _ _
  | fork l r il ir =>
      intro b c k tr ur htr hur h
      rcases tr with ⟨p, tl, tr⟩
      rcases ur with ⟨q, ul, ur⟩
      have hp : generates s l r b c k p
          (decode s (.fork l r) c k ⟨p, tl, tr⟩) :=
        ⟨rfl, trace_sound s l _ _ _ _ htr.2.1,
          trace_sound s r _ _ _ _ htr.2.2⟩
      have hq : generates s l r b c k q
          (decode s (.fork l r) c k ⟨p, tl, tr⟩) := by
        rw [h]
        exact ⟨rfl, trace_sound s l _ _ _ _ hur.2.1,
          trace_sound s r _ _ _ _ hur.2.2⟩
      have hpq := generates_unique s l r b _ c k hp hq
      subst q
      have hleft := congrArg (fun a : Assignment s.State (.fork l r) => a.2.1) h
      have hright := congrArg (fun a : Assignment s.State (.fork l r) => a.2.2) h
      have ht := il b.2.1 p.leftCell p.leftCost tl ul htr.2.1 hur.2.1 hleft
      have hu := ir b.2.2 p.rightCell p.rightCost tr ur htr.2.2 hur.2.2 hright
      subst ul
      subst ur
      rfl

theorem sphere_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (c : s.State) (k : ℕ) :
    a ∈ sphere s t b c k ↔
      ∃! tr : Trace s t k,
        validTrace s t b c k tr ∧ decode s t c k tr = a := by
  constructor
  · intro ha
    obtain ⟨tr, hv, hd⟩ := trace_complete s t b a c k ha
    refine ⟨tr, ⟨hv, hd⟩, ?_⟩
    intro ur hu
    exact trace_unique s t b c k ur tr hu.1 hv (hu.2.trans hd.symm)
  · rintro ⟨tr, ⟨hv, hd⟩, _⟩
    rw [← hd]
    exact trace_sound s t b c k tr hv

/-- The entire ball has one and only one valid grammar trace per mapping. -/
theorem ball_iff_unique_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) (K : ℕ) :
    a ∈ ball s t b K ↔
      ∃! tr : BallTrace s t K,
        validBallTrace s t b K tr ∧ decodeBall s t b K tr = a := by
  classical
  constructor
  · intro ha
    have h := (Finset.mem_filter.mp ha).2
    let k : Fin (K + 1) := ⟨nmcDistance s t b a, by omega⟩
    have hs : a ∈ sphere s t b (root t b) k.val :=
      (mem_sphere _ _ _ _ _ _).mpr ⟨h.1, h.2.1, rfl⟩
    obtain ⟨tr, hv, hd⟩ := trace_complete s t b a (root t b) k.val hs
    refine ⟨⟨k, tr⟩, ⟨hv, hd⟩, ?_⟩
    rintro ⟨j, ur⟩ ⟨huv, hud⟩
    change validTrace s t b (root t b) j.val ur at huv
    change decode s t (root t b) j.val ur = a at hud
    have hmem := trace_sound s t b (root t b) j.val ur huv
    have hc := ((mem_sphere _ _ _ _ _ _).mp hmem).2.2
    rw [hud] at hc
    have hj : j = k := Fin.ext hc.symm
    subst j
    exact congrArg (fun z : Trace s t k.val => (⟨k, z⟩ : BallTrace s t K))
      (trace_unique s t b (root t b) k.val ur tr huv hv (hud.trans hd.symm))
  · rintro ⟨⟨k, tr⟩, ⟨hv, hd⟩, _⟩
    change validTrace s t b (root t b) k.val tr at hv
    change decode s t (root t b) k.val tr = a at hd
    have hs := trace_sound s t b (root t b) k.val tr hv
    rw [hd] at hs
    have h := (mem_sphere _ _ _ _ _ _).mp hs
    unfold ball
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, h.1, h.2.1, ?_⟩
    have hk := k.isLt
    omega

/-- Every retained child state is productive, rather than a dead boundary map. -/
theorem positive_iff_trace (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    0 < (histogramAt s t b c).coeff k ↔
      ∃ tr : Trace s t k, validTrace s t b c k tr := by
  rw [histogramAt_coeff, Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨tr, hv, _⟩ := trace_complete s t b a c k ha
    exact ⟨tr, hv⟩
  · rintro ⟨tr, hv⟩
    exact ⟨decode s t c k tr, trace_sound s t b c k tr hv⟩

end NMCBalls
