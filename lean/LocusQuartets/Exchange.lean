module

public import LocusQuartets.RootBirthSymmetry

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open Root Kingman

/-- Interchanging z and w preserves the split xy and exchanges its rivals. -/
def flipZW : Split → Split
  | .xy => .xy
  | .xz => .xw
  | .xw => .xz

theorem flipZW_involutive (s : Split) : flipZW (flipZW s) = s := by
  cases s <;> rfl

/-- The order z,w,y,x is a cycle, the exchange of the first two positions,
and another cycle. Applying this order twice gives y,x,w,z. -/
private def turn (p : Pattern) : Pattern := cycle (Birth.exchange (cycle p))

private theorem turn_score (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score (turn p) agg (flipZW s) t e w = score p agg s t e w := by
  rw [turn,show flipZW s = cycleSplit (Birth.rival (cycleSplit s)) by cases s <;> rfl,
    cycle_score,Birth.exchange_score,cycle_score]

private def swapBoth (p : Pattern) : Pattern := ⟨p.y,p.x,p.w,p.z,p.hidden⟩

private theorem swapBoth_score (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score (swapBoth p) agg s t e w = score p agg s t e w := by
  have h := turn_score (turn p) agg (flipZW s) t e w
  rw [flipZW_involutive,turn_score] at h
  exact h

private def swapZW (p : Pattern) : Pattern := ⟨p.x,p.y,p.w,p.z,p.hidden⟩

private theorem swapZW_score (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score (swapZW p) agg (flipZW s) t e w = score p agg s t e w := by
  change score (Birth.exchange (swapBoth p)) agg (flipZW s) t e w = _
  rw [show flipZW s = Birth.rival s by cases s <;> rfl,Birth.exchange_score,swapBoth_score]

private theorem flip_law {σ : Equiv.Perm ℕ} {p : Pattern} {m : ℕ}
    (h : Transports σ p (swapZW p)) (hm : 0 < m) (he : permute σ m = m)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    rootTest p m agg (flipZW a) (flipZW b) f = rootTest p m agg a b f := by
  rw [rootTest_relabel h m hm,he]
  simp only [rootTest,swapZW_score]

/-- A hidden conflict is tested by intersecting a lineage set with a bit mask. -/
private theorem hit (σ : Equiv.Perm ℕ) (i j : ℕ) (h : permute σ i = j) (m : ℕ) :
    (permute σ m &&& j != 0) = (m &&& i != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [← h,← permute_and]
  simpa only [bne_iff_ne,permute_zero] using
    not_congr ((permute_injective σ).eq_iff (a := m &&& i) (b := 0))

private theorem doubles_ZW : Transports (Equiv.swap 4 5) doubles (swapZW doubles) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro a b
  simp only [swapZW,doubles,hit (Equiv.swap 4 5) 2 2 (by decide +kernel),
    hit (Equiv.swap 4 5) 8 8 (by decide +kernel),hit (Equiv.swap 4 5) 64 64 (by decide +kernel),
    hit (Equiv.swap 4 5) 128 128 (by decide +kernel)]

private theorem central_ZW : Transports (Equiv.swap 3 4) central (swapZW central) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro a b
  simp only [swapZW,central,hit (Equiv.swap 3 4) 1 1 (by decide +kernel),
    hit (Equiv.swap 3 4) 32 32 (by decide +kernel)]

/-- Swap the affected mothers, their daughters, the ordinary species and
the unmarked sister mothers. Each hidden conflict travels with its block. -/
private def exchangeBlocks : Equiv.Perm ℕ :=
  ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans ((Equiv.swap 4 5).trans (Equiv.swap 6 7))

private theorem doubles_blocks : Transports exchangeBlocks doubles (swapBoth doubles) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro a b
  simp only [swapBoth,doubles,hit exchangeBlocks 8 2 (by decide +kernel),
    hit exchangeBlocks 2 8 (by decide +kernel),hit exchangeBlocks 128 64 (by decide +kernel),
    hit exchangeBlocks 64 128 (by decide +kernel),Bool.or_comm]

/-- Exchanging the unaffected species in a distinct-block history
preserves the law of every contrast. -/
theorem doubles_flip (agg i j : Bool) (a b : Root.Split) (f : ℝ → ℝ) :
    rootTest Root.doubles (Root.mask i j) agg (flipZW a) (flipZW b) f =
      rootTest Root.doubles (Root.mask i j) agg a b f := by
  apply flip_law doubles_ZW
  · cases i <;> cases j <;> decide
  · cases i <;> cases j <;> decide +kernel

/-- The order of the two duplicated blocks does not affect the law. -/
theorem doubles_comm (agg i j : Bool) (a b : Root.Split) (f : ℝ → ℝ) :
    rootTest Root.doubles (Root.mask i j) agg a b f =
      rootTest Root.doubles (Root.mask j i) agg a b f := by
  have hm : 0 < mask i j := by cases i <;> cases j <;> decide
  have he : permute exchangeBlocks (mask i j) = mask j i := by
    cases i <;> cases j <;> decide +kernel
  rw [rootTest_relabel doubles_blocks _ hm,he]
  simp only [rootTest,swapBoth_score]

/-- The ordinary species have the same symmetry after a common birth. -/
theorem central_flip (agg i : Bool) (a b : Root.Split) (f : ℝ → ℝ) :
    rootTest Root.central (Root.centralMask i) agg (flipZW a) (flipZW b) f =
      rootTest Root.central (Root.centralMask i) agg a b f := by
  apply flip_law central_ZW
  · cases i <;> decide
  · cases i <;> decide +kernel

end LocusQuartets
