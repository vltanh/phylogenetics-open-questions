module

public import LocusQuartets.KingmanCollapse

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman

open Root

/-- Append descendants whenever the mask contains one of their ancestors. -/
def spread (trigger added a : ℕ) :=
  if a &&& trigger = 0 then 0 else added

private theorem spread_union (i c a b : ℕ) :
    spread i c (a ||| b) = spread i c a ||| spread i c b := by
  by_cases ha : a &&& i = 0 <;> by_cases hb : b &&& i = 0 <;>
    simp [spread, Nat.and_or_distrib_right, Nat.or_eq_zero_iff, ha,hb]

private theorem mask_spread (i c a b : ℕ) :
    spread i c a &&& b = spread i (c &&& b) a := by
  unfold spread
  split <;> simp

@[simp] private theorem spread_zero (i a : ℕ) : spread i 0 a = 0 := by simp [spread]

/-- Bits 8 and 9 are the unmarked daughter sisters in duplicated blocks. -/
def doublesDesc (x y : Bool) (a : ℕ) :=
  (a &&& 255) ||| spread 2 (if x then 256 else 0) a ||| spread 8 (if y then 512 else 0) a

private theorem doubles_low (x y : Bool) (a : ℕ) :
    doublesDesc x y a &&& 255 = a &&& 255 := by
  cases x <;> cases y <;>
    simp [doublesDesc, Nat.and_or_distrib_right, mask_spread]

theorem doubles_descendants (x y : Bool) : Descendants doubles doubles (doublesDesc x y) := by
  have pres (a i : ℕ) (hi : 255 &&& i = i) : doublesDesc x y a &&& i = a &&& i := by
    rw [← hi, ← Nat.and_assoc, doubles_low, Nat.and_assoc]
  constructor
  · intro a b
    simp only [doublesDesc, spread_union, Nat.and_or_distrib_right]
    ac_rfl
  · intro a; rw [pres _ _ (by decide)]
  · intro a; rw [pres _ _ (by decide)]
  · intro a; rw [pres _ _ (by decide)]
  · intro a; rw [pres _ _ (by decide)]
  · intro a b
    rw [← doubles_support.hidden, doubles_low, doubles_low, doubles_support.hidden]

/-- The daughter carrying both x and y has separate copies of the two
species in bits 0 and 6. Bit 7 carries the third species when present. -/
def centralDesc (extra : Bool) (a : ℕ) :=
  (a &&& 63) ||| spread 1 (if extra then 192 else 64) a

def centralCopies : Pattern := ⟨3,68,8,16,central.hidden⟩

private theorem central_low (extra : Bool) (a i : ℕ) (hi : 63 &&& i = i) :
    centralDesc extra a &&& i = a &&& i := by
  have low : centralDesc extra a &&& 63 = a &&& 63 := by
    cases extra <;> simp [centralDesc, Nat.and_or_distrib_right, mask_spread]
  rw [← hi, ← Nat.and_assoc, low, Nat.and_assoc]

private theorem central_second (extra : Bool) (a : ℕ) :
    size (centralDesc extra a &&& 68) = size (a &&& 5) := by
  have hmask : centralDesc extra a &&& 68 = (a &&& 4) ||| spread 1 64 a := by
    cases extra <;> simp [centralDesc, Nat.and_or_distrib_right, mask_spread, Nat.and_assoc]
  have ha : a &&& 4 = (a.testBit 2).toNat * 4 := Nat.and_two_pow a 2
  have hb : a &&& 1 = (a.testBit 0).toNat * 1 := Nat.and_two_pow a 0
  rw [hmask, show 5 = (4 ||| 1 : ℕ) by decide, Nat.and_or_distrib_left, spread,ha,hb]
  cases a.testBit 2 <;> cases a.testBit 0 <;> decide

theorem central_descendants (extra : Bool) : Descendants central centralCopies (centralDesc extra) := by
  constructor
  · intro a b
    simp only [centralDesc, spread_union, Nat.and_or_distrib_right]
    ac_rfl
  · intro a; rw [central_low _ _ _ (by decide)]; rfl
  · exact central_second extra
  · intro a; rw [central_low _ _ _ (by decide)]; rfl
  · intro a; rw [central_low _ _ _ (by decide)]; rfl
  · intro a b
    simp only [centralCopies, central, central_low _ _ 1 (by decide),
      central_low _ _ 32 (by decide)]

end LocusQuartets.Kingman
