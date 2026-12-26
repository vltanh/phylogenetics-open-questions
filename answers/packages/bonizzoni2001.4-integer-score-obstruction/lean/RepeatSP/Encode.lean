module
public import RepeatSP.Copies
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {T : Tags} {w : Word}

lemma stridePos (T : Tags) (w : Word) : 0 < stride T w := by
  unfold stride span slab
  have := T.pos
  omega

lemma localRead (T : Tags) (w : Word) (j z : ℕ)
    (lo : j * stride T w ≤ z) (hi : z < j * stride T w + stride T w) :
    (coded T w).letter z = tagLetter T w j (z - j * stride T w) := by
  have eq : z / stride T w = j := by
    apply Nat.div_eq_of_lt_le lo
    rwa [Nat.succ_mul]
  have rem := Nat.mod_add_div z (stride T w)
  rw [eq,mul_comm] at rem
  simp only [coded,eq,show z % stride T w = z - j * stride T w by omega]

lemma runInfo (T : Tags) (w : Word) (small : w.len ≤ T.q)
    (letters : ∀ z, z < w.len → w.letter z ≠ 1)
    (z : ℕ) (hlt : z < (coded T w).len) (live : (coded T w).letter z ≠ 1) :
    ∃ a b, a ≤ z ∧ z < b ∧
    (∀ y, a ≤ y → y < b → (coded T w).letter y ≠ 1) ∧
    (∀ y, b ≤ y → y < b + slab T → (coded T w).letter y = 1) ∧
    (b ≤ a + T.q ∨ ∃ j, j ≤ T.copies ∧ a = j * stride T w + slab T) := by
  let j := z / stride T w
  let base := j * stride T w
  have lo : base ≤ z := Nat.div_mul_le_self _ _
  have hi : z < base + stride T w := by
    have e := (Nat.div_lt_iff_lt_mul (stridePos T w)).mp
      (show z / stride T w < j + 1 from Nat.lt_succ_self _)
    rwa [Nat.succ_mul] at e
  have spanEq : stride T w = span T + w.len := rfl
  have last : span T = stop T + slab T := rfl
  have long : stop T = slab T + T.len * slab T := rfl
  have tag : j ≤ T.copies := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (stridePos T w)).mpr
    rw [Nat.succ_mul]
    change z < T.copies * stride T w + span T at hlt
    omega
  rw [localRead T w j z lo hi] at live
  unfold tagLetter at live
  split at live
  · contradiction
  split at live
  · refine ⟨base + slab T,base + stop T,by unfold base at *;omega,by unfold base at *;omega,
      ?_,?_,Or.inr ⟨j,tag,rfl⟩⟩
    · intro y u v
      rw [localRead T w j y (by change base ≤ y;omega) (by change y < base + _;omega)]
      change tagLetter T w j (y-base) ≠ 1
      rw [tagLetter,ite_eq_right (by omega),ite_eq_left (by omega)]
      have := T.symbols j ((y-base-slab T)/slab T)
      omega
    intro y u v
    rw [localRead T w j y (by change base ≤ y;omega) (by change y < base + _;omega)]
    change tagLetter T w j (y-base) = 1
    rw [tagLetter,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  split at live
  · contradiction
  refine ⟨base+span T,base+stride T w,by unfold base at *;omega,hi,?_,?_,Or.inl (by omega)⟩
  · intro y u v
    rw [localRead T w j y (by change base ≤ y;omega) v]
    change tagLetter T w j (y-base) ≠ 1
    rw [tagLetter,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact letters _ (by omega)
  intro y u v
  have next : (j+1)*stride T w = base + stride T w := Nat.succ_mul _ _
  rw [localRead T w (j+1) y (by omega) (by omega),next,tagLetter,ite_eq_left (by omega)]

def encoding (T : Tags) (w : Word) (small : w.len ≤ T.q)
    (letters : ∀ z, z < w.len → w.letter z ≠ 1) : Packed T w (coded T w) := by
  have eq : stride T w = span T + w.len := rfl
  have last : span T = stop T + slab T := rfl
  have long : stop T = slab T + T.len * slab T := rfl
  refine ⟨fun j => j * stride T w,zero_mul _,rfl,?_,?_,?_,?_,?_,runInfo T w small letters⟩
  · intro j _
    rw [Nat.succ_mul,eq]
    omega
  · intro j _ z a b
    rw [localRead T w j z a (by omega),tagLetter,ite_eq_left (by omega)]
  · intro j _ z a b
    rw [localRead T w j z (by omega) (by omega),tagLetter,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
  · intro j _ b hb z a c
    have bound := Nat.mul_le_mul_right (slab T) (show b+1 ≤ T.len from hb)
    rw [Nat.succ_mul] at bound
    rw [localRead T w j z (by omega) (by omega),tagLetter,ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact congrArg (T.bit j) (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega))
  intro j _ z hz
  rw [localRead T w j _ (by omega) (by omega),tagLetter,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [show j * stride T w + span T + z - j * stride T w - span T = z by omega]
  simp [erase,letters z hz]

theorem amplify {I : Type} [Fintype I] (d : Cost) (metric : GuardMetric d)
    (T : Tags) (w : I → Word) (small : ∀ i, (w i).len ≤ T.q)
    (letters : ∀ i z, z < (w i).len → (w i).letter z ≠ 1) (x : I)
    (n : ℕ) (A : ∀ i, Row (w i) n) (opt : floorCost d w (total d A))
    (q : 2 * total d A ≤ T.q) :
    floorCost d (fun i => coded T (w i)) (T.copies * total d A) ∧
      ∃ (m : ℕ) (B : ∀ i, Row (coded T (w i)) m), total d B = T.copies * total d A := by
  let P := fun i => encoding T (w i) (small i) (letters i)
  exact ⟨repeatLower d metric P x _ opt q, repeatUpper d metric.zero P x A⟩

end RepeatSP
