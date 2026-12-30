module

public import Bicomb.RootInsert

@[expose] public noncomputable section

namespace Bicomb

theorem productRate_pos {s c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    0 < productRate s c := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have : 0 < (s:ℝ)+2*c-1 := by linarith
  unfold productRate
  positivity

theorem productRate_one (s : ℕ) : productRate s 1 = 1 := by
  rw [productRate,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  push_cast
  field_simp
  ring

theorem productRate_leaf {c : ℕ} (hc : 0 < c) :
    productWeight 0 (c-1) = productRate 1 c := by
  rw [productWeight, productRate, show 0+(c-1)+2 = 1+c by omega,Nat.cast_sub hc]
  push_cast
  norm_num
  ring

theorem product_identity (i j c : ℝ) :
    (2*i-1)*(i+c)*j + (2*j-1)*i*(j+c) + (i+j)*c = 2*(i+j+2*c-1)*i*j := by
  ring

theorem product_inserted (i j c : ℕ) (hc : 0 < c) :
    inserted productWeight i j c = productRate (i+j+2) c * productWeight i j := by
  rw [inserted,productWeight,productWeight,productWeight,productRate,productWeight,
    show i+c+j+2 = i+j+2+c by omega, show i+(j+c)+2 = i+j+2+c by omega,
    show c-1+(i+j+1)+2 = i+j+2+c by omega]
  simp only [Nat.cast_sub hc,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

def productArray : RootArray where
  w := productWeight
  base := by norm_num [productWeight,Nat.factorial]
  nonneg := by intro i j; unfold productWeight; positivity
  symm := by intro i j; rw [productWeight,productWeight,add_comm i j]; ring
  down := by
    intro i j
    have e := product_inserted i j 1 (by decide)
    rw [productRate_one,one_mul] at e
    exact e.symm

def uniformArray : RootArray where
  w := uniformWeight
  base := by norm_num [uniformWeight,oddProd]
  nonneg := by intro i j; exact (one_div_pos.mpr (oddProd_pos _)).le
  symm := by intro i j; rw [uniformWeight,uniformWeight,add_comm i j]
  down := by
    intro i j
    simp only [uniformWeight,show i+1+j = i+j+1 by omega,
      show i+(j+1) = i+j+1 by omega,Nat.zero_add,oddProd_succ (i+j+1)]
    have h := oddProd_pos (i+j+1)
    push_cast
    field_simp
    ring

theorem product_array_pos (i j : ℕ) : 0 < productArray.w i j := by
  change 0 < productWeight i j
  unfold productWeight
  positivity

theorem uniform_array_pos (i j : ℕ) : 0 < uniformArray.w i j :=
  one_div_pos.mpr (oddProd_pos _)

theorem product_four : productArray.w 1 1 = 1/12 := by
  norm_num [productArray,productWeight,Nat.factorial]

theorem uniform_four : uniformArray.w 1 1 = 1/15 := by
  norm_num [uniformArray,uniformWeight,oddProd,Finset.prod_range_succ]

end Bicomb
