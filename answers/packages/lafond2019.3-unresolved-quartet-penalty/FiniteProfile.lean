module
public import RankReduction

@[expose] public section
namespace QuartetPenalty
open Finset

structure PairedBallot (X:Type*) where
  copies:ℕ
  first:X→ℤ
  second:X→ℤ
  first_strict:Function.Injective first
  second_strict:Function.Injective second

def PairedBallot.vote {X:Type*} (B:PairedBallot X) (p:ℚ) (x y:X) (u v:ℤ) :=
  (B.copies:ℚ)*(pairCost p (decide (B.first x<B.first y)) u v+
    pairCost p (decide (B.second x<B.second y)) u v)

def PairedBallot.margin {X:Type*} (B:PairedBallot X) (x y:X):ℤ :=
  B.copies*(sign B.first x y+sign B.second x y)

theorem profile_price {I X:Type*} [Fintype I] (P:I→PairedBallot X) (p:ℚ) (x y:X) (u v:ℤ):
    (∑i,(P i).vote p x y u v)=price (∑i,((P i).copies:ℚ)) p ((∑i,((P i).margin x y:ℚ))/2) u v := by
  have localPrice (i:I):(P i).vote p x y u v=
      price (P i).copies p (((P i).margin x y:ℚ)/2) u v:=by
    simp only [PairedBallot.vote,PairedBallot.margin,pairCost,comparison,record,price,sign]
    by_cases one:(P i).first x<(P i).first y <;> by_cases two:(P i).second x<(P i).second y <;>
      simp [one,two] <;> split_ifs <;> simp <;> ring
  simp only [localPrice,price]
  split_ifs <;> simp [sum_sub_distrib,sum_add_distrib,sum_div,mul_sum]

def pairGadget {N:ℕ} (e:Fin N×Fin N) (_ne:e.1≠e.2) (w:ℤ):PairedBallot (Fin N) :=
  let a:=if 0≤w then e.1 else e.2
  let b:=if 0≤w then e.2 else e.1
  {copies:=w.natAbs, first:=front Fin.val a b,second:=rear Fin.val a b,
   first_strict:=front_strict _ Fin.val_injective _ _,second_strict:=rear_strict _ Fin.val_injective _ _}

theorem pairGadget_margin {N:ℕ} (e:Fin N×Fin N) (he:e∈pairs N) (x y:Fin N) (h:x<y) (w:ℤ) :
    (pairGadget e (ne_of_lt (mem_filter.mp he).2) w).margin x y=
      if (x,y)=e then 2*w else 0 := by
  have inc:e.1<e.2:=(mem_filter.mp he).2
  have bad:¬(x=e.2 ∧ y=e.1):=by rintro ⟨rfl,rfl⟩;omega
  have posEq:(x=e.1 ∧ y=e.2) ↔ (x,y)=e:=by simp [Prod.ext_iff]
  by_cases pos:0≤w
  · simp [pairGadget,pos,PairedBallot.margin,gadget_margin _ Fin.val_injective _ _ _ _ inc.ne h.ne,bad,posEq,
      abs_of_nonneg pos]
    split_ifs <;> ring
  · simp [pairGadget,pos,PairedBallot.margin,gadget_margin _ Fin.val_injective _ _ _ _ inc.ne.symm h.ne,bad,posEq,
      abs_of_neg (lt_of_not_ge pos)]
    split_ifs <;> ring

/-- Every integral array on distinct oriented pairs is exactly the half-margin
of a polynomial number of repetitions of explicit strict two-ballot gadgets. -/
theorem whole_gadget_margin {N:ℕ} (w:Fin N×Fin N→ℤ) (x y:Fin N) (h:x<y) :
    (∑e:pairs N,(pairGadget e.val (ne_of_lt (mem_filter.mp e.property).2) (w e.val)).margin x y)=2*w (x,y) := by
  simp only [pairGadget_margin _ (Subtype.mem _) _ _ h]
  rw [Finset.sum_coe_sort (pairs N) (fun e=>if (x,y)=e then 2*w e else 0)]
  simp [show (x,y)∈pairs N from mem_filter.mpr ⟨mem_univ _,h⟩]

def baseSecond {N:ℕ} (s:ℕ) (x:Fin N):ℤ:=if x.val<s then x.val else -(x.val:ℤ)-1
theorem baseSecond_strict {N:ℕ} (s:ℕ):Function.Injective (@baseSecond N s):=by
  intro x y eq;unfold baseSecond at eq;split_ifs at eq <;> apply Fin.ext <;> omega

def basePair {N:ℕ} (s B:ℕ):PairedBallot (Fin N):=
  ⟨B,numeric,baseSecond s,(numeric_sorted _).injective,baseSecond_strict _⟩

theorem base_margin {N:ℕ} (s B:ℕ) (x y:Fin N) (h:x<y):
    (basePair s B).margin x y=if y.val<s then 2*(B:ℤ) else 0:=by
  have xy:x.val<y.val:=h
  have lt:=numeric_sorted _ h
  simp [basePair,PairedBallot.margin,sign,lt,baseSecond]
  split_ifs <;> omega

/-- The actual strict input before expanding clones. Slot-slot margins get B;
the prescribed signed correction is independently available for every pair. -/
def calibratedProfile {N:ℕ} (s B:ℕ) (w:Fin N×Fin N→ℤ):Option (pairs N)→PairedBallot (Fin N)
  | none => basePair s B
  | some e => pairGadget e.val (ne_of_lt (mem_filter.mp e.property).2) (w e.val)

theorem calibrated_margin {N:ℕ} (s B:ℕ) (w:Fin N×Fin N→ℤ) (x y:Fin N) (h:x<y):
    (∑i,(calibratedProfile s B w i).margin x y)=2*((if y.val<s then (B:ℤ) else 0)+w (x,y)):=by
  rw [Fintype.sum_option];simp only [calibratedProfile,base_margin _ _ _ _ h,whole_gadget_margin _ _ _ h]
  split_ifs <;> ring

/-- Within-type opposite refinements balance the two ballot comparisons. -/
def cloneCode {M:ℕ} (ord:ℤ) (c:Fin M) (reverse:Bool):ℤ := M*ord+(if reverse then -(c.val:ℤ) else c.val)

theorem clone_code_lt {M:ℕ} (a b:ℤ) (h:a<b) (i j:Fin M) (rev:Bool):
    cloneCode a i rev<cloneCode b j rev := by
  have hmul:=Int.mul_le_mul_of_nonneg_left (show a+1≤b by omega) (Int.natCast_nonneg M)
  cases rev <;> simp [cloneCode] <;> nlinarith only [hmul,i.isLt,j.isLt,Int.natCast_nonneg i.val,Int.natCast_nonneg j.val]

theorem clone_same_type {M:ℕ} (a:ℤ) (i j:Fin M) (ij:i<j):
    cloneCode a i false<cloneCode a j false ∧ cloneCode a j true<cloneCode a i true := by
  have less:(i.val:ℤ)<j.val:=by exact_mod_cast ij
  simp [cloneCode];constructor <;> omega

end QuartetPenalty
