module
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset

def mean {I : Type*} [Fintype I] (f : I→ℝ) := (∑ i,f i)/(Fintype.card I : ℝ)

theorem mean_congr {I : Type*} [Fintype I] {f g : I→ℝ} (h : ∀i,f i=g i) : mean f=mean g := by
  rw [funext h]

theorem mean_mono {I : Type*} [Fintype I] {f g : I→ℝ} (h : ∀i,f i≤g i) : mean f≤mean g := by
  apply div_le_div_of_nonneg_right (sum_le_sum fun i _=>h i); positivity

theorem mean_const {I : Type*} [Fintype I] [Nonempty I] (a : ℝ) : mean (fun _ : I => a)=a := by
  simp [mean, Fintype.card_ne_zero]

theorem mean_sum {I J : Type*} [Fintype I] [Fintype J] (f : I→J→ℝ) :
    mean (fun i => ∑j,f i j)=∑j,mean (fun i=>f i j) := by unfold mean; rw [sum_comm,Finset.sum_div]

theorem mean_mul {I : Type*} [Fintype I] (c : ℝ) (f : I→ℝ) :
    mean (fun i=>c*f i)=c*mean f := by simp [mean,←Finset.mul_sum,mul_div_assoc]

theorem mean_add {I : Type*} [Fintype I] (f g : I→ℝ) :
    mean (fun i=>f i+g i)=mean f+mean g := by simp [mean,sum_add_distrib,add_div]

theorem mean_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I≃J) (f : J→ℝ) :
    mean (fun i=>f (e i))=mean f := by
  unfold mean
  rw [Fintype.card_congr e,Fintype.sum_equiv e _ f (fun _=>rfl)]

abbrev Signs (h : ℕ) := Finset (Fin h)

def spin {h : ℕ} (s : Signs h) (i : Fin h) : ℝ := if i∈s then 1 else -1
def maj (h : ℕ) (s : Signs h) : ℝ := if h≤2*s.card then 1 else -1
def alpha (h : ℕ) : ℝ := ((h-1).choose ((h-1)/2) : ℝ)/2^(h-1)

def flip {h : ℕ} (z : Signs h) : Signs h ≃ Signs h :=
  ⟨fun s=>symmDiff s z,fun s=>symmDiff s z,fun _=>symmDiff_symmDiff_cancel_right _ _,
    fun _=>symmDiff_symmDiff_cancel_right _ _⟩

theorem majority_correlation (h : ℕ) (i : Fin h) :
    mean (fun s : Signs h => maj h s*spin s i)=alpha h := by
  let U := (univ : Signs h).erase i
  have ni : i∉U := by simp [U]
  have size : U.card=h-1 := by simp [U]
  let f (s : Signs h) := maj h s*spin s i
  have dis : Disjoint U.powerset (U.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact ni ((mem_powerset.mp hs) (mem_insert_self ..))
  have inj : Set.InjOn (insert i) (↑U.powerset : Set (Signs h)) := by
    intro a ha b hb eq
    have na : i∉a := fun hi=>ni ((mem_powerset.mp ha) hi)
    have nb : i∉b := fun hi=>ni ((mem_powerset.mp hb) hi)
    simpa [na,nb] using congrArg (fun s : Signs h=>s.erase i) eq
  have both (s : Signs h) (hs : s∈U.powerset) :
      f s + f (insert i s) = if s.card=(h-1)/2 then 2 else 0 := by
    have notin : i∉s := fun hi=>ni ((mem_powerset.mp hs) hi)
    have pos := i.isLt
    simp only [f,maj,spin,notin,ite_false,card_insert_of_notMem notin,mem_insert_self,ite_true,
      mul_one,mul_neg_one]
    split_ifs <;> norm_num <;> omega
  have allS : (univ : Finset (Signs h))=(insert i U).powerset := by simp [U]
  have total : (∑ s : Signs h,f s)=2*((h-1).choose ((h-1)/2) : ℝ) := by
    rw [allS,powerset_insert,sum_union dis,sum_image inj,←sum_add_distrib]
    calc
      _ = ∑ s∈U.powerset,if s.card=(h-1)/2 then (2:ℝ) else 0 :=
        sum_congr rfl (fun s hs=>both s hs)
      _ = _ := by rw [←sum_filter,←powersetCard_eq_filter]; simp [size,mul_comm]
  have hpos : 0<h := Nat.zero_lt_of_lt i.isLt
  change (∑s : Signs h,f s)/(Fintype.card (Signs h) : ℝ)=_
  rw [total,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold alpha
  rw [show (2:ℝ)^h=2^(h-1)*2 by rw [←pow_succ]; congr 1; omega]
  ring

def linear {h : ℕ} (w : Fin h→ℝ) (s : Signs h) := ∑ i,w i*spin s i

set_option maxHeartbeats 800000 in
theorem majority_bound {h : ℕ} (w : Fin h→ℝ) :
    alpha h * ∑ i,|w i| ≤ mean (fun s=>|linear w s|) := by
  classical
  let z := univ.filter (fun i=>w i<0)
  let a (i : Fin h) := |w i|
  have align (s : Signs h) : linear w ((flip z) s)=linear a s := by
    unfold linear
    apply sum_congr rfl
    intro i _
    change w i*spin (symmDiff s z) i= |w i| * spin s i
    by_cases wt : w i<0
    · by_cases ss : i∈s <;> simp [spin,Finset.mem_symmDiff,z,ss,wt,abs_of_neg wt]
    · by_cases ss : i∈s <;> simp [spin,Finset.mem_symmDiff,z,ss,wt,abs_of_nonneg (le_of_not_gt wt)]
  have corr (s : Signs h) :
      (∑ i,a i*(maj h s*spin s i))=maj h s*linear a s := by
    unfold linear
    rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have bound (s : Signs h) : maj h s*linear a s ≤ |linear a s| := by
    unfold maj
    split <;> simp [le_abs_self,neg_le_abs]
  calc
    _ = ∑ i,a i*mean (fun s : Signs h=>maj h s*spin s i) := by
      simp only [majority_correlation,a,←sum_mul]; ring
    _ = mean (fun s : Signs h=>∑ i,a i*(maj h s*spin s i)) := by
      rw [mean_sum]
      apply sum_congr rfl; intro i _
      exact (mean_mul (a i) (fun s=>maj h s*spin s i)).symm
    _ ≤ mean (fun s=>|linear a s|) := mean_mono fun s=>(corr s).le.trans (bound s)
    _ = mean (fun s : Signs h => |linear w ((flip z) s)|) := mean_congr (fun s => congrArg abs (align s).symm)
    _ = _ := mean_equiv (flip z) (fun s=>|linear w s|)

end CompleteQuartets

namespace CompleteQuartets
open Finset
theorem mean_prod {I J : Type*} [Fintype I] [Fintype J] (f : I×J→ℝ) :
    mean f = mean (fun j=>mean fun i=>f (i,j)) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div,Finset.sum_comm]
  ring
theorem mean_comm {I J : Type*} [Fintype I] [Fintype J] (f : I→J→ℝ) :
    mean (fun i=>mean fun j=>f i j)=mean (fun j=>mean fun i=>f i j) := by
  unfold mean
  rw [←sum_div,←sum_div,Finset.sum_comm]
  ring
theorem mean_abs {I : Type*} [Fintype I] (f : I→ℝ) : |mean f|≤mean (fun i=>|f i|) := by
  unfold mean
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤Fintype.card I by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)
end CompleteQuartets
