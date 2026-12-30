module
public import SlotMenus
public import CloneAverages

@[expose] public section
namespace QuartetPenalty
open Finset

def flag (n:ℕ) (x:Fin n) (j:ℕ) : ℤ := if j%n=x.val then 0 else 1

def floorMenu (n:ℕ) (x:Fin n) (F p:ℚ) :=
  tiedMenu (n*n) F p (adjust (flag n x)) 0-(flag n x 0:ℚ)

def price (F p d:ℚ) (x y:ℤ) := if x<y then F-d else if y<x then F+d else 2*p*F

theorem price_bounds (F p d:ℚ) (hF:0≤F) (hp:0≤p) (hP:p≤1) (hd:|d|≤F) (x y:ℤ) :
    0≤price F p d x y ∧ price F p d x y≤2*F := by
  rw [abs_le] at hd
  unfold price; split_ifs <;> constructor <;> nlinarith [mul_nonneg hp hF,mul_nonneg (sub_nonneg.mpr hP) hF]

def slotCost {n:ℕ} (F p:ℚ) (anchor:Fin (n*n)→ℤ) (x:Fin n) (v:ℤ) :=
  ∑i:Fin (n*n),price F p (adjust (flag n x) i.val) v (anchor i)

private theorem finite_sum {M:Type*} [AddCommMonoid M] (s:ℕ) (f:ℕ→M) :
    (∑i:Fin s,f i.val)=∑i∈range s,f i := Fin.sum_univ_eq_sum_range f s

theorem attached_cost {n:ℕ} (F p:ℚ) (anchor:Fin (n*n)→ℤ) (sorted:StrictMono anchor)
    (x:Fin n) (j:Fin (n*n)) :
    slotCost F p anchor x (anchor j)=floorMenu n x F p+flag n x j.val := by
  have pos (i:Fin (n*n)) : price F p (adjust (flag n x) i.val) (anchor j) (anchor i) =
      slotTerm F p (adjust (flag n x)) j.val i.val := by
    rcases lt_trichotomy i j with l|eq|g
    · simp [slotTerm,price,not_lt_of_gt (sorted l),sorted l,show i.val<j.val from l]
    · subst j;simp [price,slotTerm]
    · simp [slotTerm,price,sorted g,show ¬i.val<j.val by omega,show i.val≠j.val by omega]
  unfold slotCost; simp only [pos];rw [finite_sum]
  exact calibrated_menu _ F p (flag n x) j.val j.isLt

private theorem classify_gap {s:ℕ} (anchor:Fin s→ℤ) (sorted:StrictMono anchor) (v:ℤ)
    (free:∀j, v≠anchor j) : ∃k≤s,∀j:Fin s,anchor j<v ↔ j.val<k := by
  let U:=univ.filter (fun j:Fin s=>v<anchor j)
  by_cases empty:U.Nonempty
  · let a:=U.min' empty
    have av:(v<anchor a):=(mem_filter.mp (min'_mem U empty)).2
    refine ⟨a.val,a.isLt.le,fun j=>?_⟩
    constructor
    · intro low; by_contra! high
      exact (not_lt_of_ge (av.le.trans (sorted.monotone (show a≤j from high)))) low
    · intro l; by_contra! h
      have vj:v<anchor j:=lt_of_le_of_ne h (free j)
      have aj:=min'_le U j (mem_filter.mpr ⟨mem_univ _,vj⟩)
      exact (not_lt_of_ge aj) l
  · refine ⟨s,le_rfl,fun j=>iff_of_true ?_ j.isLt⟩
    have nv:¬v<anchor j:=fun hj=>empty ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt nv) (free j).symm

theorem free_cost {n:ℕ} (F p:ℚ) (anchor:Fin (n*n)→ℤ) (sorted:StrictMono anchor)
    (x:Fin n) (v:ℤ) (free:∀j,v≠anchor j) :
    ∃k≤n*n,slotCost F p anchor x v=freeMenu (n*n) F (adjust (flag n x)) k := by
  obtain ⟨k,sz,localOrder⟩:=classify_gap anchor sorted v free
  refine ⟨k,sz,?_⟩
  unfold slotCost freeMenu
  rw [←finite_sum]
  apply sum_congr rfl;intro j _
  by_cases test:j.val<k
  · have low := (localOrder j).mpr test
    simp [price,low,not_lt_of_gt low,test]
  · have low:¬anchor j<v:=fun hh=>test ((localOrder j).mp hh)
    have high:v<anchor j:=lt_of_le_of_ne (le_of_not_gt low) (free j)
    simp [price,high,test]

theorem menu_lower {n:ℕ} (F p:ℚ) (room:(n*n:ℕ)+1 ≤ F-2*p*F)
    (anchor:Fin (n*n)→ℤ) (sorted:StrictMono anchor) (x:Fin n) (v:ℤ) :
    floorMenu n x F p ≤ slotCost F p anchor x v ∧
    ((¬∃j:Fin (n*n),v=anchor j ∧ j.val%n=x.val) →
       floorMenu n x F p+1 ≤ slotCost F p anchor x v) := by
  have flags (j:ℕ) : flag n x j=0 ∨ flag n x j=1 := by unfold flag;split <;> simp
  have nonneg (j:ℕ) : (0:ℚ)≤flag n x j := by rcases flags j with h|h <;> simp [h]
  by_cases attached:∃j,v=anchor j
  · obtain ⟨j,rfl⟩:=attached
    rw [attached_cost F p _ sorted]
    constructor
    · linarith [nonneg j.val]
    · intro no
      have owners : j.val%n≠x.val := fun eq=>no ⟨j,rfl,eq⟩
      simp [flag,owners]
  · have vacant : ∀ j,v≠anchor j := by simpa using attached
    obtain ⟨k,ks,atgap⟩:=free_cost F p anchor sorted x v vacant
    have delta (j:ℕ) (hj:j<n*n) :
        -((n*n:ℕ):ℚ)≤adjust (flag n x) j ∧ (adjust (flag n x) j:ℚ)≤(n*n:ℕ) := by
      have al:=abs_le.mp (adjust_bound (flag n x) flags j)
      exact_mod_cast (show -((n*n:ℕ):ℤ)≤adjust (flag n x) j ∧ adjust (flag n x) j≤(n*n:ℕ) by omega)
    have goodTie (j:ℕ) (hj:j<n*n) :
        floorMenu n x F p≤tiedMenu (n*n) F p (adjust (flag n x)) j := by
      rw [calibrated_menu _ _ _ _ _ hj];unfold floorMenu;linarith [nonneg j]
    have gap : floorMenu n x F p+1≤slotCost F p anchor x v := by
      rw [atgap];by_cases next:k<n*n
      · have eq:=free_next _ F p (adjust (flag n x)) _ next
        have le:=goodTie _ next
        linarith only [eq,le,(delta _ next).2,room]
      · have last:k=n*n:=by omega
        have nn : 0<n*n:=Nat.mul_pos (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt x.isLt)
        let j:=n*n-1
        have jn:j+1=n*n:=by dsimp[j];omega
        have jl:j<n*n:=by omega
        have eq:=free_last j F p (adjust (flag n x))
        rw [jn,←last] at eq
        rw [last] at eq ⊢
        linarith only [eq,goodTie _ jl,(delta _ jl).1,room]
    exact ⟨by linarith only [gap],fun _=>gap⟩

def pairs (n:ℕ) := (univ : Finset (Fin n×Fin n)).filter (fun z=>z.1<z.2)

def anchorPrice (m:ℕ) (F p d:ℚ) (a:Fin m→ℤ) := ∑z∈pairs m,price F p d (a z.1) (a z.2)

def anchorBase (m:ℕ) (F d:ℚ) := (pairs m).card*(F-d)

theorem anchor_sorted (m:ℕ) (F p d:ℚ) (a:Fin m→ℤ) (sorted:StrictMono a) :
    anchorPrice m F p d a=anchorBase m F d := by
  unfold anchorPrice anchorBase
  rw [sum_congr (g:=fun _=>F-d) rfl]
  · simp;ring
  · intro z hz;simp [price,sorted (mem_filter.mp hz).2]

theorem anchor_wrong (m:ℕ) (F p d:ℚ) (a:Fin m→ℤ) (notSorted:¬StrictMono a)
    (rev:1≤2*d) (tie:1≤2*p*F-(F-d)) : anchorBase m F d + 1≤anchorPrice m F p d a := by
  have pair : ∃i j:Fin m,i<j ∧ a j≤a i := by
    by_contra! h; exact notSorted (fun _ _ hij=>lt_of_not_ge (fun rev=>by have := h _ _ hij;omega))
  obtain ⟨i,j,ij,aj⟩:=pair
  have hin:(i,j)∈pairs m:=mem_filter.mpr ⟨mem_univ _,ij⟩
  let extra (z:Fin m×Fin m):=price F p d (a z.1) (a z.2)-(F-d)
  have positive (z:Fin m×Fin m):0≤extra z := by
    unfold extra price;split_ifs <;> linarith only [rev,tie]
  have high : 1≤extra (i,j) := by
    unfold extra price;simp only [not_lt_of_ge aj,ite_false];split_ifs <;> linarith only [rev,tie]
  have sumBig := high.trans (single_le_sum (f:=extra) (fun z _=>positive z) hin)
  unfold anchorBase anchorPrice
  simp [extra,sum_sub_distrib] at sumBig
  linarith


end QuartetPenalty
