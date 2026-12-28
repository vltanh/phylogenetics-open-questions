module
public import RankBase

@[expose] public section
namespace QuartetPenalty
open Finset

def avg {I:Type*} [Fintype I] (f:I→ℚ) := (∑i,f i)/(Fintype.card I:ℚ)

theorem avg_eqv {I J:Type*} [Fintype I] [Fintype J] (e:I≃J) (f:J→ℚ) :
    avg (fun i=>f (e i))=avg f := by
  unfold avg;rw [Fintype.card_congr e,Fintype.sum_equiv e _ f (fun _=>rfl)]

theorem avg_prod {I J:Type*} [Fintype I] [Fintype J] (f:I×J→ℚ) :
    avg f=avg (fun i=>avg (fun j=>f (i,j))) := by
  unfold avg;rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div];ring

theorem avg_const {I:Type*} [Fintype I] [Nonempty I] (c:ℚ) : avg (fun _:I=>c)=c := by
  simp [avg,Fintype.card_ne_zero]

theorem avg_sum {I J:Type*} [Fintype I] [Fintype J] (f:I→J→ℚ) :
    avg (fun i=>∑j,f i j)=∑j,avg (fun i=>f i j) := by
  unfold avg;rw [sum_comm,Finset.sum_div]

theorem avg_add {I:Type*} [Fintype I] (f g:I→ℚ) :
    avg (fun i=>f i+g i)=avg f+avg g := by simp [avg,sum_add_distrib,add_div]

theorem avg_mul {I:Type*} [Fintype I] (c:ℚ) (f:I→ℚ) :
    avg (fun i=>c*f i)=c*avg f := by simp [avg,←mul_sum,mul_div_assoc]

theorem avg_eval {S C:Type*} [Fintype S] [DecidableEq S] [Fintype C] [Nonempty C]
    (i:S) (g:C→ℚ) : avg (fun f:S→C=>g (f i))=avg g := by
  let e:=Equiv.funSplitAt i C
  calc
    _=avg (fun z:C×({j:S // j≠i}→C)=>g z.1) := avg_eqv e _
    _=_ := by rw [avg_prod];simp only [avg_const]

theorem avg_eval_two {S C:Type*} [Fintype S] [DecidableEq S] [Fintype C] [Nonempty C]
    (i j:S) (ne:i≠j) (g:C→C→ℚ) :
    avg (fun f:S→C=>g (f i) (f j))=avg (fun x=>avg (g x)) := by
  let e:=Equiv.funSplitAt i C
  let j' : {z:S // z≠i}:=⟨j,ne.symm⟩
  calc
    _=avg (fun z:C×({j:S // j≠i}→C)=>g z.1 (z.2 j')) := avg_eqv e _
    _=_ := by rw [avg_prod];simp only [avg_eval]

theorem below_avg {I:Type*} [Fintype I] [Nonempty I] (f:I→ℚ) : ∃i,f i≤avg f := by
  obtain ⟨i,_,low⟩:=univ.exists_min_image f univ_nonempty
  refine ⟨i,?_⟩
  rw [←avg_const (I:=I) (f i)]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x hx=>low x hx)) (Nat.cast_nonneg _)

/-- Unary terms concern the clones of a single slot. Binary terms concern
distinct slots. Sampling one representative per slot preserves their mean
total after the respective clone multiplicities are restored. -/
theorem lump_clones {S C:Type*} [Fintype S] [DecidableEq S] [Fintype C] [Nonempty C]
    (edges:Finset (S×S)) (diff:∀e∈edges,e.1≠e.2) (unary:S→C→ℚ) (binary:S→S→C→C→ℚ) :
    ∃f:S→C, (Fintype.card C:ℚ)*(∑i,unary i (f i))+
      (Fintype.card C:ℚ)^2*(∑e∈edges,binary e.1 e.2 (f e.1) (f e.2)) ≤
      (∑i,∑a,unary i a) + ∑e∈edges,∑a,∑b,binary e.1 e.2 a b := by
  let m:ℚ:=Fintype.card C
  let F (f:S→C):=m*(∑i,unary i (f i))+m^2*(∑e:edges,binary e.val.1 e.val.2 (f e.val.1) (f e.val.2))
  obtain ⟨f,low⟩:=below_avg F
  have nz : m≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq : avg F= (∑i,∑a,unary i a) + ∑e∈edges,∑a,∑b,binary e.1 e.2 a b := by
    unfold F
    rw [avg_add,avg_mul,avg_mul,avg_sum,avg_sum]
    simp only [avg_eval,avg_eval_two _ _ (diff _ (Subtype.mem _))]
    unfold avg
    rw [mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl;intro i _;change m*((∑a,unary i a)/m)=_;field_simp
    · rw [←Finset.sum_coe_sort edges (fun e=>∑a,∑b,binary e.1 e.2 a b)]
      apply sum_congr rfl;intro e _
      change m^2*((∑x,(∑y,binary e.val.1 e.val.2 x y)/m)/m) = _
      rw [←sum_div];field_simp
  refine ⟨f,?_⟩
  rw [eq] at low
  rw [←Finset.sum_coe_sort edges (fun e=>binary e.1 e.2 (f e.1) (f e.2))]
  exact low

end QuartetPenalty
