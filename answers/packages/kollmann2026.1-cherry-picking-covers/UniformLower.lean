import DegreeBounds

namespace CherryPickingCovers
open Finset

/-- All nontrivial induced subtrees, as in the ordinary covering problem. -/
def demands (D : Taxa) := D.powerset.filter fun A=>2≤A.card

structure Complete (H : Hierarchy) (D : Taxa) (k : ℕ) (s : Fin k → List Step) : Prop where
  valid : ∀ i,Valid H D (s i)
  reduces : ∀ A∈demands D,∃ i,(run H (s i) A).card=1

theorem pair_total {H D k s} (S:Complete H D k s) {v} (vm:v∈D) :
    D.card-1≤∑ i,(neighbors (s i) v).card := by
  have cover : D.erase v⊆univ.biUnion (fun i=>neighbors (s i) v) := by
    intro u um
    have ne: v≠u := (mem_erase.mp um).1.symm
    have sub:{v,u}⊆D := insert_subset vm (singleton_subset_iff.mpr (mem_erase.mp um).2)
    have two:({v,u}:Taxa).card=2 := by simp [ne]
    obtain ⟨i,one⟩:=S.reduces _ (mem_filter.mpr ⟨mem_powerset.mpr sub,two.ge⟩)
    have t:=(reduces_iff (S.valid i) _ (by simp) sub).mp one
    apply mem_biUnion.mpr;refine ⟨i,mem_univ i,connects_pair (S.valid i) ne ?_⟩;omega
  exact card_erase_of_mem vm ▸ (card_le_card cover).trans card_biUnion_le

theorem triple_total {H D k s} (S:Complete H D k s) :
    D.card.choose 3 ≤∑ i,∑ v∈D,(neighbors (s i) v).card.choose 2 := by
  have inc : D.powersetCard 3⊆univ.biUnion fun i=>wedges (s i) D := by
    intro A a
    obtain ⟨sub,three⟩:=mem_powersetCard.mp a
    have ne:=card_pos.mp (show 0<A.card by omega)
    obtain ⟨i,one⟩:=S.reduces _ (mem_filter.mpr ⟨mem_powerset.mpr sub,by omega⟩)
    have t:=(reduces_iff (S.valid i) _ ne sub).mp one
    obtain ⟨v,vm,cover⟩:=connects_triple (S.valid i) A three (by omega)
    refine mem_biUnion.mpr ⟨i,mem_univ i,mem_biUnion.mpr ⟨v,sub vm,mem_image.mpr ⟨A.erase v,
      mem_powersetCard.mpr ⟨cover,by rw [card_erase_of_mem vm,three]⟩,insert_erase vm⟩⟩⟩
  rw [←card_powersetCard]
  exact (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum fun i _=>wedge_count _ _))

private theorem choose2_rat (d : ℕ) :
    2*(d.choose 2:ℚ)=(d:ℚ)*(d-1:ℚ) := by
  cases d with
  | zero => norm_num
  | succ d =>
    have e:=Nat.succ_mul_choose_eq d 1
    push_cast
    have q : (d+1:ℚ)*d=(d+1).choose 2*2 := by exact_mod_cast (by simpa using e : (d+1)*d=(d+1).choose 2*2)
    linarith

private theorem choose3_rat (d : ℕ) :
    6*(d.choose 3:ℚ)=(d:ℚ)*(d-1:ℚ)*(d-2:ℚ) := by
  cases d with
  | zero => norm_num
  | succ d =>
    have e:=Nat.succ_mul_choose_eq d 2
    have q:(d+1:ℚ)*(d.choose 2:ℚ)=((d+1).choose 3:ℚ)*3 := by exact_mod_cast e
    have c:=choose2_rat d
    push_cast
    linear_combination (d+1:ℚ)*c - 2*q

/-- Concentrating the entire degree excess above L in one coordinate is an
upper bound for a column of wedges, even when several trees share a hub. -/
private theorem column_square {k : ℕ} (a : Fin k→ℚ) (L U : ℚ)
    (lo:0≤L) (hi:0≤U) (ap:∀ i,0≤a i) (cap:∀ i,a i≤U) (full:L≤∑ i,a i) :
    ∑ i,(a i)^2 ≤ L*(∑ i,a i)+U*((∑ i,a i)-L) := by
  let B:=univ.filter fun i=>L<a i
  have deficit : ∑ i, max 0 (a i-L) ≤ (∑ i,a i)-L := by
    by_cases ne:B.Nonempty
    · obtain ⟨j,jm⟩:=ne
      have rest (i:Fin k) : min (a i) L≤a i := min_le_left _ _
      have haveL : L≤∑ i,min (a i) L := by
        have hp : ∀ i∈univ,0≤min (a i) L := fun i _=>le_min (ap i) lo
        have m: L<a j := (mem_filter.mp jm).2
        simpa [min_eq_right m.le] using single_le_sum hp (mem_univ j)
      have split (i:Fin k):max 0 (a i-L)+min (a i) L=a i := by
        rcases le_total (a i) L with c|c
        · rw [min_eq_left c,max_eq_left (by linarith)];ring
        · rw [min_eq_right c,max_eq_right (by linarith)];ring
      have add: (∑ i,max 0 (a i-L))+(∑ i,min (a i) L)=∑ i,a i := by
        rw [←sum_add_distrib];exact sum_congr rfl fun i _=>split i
      linarith
    · have van (i:Fin k) : max 0 (a i-L)=0 := by
        apply max_eq_left;by_contra! ord
        exact ne ⟨i,mem_filter.mpr ⟨mem_univ i,by linarith⟩⟩
      simp only [van,sum_const_zero];linarith
  have each (i:Fin k) : (a i)^2≤L*a i+U*max 0 (a i-L) := by
    rcases le_total (a i) L with c|c
    · rw [max_eq_left (by linarith),mul_zero,add_zero];nlinarith [mul_nonneg (ap i) (sub_nonneg.mpr c)]
    · rw [max_eq_right (by linarith)];nlinarith [mul_nonneg (sub_nonneg.mpr (cap i)) (sub_nonneg.mpr c)]
  exact (sum_le_sum (fun i _=>each i)).trans (by rw [sum_add_distrib,←mul_sum,←mul_sum];gcongr)

theorem complete_quadratic {H D k s} (S:Complete H D k s) (large:3≤Finset.card D) (small:k≤D.card-1) :
    let n:ℚ:=D.card
    n*(n-1) ≤ 3*((k:ℚ)*(n-k)+(2*k-n)*(n-1)) := by
  let n:ℚ:=D.card
  let a (i:Fin k) (v:ℕ):ℚ := (neighbors (s i) v).card-1
  let L:ℚ:=n-k-1
  let U:ℚ:=n-2
  have size: (3:ℚ)≤n := by dsimp [n];exact_mod_cast large
  have small' : (k:ℚ)+1≤n := by dsimp [n];exact_mod_cast (show k+1≤D.card by omega)
  have ll : 0≤L := by dsimp [L];linarith
  have up : 0<U := by dsimp [U];linarith
  have ap (i) (v) (h:v∈D) : 0≤a i v := by
    have p: (1:ℚ)≤(neighbors (s i) v).card := by exact_mod_cast degree_pos (S.valid i) (by omega) h
    dsimp [a];linarith
  have cap (i) (v) (h:v∈D) : a i v≤U := by
    have e:=card_le_card (neighbors_sub (S.valid i) v)
    rw [card_erase_of_mem h] at e
    have cq : ((neighbors (s i) v).card:ℚ)+1≤n := by dsimp [n];exact_mod_cast (show (neighbors (s i) v).card+1≤D.card by omega)
    dsimp [a,U];linarith
  have row (i:Fin k) : (∑ v∈D,a i v)=U := by
    have dt:=degree_total (S.valid i);have len:=valid_length (S.valid i)
    have q : (∑ v∈D,((neighbors (s i) v).card:ℚ))=2*(s i).length := by exact_mod_cast dt
    have l : ((s i).length:ℚ)+1=n := by dsimp [n];exact_mod_cast len
    simp only [a,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,q,U];dsimp [n] at *;linarith
  have col (v) (vm:v∈D) : L≤∑ i,a i v := by
    have z:=pair_total S vm
    have q : n≤(∑ i,((neighbors (s i) v).card:ℚ))+1 := by dsimp [n];exact_mod_cast (show D.card≤(∑ i,(neighbors (s i) v).card)+1 by omega)
    simp only [a,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,L];linarith
  have total : (∑ v∈D,∑ i,a i v)=(k:ℚ)*U := by rw [sum_comm];simp [row]
  have bound : (∑ v∈D,∑ i,(a i v)^2) ≤ L*((k:ℚ)*U)+U*((k:ℚ)*U-n*L) := by
    apply le_trans (sum_le_sum (fun v vm=>column_square (fun i=>a i v) _ _ ll up.le (fun i=>ap i v vm) (fun i=>cap i v vm) (col v vm)))
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,total,sum_const,nsmul_eq_mul]
  have tc := triple_total S
  have qt : (D.card.choose 3:ℚ) ≤ ∑ v∈D,∑ i,((neighbors (s i) v).card.choose 2:ℚ) := by
    rw [sum_comm];exact_mod_cast tc
  have eq2 (i v): 2*((neighbors (s i) v).card.choose 2:ℚ)=(a i v)^2 + a i v := by
    rw [choose2_rat];dsimp [a];ring
  have wedge : (n*(n-1)*(n-2))/3≤(∑ v∈D,∑ i,(a i v)^2)+(k:ℚ)*U := by
    have scale:=mul_le_mul_of_nonneg_left qt (show 0≤(2:ℚ) by norm_num)
    simp_rw [mul_sum,eq2,sum_add_distrib] at scale
    rw [total] at scale
    have choose:=choose3_rat D.card;change (↑D.card*((↑D.card:ℚ)-1)*((↑D.card:ℚ)-2))/3 ≤ _
    rw [←choose,show 6*(D.card.choose 3:ℚ)/3=2*(D.card.choose 3:ℚ) by ring];exact scale
  change n*(n-1) ≤ _
  have agg := wedge.trans (add_le_add_right bound _)
  have fin : U*(n*(n-1))≤U*(3*((k:ℚ)*(n-k)+(2*k-n)*(n-1))) := by
    dsimp [U,L] at agg ⊢;linear_combination 3*agg
  exact (mul_le_mul_left up).mp fin


/-- A bound uniform in the phylogeny, whose leading coefficient is
(9−√33)/6. Families as large as the label set satisfy it as well. -/
theorem complete_linear {H D k s} (S:Complete H D k s) (large:3≤Finset.card D) :
    (9-Real.sqrt 33)*(D.card:ℝ) ≤ 6*k+6 := by
  let n:ℝ:=D.card
  have hn:(3:ℝ)≤n := by dsimp [n];exact_mod_cast large
  have sq : (Real.sqrt 33)^2=33 := Real.sq_sqrt (by norm_num)
  have rt:=Real.sqrt_nonneg 33
  by_cases sm:k≤D.card-1
  · have h:=complete_quadratic S large sm
    have hr : n*(n-1) ≤ 3*((k:ℝ)*(n-k)+(2*k-n)*(n-1)) := by
      dsimp only at h
      have cast := (Rat.cast_le (K:=ℝ)).mpr h
      push_cast at cast
      simpa only [n,Nat.cast_mul,Nat.cast_ofNat] using cast
    have sqbound : (9*n-6-6*(k:ℝ))^2≤((Real.sqrt 33)*n)^2 := by
      rw [mul_pow,sq];nlinarith only [hr,hn]
    have positive: 0≤Real.sqrt 33*n := mul_nonneg rt (by linarith)
    have ord : 9*n-6-6*(k:ℝ)≤Real.sqrt 33*n := by
      exact le_of_sq_le_sq sqbound positive
    change (9-Real.sqrt 33)*n≤_;linarith
  · have kg : n≤(k:ℝ) := by dsimp [n];exact_mod_cast (show D.card≤k by omega)
    have r : 3≤Real.sqrt 33 := by nlinarith
    change (9-Real.sqrt 33)*n≤_
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (show 0≤n by linarith)]

theorem complete_of_list {H D} (S:List (List Step)) (valid:∀ s∈S,Valid H D s)
    (all:∀ A∈demands D,∃ s∈S,(run H s (A∩D)).card≤1) : Complete H D S.length S.get := by
  refine ⟨fun i=>valid _ (List.get_mem ..),?_⟩
  intro A am
  obtain ⟨s,sm,one⟩:=all A am
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp sm
  have sub:=mem_powerset.mp (mem_filter.mp am).1
  rw [inter_eq_left.mpr sub,←hi] at one
  have nn:=card_pos.mpr (run_nonempty H (S.get i) (card_pos.mp (by have:= (mem_filter.mp am).2;omega) : A.Nonempty))
  exact ⟨i,by omega⟩

/-- The budget version of the bound allows repetition and unused sequences. -/
theorem cover_linear {H D k} (C:Cover H D (demands D) k) (large:3≤Finset.card D) :
    (9-Real.sqrt 33)*(D.card:ℝ) ≤ 6*k+6 := by
  obtain ⟨S,len,valid,all⟩:=C
  have cert:=complete_of_list S valid all
  exact (complete_linear cert large).trans (by exact_mod_cast (show 6*S.length+6≤6*k+6 by omega))

end CherryPickingCovers
