module

public import HeightMoments.Cutoffs
import all HeightMoments.Defs
import all HeightMoments.Branching

public noncomputable section
namespace HeightMoments
open scoped BigOperators
open MvPolynomial

def frontierPoly {n : ℕ} (M : Model) (v : State n) : MvPolynomial ℕ ℚ :=
  ∏ i : Fin n, (factor M (i.val+1))^(v.val i).val

private def encode {n : ℕ} (v : Profile n) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (i.val+1) (v i).val

private theorem encode_weight {n : ℕ} (v : Profile n) :
    Finsupp.weight id (encode v) = ∑ i : Fin n, (i.val+1)*(v i).val := by
  simp [encode, map_sum, Finsupp.weight_single, smul_eq_mul, Nat.mul_comm]

private theorem encode_at {n : ℕ} (v : Profile n) (i : Fin n) :
    encode v (i.val+1) = (v i).val := by
  rw [encode, Finset.sum_apply', Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (by intro hp; exact hj (Fin.ext (by omega)))

private theorem encode_outside {n : ℕ} (v : Profile n) (s : ℕ) (hs : s=0 ∨ n<s) :
    encode v s = 0 := by
  rw [encode, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  exact Finsupp.single_eq_of_ne (by omega)

private theorem encoded_injective {n : ℕ} :
    Function.Injective (@encode n) := by
  intro v w he
  funext i
  apply Fin.ext
  rw [← encode_at v i, ← encode_at w i, he]

theorem exponent_injective {n : ℕ} : Function.Injective (@exponents n) := by
  intro v w h
  exact Subtype.ext (encoded_injective h)

private theorem factor_weight (M : Model) (s : ℕ) :
    (factor M s).IsWeightedHomogeneous id s := by
  by_cases hs : s=1
  · subst s
    simp only [factor, if_true]
    exact isWeightedHomogeneous_X (R := ℚ) id 1
  · simp only [factor, ite_eq_right hs]
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hb := Finset.mem_Ico.mp hi
    have hp := ((isWeightedHomogeneous_X (R := ℚ) id i).C_mul (split M s i)).mul
      (isWeightedHomogeneous_X (R := ℚ) id (s-i))
    simpa only [id_eq, show i+(s-i)=s by omega] using hp

private theorem frontier_weight (M : Model) {n : ℕ} (v : State n) :
    (frontierPoly M v).IsWeightedHomogeneous id n := by
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun i : Fin n => (factor M (i.val+1))^(v.val i).val)
    (fun i => (v.val i).val • (i.val+1))
    (fun i _ => (factor_weight M (i.val+1)).pow _)
  have hv := v.property.1
  simpa [frontierPoly, smul_eq_mul, Nat.mul_comm, hv] using h

private theorem factor_variables (M : Model) (s : ℕ) :
    (factor M s).vars ⊆ Finset.Icc 1 s := by
  by_cases hs : s=1
  · subst s
    simp [factor, vars_X]
  · simp only [factor, ite_eq_right hs]
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hx)
    have hi' := Finset.mem_Ico.mp hi
    have hr := vars_mul _ _ hx'
    simp only [Finset.mem_union, vars_X, Finset.mem_singleton] at hr
    rcases hr with hr | hr
    · have hr' := vars_mul _ _ hr
      simp only [Finset.mem_union,vars_C, Finset.notMem_empty,vars_X,Finset.mem_singleton,
        false_or] at hr'
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

private theorem frontier_variables (M : Model) {n : ℕ} (v : State n) :
    (frontierPoly M v).vars ⊆ Finset.Icc 1 n := by
  intro x hx
  obtain ⟨i,_,hx'⟩ := Finset.mem_biUnion.mp (vars_prod _ hx)
  have hp := factor_variables M (i.val+1) (vars_pow _ _ hx')
  have hb := Finset.mem_Icc.mp hp
  have hi := i.isLt
  exact Finset.mem_Icc.mpr ⟨hb.1,by omega⟩

def leafExponent (n : ℕ) : ℕ →₀ ℕ := Finsupp.single 1 n

theorem leaf_not_transient_exp {n : ℕ} (w : State n) : exponents w ≠ leafExponent n := by
  intro he
  obtain ⟨j,hj,hv⟩ := w.property.2
  have he' := congrArg (fun d : ℕ →₀ ℕ => d (j.val+1)) he
  change encode w.val (j.val+1) = (Finsupp.single 1 n) (j.val+1) at he'
  rw [encode_at, Finsupp.single_eq_of_ne (by omega : j.val+1 ≠ 1)] at he'
  omega

theorem frontier_support (M : Model) {n : ℕ} (v : State n) :
    (frontierPoly M v).support ⊆ insert (leafExponent n) (Finset.univ.image (@exponents n)) := by
  intro d hd
  have hmass : Finsupp.weight id d = n := frontier_weight M v (mem_support_iff.mp hd)
  have hs (k : ℕ) (hk : d k ≠ 0) : k ∈ Finset.Icc 1 n :=
    frontier_variables M v ((mem_vars_iff_mem_support _).mpr
      ⟨d,hd,Finsupp.mem_support_iff.mpr hk⟩)
  have hcounts (i : Fin n) : d (i.val+1) < n+1 := by
    by_contra! hgt
    have hnonzero : d (i.val+1) ≠ 0 := by omega
    have hsingle := Finset.single_le_sum (s := d.support)
      (f := fun k => d k * k) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hnonzero)
    simp only [Finsupp.weight_apply, Finsupp.sum, id_eq, smul_eq_mul] at hmass
    have hp : d (i.val+1) ≤ d (i.val+1)*(i.val+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  let w : Profile n := fun i => ⟨d (i.val+1), hcounts i⟩
  have hEnc : encode w = d := by
    ext k
    by_cases hk : k ∈ Finset.Icc 1 n
    · obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
      let i : Fin n := ⟨k-1, by omega⟩
      have he : i.val+1=k := by dsimp [i]; omega
      rw [← he, encode_at]
    · have hout : k=0 ∨ n<k := by
        simp only [Finset.mem_Icc] at hk
        omega
      rw [encode_outside w k hout]
      by_contra h
      exact hk (hs k (Ne.symm h))
  have hw : ∑ i : Fin n, (i.val+1)*(w i).val = n := by
    rw [← encode_weight, hEnc, hmass]
  by_cases hActive : ∃ j : Fin n, 0<j.val ∧ 0<(w j).val
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨w,hw,hActive⟩,Finset.mem_univ _,hEnc⟩)
  · have hne (k : ℕ) (hk : k ≠ 1) : d k = 0 := by
      by_contra h
      obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp (hs k h)
      let i : Fin n := ⟨k-1, by omega⟩
      have he : i.val+1=k := by dsimp [i]; omega
      exact hActive ⟨i,by dsimp [i]; omega,show 0 < d (i.val+1) by rw [he]; omega⟩
    have hsingle : Finsupp.single 1 (d 1) = d := by
      ext k
      by_cases hk : k=1
      · subst k
        simp
      · simp [Finsupp.single_eq_of_ne hk, hne k hk]
    have hd1 : d 1=n := by
      rw [← hsingle, Finsupp.weight_single] at hmass
      simpa using hmass
    rw [← hsingle, hd1]
    exact Finset.mem_insert_self _ _

private theorem exponent_product {n : ℕ} (w : State n) (x : ℕ → ℚ) :
    (exponents w).prod (fun s k => x s ^ k) = ∏ i : Fin n, x (i.val+1)^(w.val i).val := by
  have h (S : Finset (Fin n)) :
      (∑ i ∈ S, Finsupp.single (i.val+1) (w.val i).val).prod (fun s k => x s ^ k) =
        ∏ i ∈ S, x (i.val+1)^(w.val i).val := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih]
      rw [Finsupp.prod_single_index (h := fun s k => x s ^ k)
        (a := i.val+1) (b := (w.val i).val) (pow_zero _)]
  exact h Finset.univ

theorem evaluate_frontier (M : Model) {n : ℕ} (v : State n) (x : ℕ → ℚ) :
    eval x (frontierPoly M v) = (frontierPoly M v).coeff (leafExponent n) * x 1 ^ n +
      ∑ w : State n, Q M n v w * (∏ i : Fin n, x (i.val+1)^(w.val i).val) := by
  classical
  let f := frontierPoly M v
  let score := fun d : ℕ →₀ ℕ => f.coeff d * d.prod (fun s k => x s ^ k)
  have hl : leafExponent n ∉ Finset.univ.image (@exponents n) := by
    intro h
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp h
    exact leaf_not_transient_exp w hw
  calc
    _ = ∑ d ∈ f.support, score d := eval_eq _ _
    _ = ∑ d ∈ insert (leafExponent n) (Finset.univ.image (@exponents n)), score d := by
      apply Finset.sum_subset (frontier_support M v)
      intro d _ h
      have hz : f.coeff d = 0 := notMem_support_iff.mp h
      simp only [score,hz,zero_mul]
    _ = _ := by
      rw [Finset.sum_insert hl, Finset.sum_image (fun a _ b _ h => exponent_injective h)]
      have hone : score (leafExponent n) = f.coeff (leafExponent n) * x 1^n := by
        unfold score leafExponent
        rw [Finsupp.prod_single_index (h := fun s k => x s ^ k)
          (a := 1) (b := n) (pow_zero _)]
      rw [hone]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      simp only [score, exponent_product]
      rfl

private theorem cdf_leaf (M : Model) (h : ℕ) : cdf M 1 h = 1 := by
  simp [cdf,average,total,allTrees,Tree.weight,Tree.height]

private theorem cdf_zero (M : Model) (n : ℕ) (hn : 2 ≤ n) : cdf M n 0 = 0 := by
  unfold cdf
  rw [average_congr M n (g := fun _ => 0), average_const M n (by omega)]
  intro t ht
  have hs := size_of_mem_allTrees ht
  cases t with
  | leaf => simp [Tree.size] at hs; omega
  | fork l r => simp [Tree.height]

private theorem sum_split (M : Model) (k : ℕ) :
    (∑ i ∈ Finset.Ico 1 (k+2), split M (k+2) i) = 1 := by
  have hf := average_fork M k (fun _ => 1)
  rw [average_const M (k+2) (by omega)] at hf
  calc
    _ = ∑ i ∈ Finset.Ico 1 (k+2), split M (k+2) i *
        average M i (fun _ => average M (k+2-i) (fun _ => 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hb := Finset.mem_Ico.mp hi
      simp only [average_const M (k+2-i) (by omega), average_const M i (by omega), mul_one]
    _ = 1 := hf.symm

private theorem factor_evaluates_to_one (M : Model) (s : ℕ) (hs : 1 ≤ s) :
    eval (fun _ => (1 : ℚ)) (factor M s) = 1 := by
  by_cases h1 : s=1
  · simp [factor,h1]
  · obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
    simp only [factor,h1,ite_false,eval_sum,map_mul,eval_C,eval_X,mul_one]
    exact sum_split M k

private theorem factor_evaluates_to_cdf (M : Model) (h s : ℕ) (hs : 1 ≤ s) :
    eval (fun i => cdf M i h) (factor M s) = cdf M s (h+1) := by
  by_cases h1 : s=1
  · simp [factor,h1,cdf_leaf]
  · obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
    simp only [factor,h1,if_false,eval_sum,map_mul,eval_C,eval_X,cdf_fork]
    apply Finset.sum_congr rfl
    intro i _
    ring

def subtreeCDF (M : Model) {n : ℕ} (v : State n) (h : ℕ) : ℚ :=
  ∏ i : Fin n, (cdf M (i.val+1) h)^(v.val i).val

private theorem subtreeCDF_zero (M : Model) {n : ℕ} (v : State n) :
    subtreeCDF M v 0 = 0 := by
  obtain ⟨j,hj,hv⟩ := v.property.2
  unfold subtreeCDF
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [cdf_zero M _ (by omega), zero_pow hv.ne']

private theorem frontier_normalized (M : Model) {n : ℕ} (v : State n) :
    (frontierPoly M v).coeff (leafExponent n) + ∑ w : State n, Q M n v w = 1 := by
  have ht := evaluate_frontier M v (fun _ => 1)
  have hf : eval (fun _ : ℕ => (1 : ℚ)) (frontierPoly M v) = 1 := by
    unfold frontierPoly
    simp_rw [map_prod,map_pow,factor_evaluates_to_one M _ (Nat.succ_le_succ (Nat.zero_le _)),
      one_pow,Finset.prod_const_one]
  rw [hf] at ht
  simpa only [one_pow,one_mul,mul_one,Finset.prod_const_one] using ht.symm

theorem subtreeCDF_step (M : Model) {n : ℕ} (v : State n) (h : ℕ) :
    subtreeCDF M v (h+1) = (frontierPoly M v).coeff (leafExponent n) +
      ∑ w : State n, Q M n v w * subtreeCDF M w h := by
  have ht := evaluate_frontier M v (fun i => cdf M i h)
  rw [cdf_leaf] at ht
  have hleft : eval (fun i => cdf M i h) (frontierPoly M v) = subtreeCDF M v (h+1) := by
    unfold frontierPoly subtreeCDF
    simp_rw [map_prod,map_pow,factor_evaluates_to_cdf M h _ (Nat.succ_le_succ (Nat.zero_le _))]
  simpa only [hleft,one_pow,mul_one,subtreeCDF] using ht

theorem partition_state_tail (M : Model) {n : ℕ} (h : ℕ) (v : State n) :
    1-subtreeCDF M v h = ∑ w : State n, (Q M n ^ h) v w := by
  classical
  induction h generalizing v with
  | zero =>
    rw [subtreeCDF_zero,pow_zero,sub_zero]
    simp [Matrix.one_apply]
  | succ h ih =>
    rw [subtreeCDF_step]
    have hstep : 1 - ((frontierPoly M v).coeff (leafExponent n) +
        ∑ w : State n, Q M n v w * subtreeCDF M w h) =
        ∑ w : State n, Q M n v w * (1-subtreeCDF M w h) := by
      simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
      linarith [frontier_normalized M v]
    rw [hstep]
    simp_rw [ih, pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm

def firstState (n : ℕ) (hn : 2 ≤ n) : State n := by
  let f : Profile n := fun i => ⟨if i.val+1=n then 1 else 0, by split <;> omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have hlast : last.val+1=n := by dsimp [last]; omega
  refine ⟨f,?_,⟨last,by dsimp [last]; omega,by simp [f,hlast]⟩⟩
  rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ last)]
  · simp [f,hlast]
  · intro j _ hj
    have hne : j.val+1 ≠ n := by intro he; exact hj (Fin.ext (by omega))
    simp [f,hne]

theorem initial_select (n : ℕ) (hn : 2 ≤ n) (v : State n) :
    initial v = if v=firstState n hn then 1 else 0 := by
  classical
  have hf : (∀ i, (v.val i).val = (if i.val+1=n then 1 else 0)) ↔ v=firstState n hn := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact Fin.ext (h i)
    · rintro rfl i
      rfl
  simpa only [initial, hf]

theorem subtreeCDF_first (M : Model) (n : ℕ) (hn : 2 ≤ n) (h : ℕ) :
    subtreeCDF M (firstState n hn) h = cdf M n h := by
  classical
  let last : Fin n := ⟨n-1,by omega⟩
  have hl : last.val+1=n := by dsimp [last]; omega
  unfold subtreeCDF
  rw [Finset.prod_eq_single_of_mem last (Finset.mem_univ last)]
  · simp [firstState,hl]
  · intro i _ hi
    have hne : i.val+1 ≠ n := by intro he; exact hi (Fin.ext (by omega))
    simp [firstState,hne]

theorem partition_tail (M : Model) (n h : ℕ) (hn : 2 ≤ n) :
    1-cdf M n h = rowSum (Q M n ^ h) := by
  classical
  rw [← subtreeCDF_first M n hn h, partition_state_tail]
  unfold rowSum
  simp only [initial_select n hn]
  symm
  calc
    _ = (if firstState n hn = firstState n hn then (1 : ℚ) else 0) *
        ∑ w, (Q M n ^ h) (firstState n hn) w :=
      Finset.sum_eq_single_of_mem
        (f := fun v : State n => (if v=firstState n hn then (1 : ℚ) else 0) *
          ∑ w, (Q M n ^ h) v w)
        (firstState n hn) (Finset.mem_univ _) (fun v _ hv => by simp [hv])
    _ = _ := by simp

end HeightMoments
