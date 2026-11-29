module
public import DepthBudget
public import Shifts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst.Depth
open Finset Real Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open scoped Classical

/-- Two marked ancestral paths dominate a full-gene-tree distance. No
independence of these two paths is assumed. -/
theorem pair_moment {S : Type*} [Fintype S] (p X L R : S→ℝ) (pn : ∀i,0≤p i)
    {A : ℝ} (pa : 1≤A) (bound : ∀i,X i≤L i+R i)
    (left : avg p (fun i => exp (2/(8*A)*L i))≤exp (A*(exp (2/(8*A))-1)))
    (right : avg p (fun i => exp (2/(8*A)*R i))≤exp (A*(exp (2/(8*A))-1))) :
    avg p (fun i => exp (X i/(8*A)))≤2 := by
  have hp : 0<A := by linarith
  have term (i : S) : 2*exp (X i/(8*A))≤exp (2/(8*A)*L i)+exp (2/(8*A)*R i) := by
    have c := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (bound i) (by positivity : 0≤8*A))
    rw [add_div,Real.exp_add] at c
    have eq (y : ℝ) : exp (2/(8*A)*y)=exp (y/(8*A))^2 := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [eq,eq]
    nlinarith [_root_.sq_nonneg (exp (L i/(8*A))-exp (R i/(8*A)))]
  have H := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (term i) (pn i))
  simp_rw [show ∀i,p i*(2*exp (X i/(8*A)))=2*(p i*exp (X i/(8*A))) by intro i; ring,
    mul_add] at H
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at H
  unfold avg at *
  linarith [scale_envelope pa]

set_option maxHeartbeats 700000 in
/-- The depth-moment bound on the probability of any erroneous ordinary-NJ
trace on an explicit finite product sample of actual gene trees. -/
theorem finite_depth_nj {X V W B : Type*} [Fintype X] [LinearOrder X] [Fintype V]
    [Fintype W] [Fintype B] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ι : X→V} {w : Sym2 V→ℝ} {d : X→X→ℝ} {f : ℝ} (pop : Population G ι w d f)
    (hf : 0<f) (m : ℕ) (hm : 0<m) (gene : B→GeneTree X W)
    (p : B→ℝ) (pn : ∀i,0≤p i) (norm : ∑i,p i=1)
    (mean : ∀x y,avg p (fun i => (gene i).distance x y)=d x y)
    {K : ℝ} (pk : 1≤K)
    (moment : ∀x y,x<y → avg p (fun i => exp ((gene i).distance x y/K))≤2) :
    ∑ω : Fin m→B, (if failed G ι (samples (fun (j : Fin m) (ξ : Fin m→B) => gene (ξ j)) ω) then Quartet.weight p ω else 0)
    ≤ (univ.filter (fun q : X×X => q.1<q.2)).card *
        (2*exp (-(m:ℝ)*(1-exp (-f))^2/(64*K^2))) := by
  let pairs := univ.filter (fun q : X×X => q.1<q.2)
  let g := 1-exp (-f)
  let T (q : X×X) (b : ℝ) (ω : Fin m→B) :=
    if (m:ℝ)*(g/2)≤∑j,b*((gene (ω j)).distance q.1 q.2-d q.1 q.2) then Quartet.weight p ω else 0
  have pos (q : X×X) (b : ℝ) (ω : Fin m→B) : 0≤T q b ω := by
    unfold T; split
    · exact prod_nonneg (fun i _ => pn _)
    · rfl
  have sym (x y : X) : d x y=d y x := by rw [←mean x y,←mean y x]; simp only [GeneTree.distance_symm (i:=x) (j:=y)]
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have gpos : 0≤g := by dsimp [g]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hf.le)]
  have small : g/2≤8*K := by dsimp [g]; linarith [exp_pos (-f)]
  have cover (ω : Fin m→B) :
      (if failed G ι (samples (fun (j : Fin m) (ξ : Fin m→B) => gene (ξ j)) ω) then Quartet.weight p ω else 0)≤
        ∑q∈pairs,(T q 1 ω+T q (-1) ω) := by
    split
    · rename_i bad
      obtain ⟨q,lt,h⟩ := fail_requires_error pop (fun (j : Fin m) (ξ : Fin m→B) => gene (ξ j)) sym ω bad
      have single := Finset.single_le_sum (s:=pairs) (f:=fun q => T q 1 ω+T q (-1) ω)
        (fun i _ => add_nonneg (pos i 1 ω) (pos i (-1) ω))
        (show q∈pairs by simpa [pairs] using lt)
      refine le_trans ?_ single
      have eq : (m:ℝ)*(samples (fun (j : Fin m) (ξ : Fin m→B) => gene (ξ j)) ω q.1 q.2 - d q.1 q.2)=
          ∑j,((gene (ω j)).distance q.1 q.2-d q.1 q.2) := by
        simp [samples,empirical,Finset.sum_sub_distrib,mul_sub]; field_simp
      rcases le_abs.mp h with h|h
      · have bh := mul_le_mul_of_nonneg_left h mp.le
        rw [eq] at bh
        have e : T q 1 ω=Quartet.weight p ω := by simpa [T,g] using (ite_eq_left (by simpa [g] using bh) :
          (if (m:ℝ)*(g/2)≤∑j,((gene (ω j)).distance q.1 q.2-d q.1 q.2) then Quartet.weight p ω else 0)=_)
        linarith [pos q (-1) ω]
      · have bh := mul_le_mul_of_nonneg_left h mp.le
        rw [mul_neg,eq] at bh
        have e : T q (-1) ω=Quartet.weight p ω := by
          unfold T; simp only [neg_one_mul,Finset.sum_neg_distrib]; exact ite_eq_left bh
        linarith [pos q 1 ω]
    · exact sum_nonneg (fun i _ => add_nonneg (pos i 1 ω) (pos i (-1) ω))
  have tail (q : X×X) (hq : q∈pairs) (b : ℝ) (sign : |b|=1) :
      ∑ω : Fin m→B,T q b ω ≤ exp (-(m:ℝ)*g^2/(64*K^2)) := by
    have cmp := finite_depth_tail p (fun i => (gene i).distance q.1 q.2) pn norm
      (fun i => by unfold GeneTree.distance; positivity) (by linarith : 0<K)
      (show 0≤g/2 by positivity) small (moment _ _ (mem_filter.mp hq).2) m b sign
    rw [mean] at cmp
    convert cmp using 2
    field_simp; ring
  calc
    _ ≤ ∑ω : Fin m→B,∑q∈pairs,(T q 1 ω+T q (-1) ω) := sum_le_sum (fun _ _ => cover _)
    _ = ∑q∈pairs,((∑ω,T q 1 ω)+(∑ω,T q (-1) ω)) := by rw [Finset.sum_comm]; simp [Finset.sum_add_distrib]
    _ ≤ ∑_q∈pairs,2*exp (-(m:ℝ)*g^2/(64*K^2)) := by
      apply sum_le_sum; intro q hq
      rw [two_mul]; exact add_le_add (tail q hq 1 (by norm_num)) (tail q hq (-1) (by norm_num))
    _ = _ := by simp [pairs,g]

end NJst.Depth
