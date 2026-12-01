module

public import QuartetVotes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst.Depth
open Finset Real
open scoped BigOperators

/-- A uniformly selected coalescing pair contains a tracked lineage with
probability exactly 2/k, independently of its current identity. -/
theorem kingman_incidence {k : ℕ} (hk : 2≤k) (i : Fin k) :
    (((SimpleGraph.completeGraph (Fin k)).incidenceFinset i).card:ℝ) /
      ((SimpleGraph.completeGraph (Fin k)).edgeFinset.card:ℝ)=2/k := by
  rw [SimpleGraph.card_incidenceFinset_eq_degree,SimpleGraph.complete_graph_degree,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,Nat.cast_choose_two]
  rw [Nat.cast_sub (by omega : 1≤k)]
  push_cast
  have hkr : (2:ℝ)≤k := by exact_mod_cast hk
  field_simp [show (k:ℝ)-1≠0 by linarith,show (k:ℝ)≠0 by linarith]

/-- Each merger releases enough log-lineage-count potential to pay its
marked incidence probability divided by two. -/
theorem merge_charge {k : ℝ} (hk : 1<k) : 1/k≤log k-log (k-1) := by
  have pk : 0<k := by linarith
  have pb : 0<k-1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos pk pb)
  rw [Real.log_div pk.ne' pb.ne',inv_div] at h
  convert h using 1
  field_simp; ring

/-- Introduction of a sibling clade containing at most j new lineages
costs at most log(1+j) in the tracked lineage-count potential. -/
theorem entrance_charge {a b j : ℝ} (pa : 1≤a) (pb : 0≤b) (cap : b≤j) :
    log (a+b)-log a ≤ log (1+j) := by
  have ha : 0<a := by linarith
  have hb : 0<a+b := by linarith
  rw [←Real.log_div hb.ne' ha.ne']
  apply Real.log_le_log (div_pos hb ha)
  rw [div_le_iff₀ ha]
  nlinarith [mul_nonneg (sub_nonneg.mpr pa) (pb.trans cap)]

/-- Sum the local debit inequality along a count history. Its initial
and terminal single lineages have zero log potential. -/
theorem spine_budget (N : ℕ) (cost added pot : ℕ→ℝ) (same : pot N=pot 0)
    (step : ∀i<N,cost i≤added i+(pot i-pot (i+1))) :
    ∑i∈range N,cost i ≤ ∑i∈range N,added i := by
  have telescope : ∑i∈range N,(pot i-pot (i+1))=pot 0-pot N := by
    clear same step
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have h := sum_le_sum (s:=range N) (fun i hi => step i (mem_range.mp hi))
  simpa [sum_add_distrib,telescope,same] using h

/-- Conditional generating function for the marked-merger indicators along
a specified history of population lineage counts. -/
theorem marked_product {J : Type*} (s : Finset J) (p : J→ℝ) (p0 : ∀j∈s,0≤p j)
    {t : ℝ} (ht : 0≤t) :
    ∏j∈s,(1+p j*(exp t-1)) ≤ exp ((∑j∈s,p j)*(exp t-1)) := by
  rw [Finset.sum_mul,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i hi => by nlinarith [mul_nonneg (p0 _ hi) (sub_nonneg.mpr (Real.one_le_exp ht))])
  intro i _; linarith [Real.add_one_le_exp (p i*(exp t-1))]

/-- An even exponential generating function can be shrunk quadratically
when the exponent has magnitude at most one. -/
theorem cosh_shrink (x t : ℝ) (ht : |t|≤1) :
    cosh (t*x)≤ 1+t^2*(cosh x-1) := by
  let a (x : ℝ) (i : ℕ) := x^(2*i)/(Nat.factorial (2*i):ℝ)
  have h (z : ℝ) : HasSum (fun i => a z (i+1)) (cosh z-1) := by
    have w := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cosh z)
    simpa [a] using w
  have cmp (i : ℕ) : a (t*x) (i+1) ≤ t^2*a x (i+1) := by
    have t2 : t^2≤1 := by simpa [←sq_abs] using (pow_le_one₀ (n:=2) (abs_nonneg t) ht)
    have step : t^(2*(i+1))≤t^2 := by
      rw [pow_mul,pow_succ]
      exact mul_le_of_le_one_left (_root_.sq_nonneg _) (pow_le_one₀ (n:=i) (_root_.sq_nonneg _) t2)
    have xx : 0 ≤ x^(2*(i+1)) := by rw [pow_mul]; positivity
    unfold a
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right step xx) (by positivity)
  have right := (h x).mul_left (t^2)
  have b := (h (t*x)).summable.tsum_le_tsum cmp right.summable
  rw [(h (t*x)).tsum_eq,right.tsum_eq] at b
  linarith

def avg {S : Type*} [Fintype S] (p X : S→ℝ) := ∑i,p i*X i

theorem centered_mgf {S : Type*} [Fintype S] (p X : S→ℝ) (pn : ∀i,0≤p i)
    (norm : ∑i,p i=1) (xn : ∀i,0≤X i) {K s : ℝ} (pk : 0<K) (small : |s*K|≤1)
    (moment : avg p (fun i => exp (X i/K))≤2) :
    avg p (fun i => exp (s*(X i-avg p X)))≤ exp (4*(s*K)^2) := by
  let Y (i j : S) := s*(X i-X j)
  have jensen (i : S) : exp (s*(X i-avg p X)) ≤ ∑j,p j*exp (Y i j) := by
    have eq : ∑j,p j*Y i j=s*(X i-avg p X) := by
      calc _ = ∑j,((s*X i)*p j - s*(p j*X j)) := by apply sum_congr rfl; intro j _; dsimp [Y]; ring
           _ = _ := by simp [avg,sum_sub_distrib,←mul_sum,norm]; ring
    rw [←eq]
    simpa [smul_eq_mul] using convexOn_exp.map_sum_le (t:=univ)
      (fun j _ => pn j) norm (fun _ _ => Set.mem_univ _ : ∀ j∈univ, Y i j∈Set.univ)
  have cosh_bound (i j : S) : cosh (Y i j) ≤ 1+(s*K)^2*(exp (X i/K)+exp (X j/K)) := by
    have c := cosh_shrink ((X i-X j)/K) (s*K) small
    rw [show s*K*((X i-X j)/K)=Y i j by dsimp [Y]; field_simp] at c
    apply c.trans
    gcongr
    rw [Real.cosh_eq]
    have a := Real.exp_le_exp.mpr (show (X i-X j)/K ≤ X i/K by gcongr; linarith [xn j])
    have b := Real.exp_le_exp.mpr (show -((X i-X j)/K) ≤ X j/K by rw [←neg_div]; gcongr; linarith [xn i])
    nlinarith [Real.exp_pos (X i/K),Real.exp_pos (X j/K)]
  let mean2 (f : S→S→ℝ) := ∑i,∑j,p i*p j*f i j
  have swap : mean2 (fun i j => exp (-(Y i j)))=mean2 (fun i j => exp (Y i j)) := by
    unfold mean2
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp only
    rw [mul_comm (p j),show -(Y j i)=Y i j by dsimp [Y]; ring]
  have ceq : mean2 (fun i j => cosh (Y i j)) = mean2 (fun i j => exp (Y i j)) := by
    have eq : 2*mean2 (fun i j => cosh (Y i j)) =
        mean2 (fun i j => exp (Y i j))+mean2 (fun i j => exp (-(Y i j))) := by
      unfold mean2
      simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [Real.cosh_eq]; ring
    rw [swap] at eq
    linarith
  calc
    _ ≤ mean2 (fun i j => exp (Y i j)) := by
      apply sum_le_sum; intro i _
      simpa [Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (jensen i) (pn i)
    _ = mean2 (fun i j => cosh (Y i j)) := ceq.symm
    _ ≤ mean2 (fun i j => 1+(s*K)^2*(exp (X i/K)+exp (X j/K))) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (cosh_bound i j) (mul_nonneg (pn i) (pn j))
    _ = 1+2*(s*K)^2*avg p (fun i => exp (X i/K)) := by
      unfold mean2 avg
      simp_rw [show ∀i j, p i*p j*(1+(s*K)^2*(exp (X i/K)+exp (X j/K))) =
        p i*p j + (s*K)^2*(p i*exp (X i/K))*p j+((s*K)^2*p i)*(p j*exp (X j/K)) by intro i j; ring]
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,norm,mul_one]
      rw [←Finset.sum_mul,←Finset.mul_sum,norm,mul_one]
      ring
    _ ≤ exp (4*(s*K)^2) := by
      have bound := mul_nonneg (_root_.sq_nonneg (s*K)) (sub_nonneg.mpr moment)
      nlinarith [Real.add_one_le_exp (4*(s*K)^2)]

/-- Exponential Markov inequality on the full space of m independent
finite observations, retaining the constants of the centered MGF. -/
theorem product_tail {S : Type*} [Fintype S] (p Z : S→ℝ) (pn : ∀i,0≤p i)
    (m : ℕ) {s τ C : ℝ} (hs : 0≤s) (mgf : avg p (fun i => exp (s*Z i))≤exp C) :
    ∑ω : Fin m→S, (if (m:ℝ)*τ≤∑j,Z (ω j) then Quartet.weight p ω else 0)
    ≤ exp ((m:ℝ)*(C-s*τ)) := by
  have one (ω : Fin m→S) :
      (if (m:ℝ)*τ≤∑j,Z (ω j) then Quartet.weight p ω else 0)*exp (s*(m*τ))
        ≤ Quartet.weight (fun i => p i*exp (s*Z i)) ω := by
    have pos : 0≤Quartet.weight p ω := prod_nonneg (fun i _ => pn _)
    have eq : Quartet.weight (fun i => p i*exp (s*Z i)) ω=
        Quartet.weight p ω*exp (s*∑j,Z (ω j)) := by
      simp [Quartet.weight,Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
    rw [eq]; split
    · rename_i h
      gcongr
    · rw [zero_mul]; exact mul_nonneg pos (exp_pos _).le
  have add := sum_le_sum (s:=univ) (fun ω _ => one ω)
  rw [←Finset.sum_mul,Quartet.product_total] at add
  have expbound := pow_le_pow_left₀
    (show 0≤avg p (fun i => exp (s*Z i)) from sum_nonneg (fun i _ => mul_nonneg (pn i) (exp_pos _).le)) mgf m
  have h := add.trans expbound
  rw [←Real.exp_nat_mul] at h
  apply (le_div_iff₀ (exp_pos _)).2 h |>.trans
  rw [←Real.exp_sub]; apply Real.exp_le_exp.mpr; ring_nf; rfl

/-- Explicit one-sided mean tail from the exponential moment of a
nonnegative internode distance. Apply the same argument with sign −1 for
the other tail. -/
theorem finite_depth_tail {S : Type*} [Fintype S] (p X : S→ℝ) (pn : ∀i,0≤p i)
    (norm : ∑i,p i=1) (xn : ∀i,0≤X i) {K τ : ℝ} (pk : 0<K)
    (lo : 0≤τ) (hi : τ≤8*K) (moment : avg p (fun i => exp (X i/K))≤2)
    (m : ℕ) (b : ℝ) (sign : |b|=1) :
    ∑ω : Fin m→S, (if (m:ℝ)*τ≤∑j,b*(X (ω j)-avg p X) then Quartet.weight p ω else 0)
    ≤ exp (-(m:ℝ)*τ^2/(16*K^2)) := by
  let s := τ/(8*K^2)
  have hs : 0≤s := by dsimp [s]; positivity
  have small : |(s*b)*K|≤1 := by
    rw [mul_right_comm,abs_mul,sign,mul_one,abs_of_nonneg (mul_nonneg hs pk.le)]
    dsimp [s]; field_simp; nlinarith [mul_nonneg pk.le (sub_nonneg.mpr hi)]
  have M := centered_mgf p X pn norm xn pk small moment
  have mgf : avg p (fun i => exp (s*(b*(X i-avg p X))))≤exp (4*((s*b)*K)^2) := by
    simpa [mul_assoc] using M
  apply (product_tail p _ pn m hs mgf).trans
  apply Real.exp_le_exp.mpr
  have bs : b^2=1 := by rw [←sq_abs,sign]; norm_num
  dsimp [s]; rw [mul_pow,mul_pow,bs]
  apply le_of_eq; field_simp; ring

/-- The marked-path MGF envelope at the scale K=8A gives an exponential
moment below two. -/
theorem scale_envelope {A : ℝ} (hA : 1≤A) :
    exp (A*(exp (2/(8*A))-1))≤2 := by
  have pa : 0<A := by linarith
  let u := 2/(8*A)
  have eq : A*u=1/4 := by dsimp [u]; field_simp; ring
  have u0 : 0≤u := by dsimp [u]; positivity
  have u1 : u≤1/4 := by dsimp [u]; rw [div_le_iff₀ (by positivity : 0<8*A)]; linarith
  have ex : exp u*(1-u)≤1 := by
    have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos u).le
    rw [←Real.exp_add] at z; simpa [sub_eq_add_neg,add_comm] using z
  have sh : exp u-1≤2*u := by
    nlinarith [mul_nonneg u0 (sub_nonneg.mpr u1),
      mul_nonneg (show 0≤exp u by positivity) u0]
  have bound : A*(exp u-1)≤1/2 := by nlinarith [mul_le_mul_of_nonneg_left sh pa.le]
  apply (Real.exp_le_exp.mpr bound).trans
  rw [←Real.log_le_log_iff (Real.exp_pos _) (by norm_num : (0:ℝ)<2),Real.log_exp]
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

end NJst.Depth
