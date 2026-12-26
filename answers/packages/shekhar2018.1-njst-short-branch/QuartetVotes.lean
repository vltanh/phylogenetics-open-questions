module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoiningRobustness
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst.Quartet
open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining

/-- The topology labels are 01|23, 02|13 and 03|12 respectively. -/
def pairing (i j : Fin 4) : Fin 3 := ![![0,0,1,2],![0,0,2,1],![1,2,0,0],![2,1,0,0]] i j
def distance (s : Fin 3) (i j : Fin 4) : ℝ :=
  if i=j then 0 else if pairing i j=s then 2 else 3

def mixture (p : Fin 3→ℝ) (i j : Fin 4) := ∑s,p s*distance s i j

/-- The exact first and last nontrivial NJ comparison on four leaves. -/
theorem four_qcriterion (p : Fin 3→ℝ) (total : ∑s,p s=1) (i j : Fin 4) (ne : i≠j) :
    qCriterion (Finset.univ.image (fun x : Fin 4 => ({x}:Finset (Fin 4))))
      (initialDist (mixture p)) {i} {j} = -10-2*p (pairing i j) := by
  have h : p 0+p 1+p 2=1 := by simpa [Fin.sum_univ_three] using total
  have card : (Finset.univ.image (fun x : Fin 4 => ({x}:Finset (Fin 4)))).card=4 := by decide
  have singles : Function.Injective (fun x : Fin 4 => ({x}:Finset (Fin 4))) := by simp [Function.Injective]
  simp only [qCriterion,card,Finset.sum_image singles.injOn,initialDist,Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [Fin.sum_univ_four,Fin.sum_univ_three,mixture,distance,pairing,Fin.isValue]
  all_goals linarith

theorem plurality_iff (p : Fin 3→ℝ) (total : ∑s,p s=1) (i j k l : Fin 4)
    (ij : i≠j) (kl : k≠l) :
    let S := Finset.univ.image (fun x : Fin 4 => ({x}:Finset (Fin 4)))
    qCriterion S (initialDist (mixture p)) {i} {j} ≤ qCriterion S (initialDist (mixture p)) {k} {l}
    ↔ p (pairing k l) ≤ p (pairing i j) := by
  dsimp only
  rw [four_qcriterion p total i j ij,four_qcriterion p total k l kl]
  constructor <;> intro h <;> linarith

def law (p q : ℝ) (s j : Fin 3) := if s=j then p else q
def weight {S : Type*} (p : S→ℝ) {m : ℕ} (samples : Fin m→S) := ∏j,p (samples j)
def affinity (p q : ℝ) := q+2*Real.sqrt p*Real.sqrt q

theorem product_total {S : Type*} [Fintype S] (p : S→ℝ) (m : ℕ) :
    ∑z : Fin m→S,weight p z=(∑s,p s)^m := by
  unfold weight
  rw [←Fintype.prod_sum]
  simp

theorem law_total (p q : ℝ) (s : Fin 3) (h : p+2*q=1) : ∑j,law p q s j=1 := by
  fin_cases s <;> norm_num [law,Fin.sum_univ_three,Fin.isValue] <;> linarith

theorem law_affinity {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (s t : Fin 3) (st : s≠t) :
    ∑j,Real.sqrt (law p q s j)*Real.sqrt (law p q t j)=affinity p q := by
  have sp := Real.sq_sqrt hp
  have sq := Real.sq_sqrt hq
  fin_cases s <;> fin_cases t <;> try contradiction
  all_goals norm_num [Fin.sum_univ_three,Fin.isValue,law,affinity]
  all_goals nlinarith

theorem product_affinity {S : Type*} [Fintype S] (p q : S→ℝ) (m : ℕ) (hp : ∀s,0≤p s) (hq : ∀s,0≤q s) :
    ∑z : Fin m→S,Real.sqrt (weight p z)*Real.sqrt (weight q z) =
      (∑s,Real.sqrt (p s)*Real.sqrt (q s))^m := by
  rw [←product_total]
  apply sum_congr rfl; intro z _
  unfold weight
  rw [Real.sqrt_prod _ (fun i _ => hp _),Real.sqrt_prod _ (fun i _ => hq _),Finset.prod_mul_distrib]

/-- Finite two-point testing inequality for every deterministic decision
region A, also applicable after independent randomization by convexity. -/
theorem testing {S : Type*} [Fintype S] [DecidableEq S] (P Q : S→ℝ) (A : Finset S)
    (hp : ∀s,0≤P s) (hq : ∀s,0≤Q s) (np : ∑s,P s=1) (nq : ∑s,Q s=1)
    {δ : ℝ} (eP : ∑s∈univ\A,P s≤δ) (eQ : ∑s∈A,Q s≤δ) :
    (∑s,Real.sqrt (P s)*Real.sqrt (Q s))^2 ≤ 4*δ := by
  classical
  have normP := sum_sdiff (f:=P) (subset_univ A)
  have normQ := sum_sdiff (f:=Q) (subset_univ A)
  rw [np] at normP
  rw [nq] at normQ
  have capA : ∑s∈A,P s≤1 := by linarith [sum_nonneg (s:=univ\A) (fun i _ => hp i)]
  have capB : ∑s∈univ\A,Q s≤1 := by linarith [sum_nonneg (s:=A) (fun i _ => hq i)]
  have first := Real.sum_sqrt_mul_sqrt_le A hp hq
  have second := Real.sum_sqrt_mul_sqrt_le (univ\A) hp hq
  have first' : ∑s∈A,Real.sqrt (P s)*Real.sqrt (Q s)≤Real.sqrt δ := by
    exact first.trans (by simpa using mul_le_mul (Real.sqrt_le_sqrt capA) (Real.sqrt_le_sqrt eQ) (Real.sqrt_nonneg _) (by norm_num : 0≤Real.sqrt 1))
  have second' : ∑s∈univ\A,Real.sqrt (P s)*Real.sqrt (Q s)≤Real.sqrt δ := by
    exact second.trans (by simpa using mul_le_mul (Real.sqrt_le_sqrt eP) (Real.sqrt_le_sqrt capB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg δ))
  have all := add_le_add second' first'
  rw [sum_sdiff (subset_univ A)] at all
  have d0 : 0≤δ := (sum_nonneg (fun i _ => hq i)).trans eQ
  have lo : 0≤∑s,Real.sqrt (P s)*Real.sqrt (Q s) := sum_nonneg (fun _ _ => by positivity)
  have xsq := (sq_le_sq₀ lo (add_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg δ))).mpr all
  nlinarith [Real.sq_sqrt d0]

theorem quartet_lower {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (norm : p+2*q=1)
    (m : ℕ) (s t : Fin 3) (st : s≠t) (A : Finset (Fin m→Fin 3)) {δ : ℝ}
    (eP : ∑z∈univ\A,weight (law p q s) z≤δ) (eQ : ∑z∈A,weight (law p q t) z≤δ) :
    (affinity p q^m)^2 ≤ 4*δ := by
  have nn (v j : Fin 3) : 0≤ law p q v j := by dsimp [law]; split <;> assumption
  have wnn (v : Fin 3) (z : Fin m→Fin 3) : 0 ≤ weight (law p q v) z := prod_nonneg (fun i _ => nn v _)
  have one (v : Fin 3) : ∑z : Fin m→Fin 3,weight (law p q v) z=1 := by rw [product_total,law_total p q v norm,one_pow]
  have h := testing _ _ A (wnn s) (wnn t) (one s) (one t) eP eQ
  rwa [product_affinity _ _ m (nn s) (nn t),law_affinity hp hq s t st] at h

def discordant (f : ℝ) := Real.exp (-f)/3
def concordant (f : ℝ) := 1-2*discordant f
theorem msc_affinity_lower {f : ℝ} (hf : f∈Set.Ioc (0:ℝ) (1/4)) :
    Real.exp (-2*f^2) ≤ affinity (concordant f) (discordant f) := by
  let p := concordant f
  let q := discordant f
  let Z := affinity p q
  have norm : p+2*q=1 := by dsimp [p,q,concordant]; ring
  have e1 := Real.add_one_le_exp (-f)
  have e2 : Real.exp (-f)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hf.1.le)
  have qlo : 1/4≤q := by dsimp [q,discordant]; linarith [hf.2]
  have qp : q≤p := by dsimp [p,q,concordant,discordant]; linarith
  have q0 : 0≤q := by linarith
  have sq0 : 1/2 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) q0).mpr (by linarith)
  have spq := Real.sqrt_le_sqrt qp
  have gap : p-q≤f := by dsimp [p,q,concordant,discordant]; linarith
  have diff : Real.sqrt p-Real.sqrt q≤f := by
    nlinarith [mul_nonneg (sub_nonneg.mpr spq) (show 0≤Real.sqrt p+Real.sqrt q-1 by linarith),
      Real.sq_sqrt (q0.trans qp),Real.sq_sqrt q0]
  have loss : 1-Z≤f^2 := by
    have ds := (sq_le_sq₀ (sub_nonneg.mpr spq) hf.1.le).2 diff
    dsimp [Z,affinity]
    nlinarith [Real.sq_sqrt (q0.trans qp),Real.sq_sqrt q0]
  have zlow : 1/2≤Z := by nlinarith [mul_nonneg (sub_nonneg.mpr hf.2) (by linarith [hf.1] : 0≤1/4+f)]
  have zpos : 0<Z := by linarith
  have invbound : 1-Z⁻¹≥ -2*f^2 := by
    have j : Z⁻¹≤1+2*f^2 := by
      rw [←one_div]
      apply (div_le_iff₀ zpos).mpr
      nlinarith [mul_nonneg (_root_.sq_nonneg f) (sub_nonneg.mpr zlow)]
    linarith
  calc Real.exp (-2*f^2) ≤ Real.exp (Real.log Z) := Real.exp_le_exp.mpr (invbound.trans (Real.one_sub_inv_le_log_of_pos zpos))
       _ = _ := Real.exp_log zpos

/-- Explicit short-branch lower bound on the number of quartet observations. -/
theorem four_taxon_testing_bound {f δ : ℝ} (hf : f∈Set.Ioc (0:ℝ) (1/4)) (hd : 0<δ)
    (m : ℕ) (s t : Fin 3) (st : s≠t) (A : Finset (Fin m→Fin 3))
    (eP : ∑z∈univ\A,weight (law (concordant f) (discordant f) s) z≤δ)
    (eQ : ∑z∈A,weight (law (concordant f) (discordant f) t) z≤δ) :
    Real.log (1/(4*δ))/(4*f^2)≤m := by
  have fpos := hf.1
  have hq : 0≤discordant f := by unfold discordant; positivity
  have hp : 0≤concordant f := by
    unfold concordant discordant
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hf.1.le)]
  have H := quartet_lower hp hq (by unfold concordant; ring) m s t st A eP eQ
  have B := pow_le_pow_left₀ (Real.exp_pos _).le (msc_affinity_lower hf) m
  have L := (sq_le_sq₀ (pow_nonneg (Real.exp_pos _).le _) ((pow_nonneg (Real.exp_pos _).le _).trans B)).mpr B
  have eq : (Real.exp (-2*f^2)^m)^2=Real.exp (-4*m*f^2) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [eq] at L
  have logbound := Real.log_le_log (Real.exp_pos _) (L.trans H)
  rw [Real.log_exp] at logbound
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,div_le_iff₀ (by positivity : 0<4*f^2)]
  linarith

end NJst.Quartet
