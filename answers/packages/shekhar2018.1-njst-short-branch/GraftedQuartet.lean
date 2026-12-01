module
public import QuartetVotes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst.Quartet
open Finset Real

/-- A single-population Kingman tree starting with k+1 lineages takes
at most two coalescent units in expectation, uniformly in k. -/
theorem complete_time_sum (k : ℕ) :
    ∑i∈range k, 2/(((i:ℝ)+1)*((i:ℝ)+2))=2-2/((k:ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]; push_cast
    field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity,
      show (k:ℝ)+1+1≠0 by positivity]; ring

/-- Genealogy inside a fully coalesced clade is an independent observation
whose law is the same under both quartet hypotheses. -/
def decorate {S B : Type*} (l : S→ℝ) (r : B→ℝ) (z : S×B) := l z.1*r z.2

theorem decorated_total {S B : Type*} [Fintype S] [Fintype B] (l : S→ℝ) (r : B→ℝ)
    (nr : ∑x,r x=1) : ∑z,decorate l r z=∑s,l s := by
  simp [decorate,Fintype.sum_prod_type,←Finset.mul_sum,nr]

theorem decorated_affinity {S B : Type*} [Fintype S] [Fintype B] (l l' : S→ℝ) (r : B→ℝ)
    (p : ∀x,0≤l x) (q : ∀x,0≤l' x) (pos : ∀x,0≤r x) (nr : ∑x,r x=1) :
    ∑z,sqrt (decorate l r z)*sqrt (decorate l' r z)=∑s,sqrt (l s)*sqrt (l' s) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  calc _ = ∑x,(sqrt (l i)*sqrt (l' i))*r x := by
            apply sum_congr rfl; intro x _
            simp [decorate,Real.sqrt_mul (p i),Real.sqrt_mul (q i)]
            nlinarith [congrArg (fun z : ℝ => (sqrt (l i)*sqrt (l' i))*z) (Real.sq_sqrt (pos x))]
       _ = _ := by rw [←Finset.mul_sum,nr,mul_one]

theorem decorated_lower {B : Type*} [Fintype B] [DecidableEq B] {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q) (norm : p+2*q=1)
    (r : B→ℝ) (rp : ∀x,0≤r x) (nr : ∑x,r x=1)
    (m : ℕ) (s t : Fin 3) (st : s≠t) (A : Finset (Fin m→Fin 3×B)) {δ : ℝ}
    (eP : ∑z∈univ\A,weight (decorate (law p q s) r) z≤δ)
    (eQ : ∑z∈A,weight (decorate (law p q t) r) z≤δ) :
    (affinity p q^m)^2 ≤ 4*δ := by
  have nn (s j : Fin 3) : 0≤law p q s j := by dsimp [law]; split <;> assumption
  have pos (s : Fin 3) (z : Fin 3×B) : 0≤decorate (law p q s) r z := mul_nonneg (nn s _) (rp _)
  have wnn (v : Fin 3) (z : Fin m→Fin 3×B) : 0≤weight (decorate (law p q v) r) z :=
    prod_nonneg (fun i _ => pos v _)
  have total (v : Fin 3) : ∑z : Fin m→Fin 3×B,weight (decorate (law p q v) r) z=1 := by
    rw [product_total,decorated_total _ _ nr,law_total p q v norm,one_pow]
  have h := testing _ _ A (wnn s) (wnn t) (total s) (total t) eP eQ
  rwa [product_affinity _ _ _ (pos s) (pos t),decorated_affinity _ _ _ (nn s) (nn t) rp nr,
    law_affinity hp hq s t st] at h

/-- Uniform accuracy for stem families supplies arbitrary close tests of
the ideal quartet experiment, each with its own common nuisance law. -/
theorem graft_lower {B : Type*} [Fintype B] [DecidableEq B] {f δ : ℝ}
    (hf : f∈Set.Ioc (0:ℝ) (1/4)) (hd : 0<δ) (m : ℕ) (s t : Fin 3) (st : s≠t)
    (approx : ∀η>0,∃ (r : B→ℝ) (A : Finset (Fin m→Fin 3×B)), (∀x,0≤r x) ∧ (∑x,r x)=1 ∧
      (∑z∈univ\A,weight (decorate (law (concordant f) (discordant f) s) r) z≤δ+η) ∧
      (∑z∈A,weight (decorate (law (concordant f) (discordant f) t) r) z≤δ+η)) :
    log (1/(4*δ))/(4*f^2)≤m := by
  have fpos := hf.1
  have hq : 0≤discordant f := by unfold discordant; positivity
  have hp : 0≤concordant f := by
    unfold concordant discordant
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr fpos.le)]
  let Z := affinity (concordant f) (discordant f)
  have hZ : (Z^m)^2 ≤ 4*δ := by
    by_contra! bad
    let η := ((Z^m)^2-4*δ)/8
    obtain ⟨r,A,rp,nr,eP,eQ⟩ := approx η (by dsimp [η]; linarith)
    have h := decorated_lower hp hq (by unfold concordant; ring) r rp nr m s t st A eP eQ
    change (Z^m)^2≤4*(δ+η) at h
    dsimp [η] at h; linarith
  have B := pow_le_pow_left₀ (Real.exp_pos _).le (msc_affinity_lower hf) m
  have L := (sq_le_sq₀ (pow_nonneg (Real.exp_pos _).le _) ((pow_nonneg (Real.exp_pos _).le _).trans B)).mpr B
  have eq : (Real.exp (-2*f^2)^m)^2=Real.exp (-4*m*f^2) := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [eq] at L
  have logbound := Real.log_le_log (Real.exp_pos _) (L.trans hZ)
  rw [Real.log_exp] at logbound
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,div_le_iff₀ (by positivity : 0<4*f^2)]
  linarith

end NJst.Quartet
