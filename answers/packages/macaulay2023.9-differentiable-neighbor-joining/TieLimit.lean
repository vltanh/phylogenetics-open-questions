module
public import HardTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section
namespace NeighborGradient
open Filter Finset DecoderFibres.NJ
open scoped Topology

/-- f(β)=a+o(1/β) in the cold limit. -/
structure FirstOrderLimit (f : ℝ→ℝ) (a : ℝ) : Prop where
  limit : Tendsto f atTop (𝓝 a)
  residual : Tendsto (fun β=>β*(f β-a)) atTop (𝓝 0)

namespace FirstOrderLimit
variable {f g : ℝ→ℝ} {a b : ℝ}

theorem const (a : ℝ) : FirstOrderLimit (fun _=>a) a := ⟨tendsto_const_nhds,by simp⟩

theorem add (hf : FirstOrderLimit f a) (hg : FirstOrderLimit g b) :
    FirstOrderLimit (fun x=>f x+g x) (a+b) := by
  refine ⟨hf.limit.add hg.limit,?_⟩
  have eq (x:ℝ) : x*(f x+g x-(a+b))=x*(f x-a)+x*(g x-b) := by ring
  simp only [eq]; simpa using hf.residual.add hg.residual

theorem neg (hf : FirstOrderLimit f a) : FirstOrderLimit (fun x=> -f x) (-a) := by
  refine ⟨hf.limit.neg,?_⟩
  have eq (x:ℝ) : x*(-f x- -a)= -(x*(f x-a)) := by ring
  simp only [eq]; simpa using hf.residual.neg

theorem sub (hf : FirstOrderLimit f a) (hg : FirstOrderLimit g b) :
    FirstOrderLimit (fun x=>f x-g x) (a-b) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : FirstOrderLimit f a) (hg : FirstOrderLimit g b) :
    FirstOrderLimit (fun x=>f x*g x) (a*b) := by
  refine ⟨hf.limit.mul hg.limit,?_⟩
  have eq (x:ℝ) : x*(f x*g x-a*b)=(x*(f x-a))*g x+a*(x*(g x-b)) := by ring
  simp only [eq]
  simpa using (hf.residual.mul hg.limit).add (hg.residual.const_mul a)

theorem div (hf : FirstOrderLimit f a) (hg : FirstOrderLimit g b)
    (nz : ∀ x,g x≠0) (nb : b≠0) : FirstOrderLimit (fun x=>f x/g x) (a/b) := by
  refine ⟨hf.limit.div hg.limit nb,?_⟩
  have eq (x:ℝ) : x*(f x/g x-a/b)=((x*(f x-a))*b-a*(x*(g x-b)))/(g x*b) := by
    field_simp [nz x,nb]; ring
  simp only [eq]
  simpa [Pi.div_def] using ((hf.residual.mul_const b).sub (hg.residual.const_mul a)).div
    (hg.limit.mul_const b) (mul_ne_zero nb nb)

theorem sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℝ) (v : ι→ℝ)
    (hf : ∀ i∈s,FirstOrderLimit (f i) (v i)) :
    FirstOrderLimit (fun x=>∑ i∈s,f i x) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s fresh ih =>
    simp only [sum_insert fresh]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj=>hf j (mem_insert_of_mem hj)))

theorem gap {g : ℝ} (nonnegative : 0≤g) :
    FirstOrderLimit (fun β=>Real.exp (-β*g)) (if g=0 then 1 else 0) := by
  by_cases zero : g=0
  · subst g; simpa using const 1
  · rw [ite_eq_right zero]
    have p := lt_of_le_of_ne nonnegative (Ne.symm zero)
    refine ⟨Real.tendsto_exp_atBot.comp ?_,?_⟩
    · simpa only [neg_mul,id_eq,Function.comp_def] using
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const p))
    · simpa only [sub_zero,Real.rpow_one,neg_mul,mul_comm g] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 g p

end FirstOrderLimit

private theorem rescale {ι : Type*} (s : Finset ι) (β : ℝ) (q v : ι→ℝ) (a : ι) :
    mix s β q v = (∑ i∈s,Real.exp (-β*(q i-q a))*v i)/(∑ i∈s,Real.exp (-β*(q i-q a))) := by
  have form (i) : boltz β (q i)=boltz β (q a)*Real.exp (-β*(q i-q a)) := by
    unfold boltz; rw [←Real.exp_add]; congr 1; ring
  unfold mix normalizer
  rw [sum_congr rfl (g:=fun i=>boltz β (q a)*(Real.exp (-β*(q i-q a))*v i))
      (fun i _=>by rw [form i,mul_assoc]),sum_congr rfl (fun i _=>form i),←mul_sum,←mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Finite Gibbs averaging preserves f=c+o(1/β) and limits uniformly to
averaging over every minimizing choice. -/
theorem mix_firstOrder {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : s.Nonempty)
    (q : ι→ℝ) (f : ι→ℝ→ℝ) (v : ι→ℝ) (hf : ∀ i∈s,FirstOrderLimit (f i) (v i)) :
    FirstOrderLimit (fun β=>mix s β q (fun i=>f i β)) (uniform (best s q) v) := by
  obtain ⟨a,ha,least⟩ := s.exists_min_image q h
  let w (i:ι) := if q i-q a=0 then (1:ℝ) else 0
  have gw (i) (hi:i∈s) : FirstOrderLimit (fun β=>Real.exp (-β*(q i-q a))) (w i) :=
    FirstOrderLimit.gap (sub_nonneg.mpr (least i hi))
  have one (i) (hi:i∈s) : w i = if i∈best s q then 1 else 0 := by
    have iff : q i-q a=0 ↔ i∈best s q := by
      constructor
      · intro eq
        exact mem_filter.mpr ⟨hi,fun j hj=>by rw [sub_eq_zero.mp eq]; exact least j hj⟩
      · intro mem; exact sub_eq_zero.mpr (le_antisymm ((mem_filter.mp mem).2 a ha) (least i hi))
    simp only [w,iff]
  have cut : s.filter (fun i=>i∈best s q)=best s q := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (filter_subset ..))
  have denom : (∑ i∈s,w i)=((best s q).card:ℝ) := by
    rw [sum_congr rfl (fun i hi=>one i hi),←sum_filter,cut]; simp
  have numer : (∑ i∈s,w i*v i)=∑ i∈best s q,v i := by
    rw [sum_congr rfl (g:=fun i=>if i∈best s q then v i else 0)
      (fun i hi=>by rw [one i hi]; split <;> simp_all),←sum_filter,cut]
  have Z := FirstOrderLimit.sum s _ _ gw
  have N := FirstOrderLimit.sum s _ _ (fun i hi=>(gw i hi).mul (hf i hi))
  have nz (β:ℝ) : (∑ i∈s,Real.exp (-β*(q i-q a)))≠0 := (sum_pos (fun _ _=>Real.exp_pos _) h).ne'
  have pos : (0:ℝ)<(best s q).card := by exact_mod_cast card_pos.mpr (best_nonempty s q h)
  rw [denom] at Z
  rw [numer] at N
  simpa only [rescale s _ _ _ a,uniform] using N.div Z nz pos.ne'

end NeighborGradient
