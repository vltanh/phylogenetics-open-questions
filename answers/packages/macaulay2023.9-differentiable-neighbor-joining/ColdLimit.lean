module
public import TraceSampling

@[expose] public noncomputable section
namespace NeighborGradient
open Finset DecoderFibres.NJ
variable {ι : Type*} [DecidableEq ι]

def best (s : Finset ι) (q : ι→ℝ) := s.filter fun i=>∀ j∈s,q i≤q j

omit [DecidableEq ι] in
theorem best_nonempty (s : Finset ι) (q : ι→ℝ) (h : s.Nonempty) : (best s q).Nonempty := by
  obtain ⟨a,ha,small⟩ := s.exists_min_image q h
  exact ⟨a,mem_filter.mpr ⟨ha,small⟩⟩

private theorem exp_ratio (β a b : ℝ) : boltz β a / boltz β b = Real.exp (-β*(a-b)) := by
  rw [boltz,boltz,←Real.exp_sub]; congr 1; ring

omit [DecidableEq ι] in
theorem bad_prob (s : Finset ι) (β : ℝ) (pos : 0≤β) (q : ι→ℝ)
    (a : ι) (ha : a∈s) (i : ι) (δ : ℝ) (gap : δ≤q i-q a) :
    prob s β q i≤Real.exp (-β*δ) := by
  have low : boltz β (q a) ≤ normalizer s β q :=
    single_le_sum (fun j _=>(Real.exp_pos (-β*q j)).le) ha
  calc
    _ ≤ boltz β (q i)/boltz β (q a) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) low
    _ = _ := exp_ratio _ _ _
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left gap (neg_nonpos.mpr pos))

def uniform (s : Finset ι) (f : ι→ℝ) := (∑ i∈s,f i)/(s.card:ℝ)

def badMass (s : Finset ι) (β : ℝ) (q : ι→ℝ) := ∑ i∈s\best s q,prob s β q i

omit [DecidableEq ι] in
/-- The exact conditional law on minimizing joins is uniform even for β finite. -/
theorem best_center (s : Finset ι) (β : ℝ) (q v : ι→ℝ) (h:s.Nonempty) :
    ∑ i∈best s q, prob s β q i*(v i-uniform (best s q) v)=0 := by
  let G:=best s q
  obtain ⟨a,ha⟩ := best_nonempty s q h
  have same (i) (hi : i∈G) : prob s β q i=prob s β q a := by
    have h1 := mem_filter.mp hi
    have h2 := mem_filter.mp ha
    rw [prob,prob,le_antisymm (h1.2 a h2.1) (h2.2 i h1.1)]
  change ∑ i∈G, prob s β q i*(v i-uniform G v)=0
  rw [sum_congr rfl (g:=fun i=>prob s β q a*(v i-uniform G v))
    (fun i hi=>by rw [same i hi]),←mul_sum,sum_sub_distrib]
  have pos : (G.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr ⟨a,ha⟩).ne'
  simp [uniform,Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀,pos]

omit [DecidableEq ι] in
theorem mix_mem_bounds (s : Finset ι) (β : ℝ) (q v : ι→ℝ) (h:s.Nonempty) {lo hi : ℝ}
    (bounds : ∀ i∈s,lo≤v i ∧ v i≤hi) : lo≤mix s β q v ∧ mix s β q v≤hi := by
  have mono (f g : ι→ℝ) (fg : ∀ i∈s,f i≤g i) : mix s β q f≤mix s β q g := by
    simp only [mix_eq]
    exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (fg i hi) (prob_pos s h β q i).le
  exact ⟨(mix_const s h β lo q).symm.le.trans (mono _ _ fun i hi=>(bounds i hi).1),
    (mono _ _ fun i hi=>(bounds i hi).2).trans (mix_const s h β hi q).le⟩

omit [DecidableEq ι] in
theorem uniform_bounds (s : Finset ι) (h:s.Nonempty) (v : ι→ℝ) {lo hi : ℝ}
    (bounds : ∀ i∈s,lo≤v i ∧ v i≤hi) : lo≤uniform s v ∧ uniform s v≤hi := by
  have e : uniform s v = mix s 0 (fun _=>0) v := by simp [uniform,mix,boltz,normalizer]
  rw [e]; exact mix_mem_bounds _ _ _ _ h bounds

/-- One-step total variation error, with all algebraic and accidental ties retained. -/
theorem mix_hard_error (s : Finset ι) (h:s.Nonempty) (β : ℝ) (q v : ι→ℝ) {lo hi : ℝ}
    (bounds : ∀ i∈s,lo≤v i ∧ v i≤hi) :
    |mix s β q v-uniform (best s q) v| ≤ (hi-lo)*badMass s β q := by
  let G:=best s q
  let c:=uniform G v
  have gsub : G⊆s := filter_subset ..
  have cb := uniform_bounds G (best_nonempty _ _ h) v fun i hi=>bounds i (gsub hi)
  have eq : mix s β q v-c = ∑ i∈s\G,prob s β q i*(v i-c) := by
    have all := Finset.sum_sdiff gsub (f:=fun i=>prob s β q i*(v i-c))
    have cent : ∑ i∈G,prob s β q i*(v i-c)=0 := best_center _ _ _ _ h
    rw [cent,add_zero] at all
    rw [all,mix_eq]
    simp only [mul_sub,sum_sub_distrib,←sum_mul,prob_sum s h,one_mul]
  change |mix s β q v-c|≤_
  rw [eq]
  calc
    _ ≤ ∑ i∈s\G, |prob s β q i*(v i-c)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i∈s\G, (hi-lo)*prob s β q i := by
      apply sum_le_sum
      intro i hi'
      obtain ⟨vlo,vhi⟩ := bounds i (mem_sdiff.mp hi').1
      have dist : |v i-c|≤hi-lo := abs_le.mpr ⟨by dsimp [c]; linarith [cb.2],by dsimp [c]; linarith [cb.1]⟩
      rw [abs_mul,abs_of_pos (prob_pos _ h _ _ _),mul_comm (hi-lo)]
      exact mul_le_mul_of_nonneg_left dist (prob_pos _ h _ _ _).le
    _ = _ := (mul_sum ..).symm

theorem badMass_le (s : Finset ι) (h:s.Nonempty) (β δ : ℝ) (pos:0≤β) (q : ι→ℝ)
    (gap : ∀ i∈s\best s q, ∀ a∈best s q, δ≤q i-q a) :
    badMass s β q ≤ ((s\best s q).card:ℝ)*Real.exp (-β*δ) := by
  obtain ⟨a,ha⟩ := best_nonempty s q h
  have bound := sum_le_sum (s:=s\best s q) (fun i hi=>bad_prob s β pos q a
    (mem_filter.mp ha).1 i δ (gap i hi a ha))
  simpa [badMass] using bound

end NeighborGradient
