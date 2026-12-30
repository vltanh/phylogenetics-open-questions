module
public import ColdLimit

@[expose] public noncomputable section
namespace NeighborGradient
open Finset DecoderFibres.NJ
variable {ι : Type*}

/-- Exact NJ with uniform choice among all Q-criterion minimizers. -/
def hardWalk (reward : List Pair→ℝ) : ℕ→List Pair→List ℕ→ℕ→Table ℝ→ℝ
  | 0,rev,_,_,_ => reward rev.reverse
  | k+1,rev,live,u,d =>
    let s := (pairs live).toFinset
    if s.Nonempty then uniform (best s (score live d))
      (fun p=>hardWalk reward k (p::rev) (next live p u) (u+1) (reduce d p u))
    else reward rev.reverse

/-- The largest single-step probability bound is only needed at prefixes of
hard NJ traces. The other branches can carry arbitrary scores in the given range. -/
def RiskBound (β ε : ℝ) : ℕ→List ℕ→ℕ→Table ℝ→Prop
  | 0,_,_,_ => True
  | k+1,live,u,d =>
    let s := (pairs live).toFinset
    s.Nonempty → badMass s β (score live d)≤ε ∧
      ∀ p∈best s (score live d), RiskBound β ε k (next live p u) (u+1) (reduce d p u)

theorem walk_bounds (β lo hi : ℝ) (reward : List Pair→ℝ)
    (range : ∀ tr,lo≤reward tr ∧ reward tr≤hi) (k rev live u d) :
    lo≤walk β reward k rev live u d ∧ walk β reward k rev live u d≤hi := by
  induction k generalizing rev live u d with
  | zero => exact range _
  | succ k ih =>
    simp only [walk]
    split_ifs with h
    · exact mix_mem_bounds _ _ _ _ h (fun p _=>ih _ _ _ _)
    · exact range _

theorem uniform_error (s : Finset ι) (h:s.Nonempty) (f g : ι→ℝ) (e : ℝ)
    (bound : ∀ i∈s,|f i-g i|≤e) : |uniform s f-uniform s g|≤e := by
  have range := uniform_bounds s h (fun i=>f i-g i) (fun i hi=>abs_le.mp (bound i hi))
  rw [←abs_le] at range
  simpa only [uniform,sum_sub_distrib,sub_div] using range

/-- Nonasymptotic total-variation estimate, expressed for any bounded terminal
statistic. In particular take the indicator of any set of output topologies. -/
theorem soft_hard_bound (β ε lo hi : ℝ) (ep : 0≤ε) (lh : lo≤hi) (reward : List Pair→ℝ)
    (range : ∀ tr,lo≤reward tr ∧ reward tr≤hi) (k rev live u d)
    (cert : RiskBound β ε k live u d) :
    |walk β reward k rev live u d-hardWalk reward k rev live u d|≤(hi-lo)*k*ε := by
  induction k generalizing rev live u d with
  | zero => simp [walk,hardWalk]
  | succ k ih =>
    simp only [walk,hardWalk]
    split_ifs with h
    · let s := (pairs live).toFinset
      let q := score live d
      let f (p:Pair) := walk β reward k (p::rev) (next live p u) (u+1) (reduce d p u)
      let g (p:Pair) := hardWalk reward k (p::rev) (next live p u) (u+1) (reduce d p u)
      let G:=best s q
      obtain ⟨localRisk,sub⟩ := cert h
      have first := mix_hard_error s h β q f (fun p _=>walk_bounds β lo hi reward range _ _ _ _ _)
      have second := uniform_error G (best_nonempty _ _ h) f g ((hi-lo)*k*ε)
        (fun p hp=>ih _ _ _ _ (sub p hp))
      have step := mul_le_mul_of_nonneg_left localRisk (sub_nonneg.mpr lh)
      change |mix s β q f-uniform G g|≤_
      have tri := abs_sub_le (mix s β q f) (uniform G f) (uniform G g)
      push_cast
      change (hi-lo)*badMass s β q≤_ at step
      linarith
    · simp only [sub_self,abs_zero]; positivity

/-- Verifiable score-margin certificate, only along greedy branches. -/
def Margin (B : ℕ) (δ : ℝ) : ℕ→List ℕ→ℕ→Table ℝ→Prop
  | 0,_,_,_ => True
  | k+1,live,u,d =>
    let s := (pairs live).toFinset
    let q := score live d
    s.Nonempty → (s\best s q).card≤B ∧
      (∀ i∈s\best s q, ∀ a∈best s q, δ≤q i-q a) ∧
      ∀ p∈best s q, Margin B δ k (next live p u) (u+1) (reduce d p u)

theorem margin_risk (β δ : ℝ) (pos : 0≤β) (B k live u d)
    (cert : Margin B δ k live u d) : RiskBound β (B*Real.exp (-β*δ)) k live u d := by
  induction k generalizing live u d with
  | zero => trivial
  | succ k ih =>
    intro h
    obtain ⟨size,gap,sub⟩ := cert h
    refine ⟨(badMass_le _ h _ _ pos _ gap).trans ?_,fun p hp=>ih _ _ _ (sub p hp)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (Real.exp_pos _).le

theorem temperature_bound (β δ lo hi : ℝ) (pos : 0≤β) (lh : lo≤hi) (B : ℕ)
    (reward : List Pair→ℝ) (range : ∀ tr,lo≤reward tr ∧ reward tr≤hi)
    (k rev live u d) (cert : Margin B δ k live u d) :
    |walk β reward k rev live u d-hardWalk reward k rev live u d|≤
      (hi-lo)*k*(B*Real.exp (-β*δ)) :=
  soft_hard_bound _ _ _ _ (by positivity) lh reward range _ _ _ _ _ (margin_risk _ _ pos _ _ _ _ _ cert)

end NeighborGradient
