module
public import CompleteKernel

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
open scoped Classical
variable {X Y:Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

private def countAt (B:Complete X) (e:X≃Y) (t:Option (Tree Y)) : ℕ :=
  ∑q:B.rows,if showsO (q.val.trans e.toEmbedding) t then 1 else 0

private theorem countAt_cast (B:Complete X) (e:X≃Y) (t:Option (Tree Y)) :
    (countAt B e t:ℝ)=points B e t := by simp [countAt,points]

private theorem countAt_le (B:Complete X) (e:X≃Y) (t:Option (Tree Y)) : countAt B e t≤B.rows.card := by
  unfold countAt
  calc
    _ ≤ ∑_q:B.rows, (1:ℕ) := sum_le_sum fun q _=>by split <;> omega
    _ = _ := by simp

abbrev Draw (X:Type*) (h r:ℕ) := (X≃Position h r) × Four (Signs h)

def successfulDraws (B:Complete X) (h r k:ℕ) : Finset (Draw X h r) :=
  univ.filter (fun z=>(B.rows.card:ℝ)/3+k ≤ bestScaffold B z.1 z.2)

theorem sampling_chance (B:Complete X) {h r:ℕ} (hh:0<h) (e₀:X≃Position h r)
    (k:ℕ) (mpos:0<B.rows.card) (hk:(k:ℝ)≤excessBound h) :
    Fintype.card (Draw X h r) ≤ 3*B.rows.card*(successfulDraws B h r k).card := by
  let : Nonempty (Draw X h r) := ⟨(e₀,∅,∅,∅,∅)⟩
  let m:=B.rows.card
  let f (z:Draw X h r) := bestScaffold B z.1 z.2
  let good:=successfulDraws B h r k
  have expectation : (m:ℝ)/3+k≤mean f := by
    rw [mean_prod,←mean_comm]
    exact (show (m:ℝ)/3+k≤m/3+excessBound h by linarith only [hk]).trans (expected_scaffold B hh e₀)
  have integral (z:Draw X h r) : ∃a:ℕ,a≤m ∧ f z=a := by
    let left:=column (coat z.2 : Position h r→Color)
    let right:=diagonal (coat z.2 : Position h r→Color)
    refine ⟨max (countAt B z.1 left) (countAt B z.1 right),max_le (countAt_le ..) (countAt_le ..),?_⟩
    simp only [Nat.cast_max,countAt_cast]; rfl
  have charge (z:Draw X h r) :
      3*f z≤(m:ℝ)+3*k-1+(if z∈good then 3*(m:ℝ) else 0) := by
    obtain ⟨a,ha,eq⟩ := integral z
    split_ifs with hit
    · rw [eq]; have h₁ : (a:ℝ)≤m := by exact_mod_cast ha
      have h₂ : (1:ℝ)≤m := by exact_mod_cast mpos
      linarith only [h₁,h₂,(Nat.cast_nonneg k : (0:ℝ)≤k)]
    · have small : ¬(m:ℝ)/3+k≤f z := by simpa [good,successfulDraws,f,m] using hit
      rw [eq] at small ⊢
      have z₁ : 3*(a:ℝ)<m+3*k := by linarith
      have z₂ : 3*a+1≤m+3*k := by exact_mod_cast (show 3*a<m+3*k by exact_mod_cast z₁)
      have z₃ : 3*(a:ℝ)+1≤m+3*k := by exact_mod_cast z₂
      linarith
  have total := mean_mono charge
  have count : mean (fun z:Draw X h r=>if z∈good then 3*(m:ℝ) else 0)=3*m*good.card/Fintype.card (Draw X h r) := by
    simp [mean,mul_comm,mul_left_comm,mul_assoc]
  rw [mean_mul,mean_add,mean_const,count] at total
  have pos : (0:ℝ)<Fintype.card (Draw X h r) := by positivity
  have gt : (1:ℝ)≤3*m*good.card/Fintype.card (Draw X h r) := by linarith
  exact_mod_cast (show (Fintype.card (Draw X h r):ℝ)≤3*m*good.card by simpa using (le_div_iff₀ pos).mp gt)

end CompleteQuartets
