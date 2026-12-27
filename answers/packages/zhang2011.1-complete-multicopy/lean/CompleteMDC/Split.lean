module
public import CompleteMDC.Charge
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem sameSize (n a : ℝ) (hn : 1024 ≤ n) (ha : 0 < a) :
    target n a + target n a + cost n (a+a) - target n (a+a) = 0 := by
  rw [localCost n a a hn ha ha]
  simp [entropy]

theorem obstacle (n a b : ℝ) (hn : 1024 ≤ n) (hb : 0 < b) (order : b ≤ a)
    (step : a = b ∨ b+1 ≤ a) (cap : a+b ≤ 2*n)
    (p q : ℕ) (v w : ℝ) (h : admissible n a p v) (g : admissible n b q w)
    (bad : ¬tight p q a b) :
    margin n ≤ target n a + target n b + cost n (a+b) - target n (a+b) +
      penalty n a v + penalty n b w := by
  have bg := smallPenalty n b hn hb.le (by linarith) q w g
  have hi := globalScale n a b hn hb order cap
  rcases step with eq|diff
  · subst b
    have ag := smallPenalty n a hn hb.le (by linarith) p v h
    rw [sameSize n a hn hb,zero_add]
    by_cases e : p = 0
    · have u : q ≠ 0 := fun f => bad ⟨rfl,e,f⟩
      exact (bg.2 u).trans (le_add_of_nonneg_left ag.1)
    exact (ag.2 e).trans (le_add_of_nonneg_right bg.1)
  rcases le_or_gt a n with ha|ha
  · have ag := smallPenalty n a hn (hb.le.trans order) ha p v h
    linarith only [hi,ag.1,bg.1,gapOne n a b hn diff]
  linarith only [hi,bg.1,largePenalty n a b hn ha hb diff cap p v h]

theorem split (n : ℝ) (a b : ℕ) (hn : 1024 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (cap : (a:ℝ)+b ≤ 2*n)
    (p q : ℕ) (v w : ℝ) (h : admissible n a p v) (g : admissible n b q w) :
    let d := ideal n a + ideal n b + ((a:ℝ)-1-v) + ((b:ℝ)-1-w) - ideal n ((a:ℝ)+b)
    (a=b ∧ p=0 ∧ q=0 ∧ d=0) ∨ margin n ≤ d := by
  dsimp only
  have e : ideal n a + ideal n b + ((a:ℝ)-1-v) + ((b:ℝ)-1-w) - ideal n ((a:ℝ)+b) =
      target n a + target n b + cost n ((a:ℝ)+b) - target n ((a:ℝ)+b) +
      penalty n a v + penalty n b w := by
    unfold ideal penalty cost nominal
    ring
  rw [e]
  by_cases t : tight p q a b
  · obtain ⟨u,d,f⟩ := t
    have eq : a=b := by exact_mod_cast u
    subst b
    left
    refine ⟨rfl,d,f,?_⟩
    rw [sameSize n a hn (by exact_mod_cast ha),penalty,penalty,h.2.1 d,g.2.1 f]
    ring
  right
  rcases le_total b a with ord|ord
  · apply obstacle n a b hn (by exact_mod_cast hb) (by exact_mod_cast ord) _ cap p q v w h g t
    exact_mod_cast (show a=b ∨ b+1 ≤ a by omega)
  rw [add_comm (a:ℝ) (b:ℝ)] at cap
  have k : (b:ℝ)=a ∨ (a:ℝ)+1 ≤ b := by exact_mod_cast (show b=a ∨ a+1 ≤ b by omega)
  have u : ¬tight q p b a := fun z => t ⟨z.1.symm,z.2.2,z.2.1⟩
  have j := obstacle n b a hn (by exact_mod_cast ha) (by exact_mod_cast ord) k cap q p w v g h u
  rw [add_comm (b:ℝ) (a:ℝ)] at j
  linarith only [j]

end CompleteMDC
