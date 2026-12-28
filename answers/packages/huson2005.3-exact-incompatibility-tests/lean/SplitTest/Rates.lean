module

public import SplitTest.DecisionDefs
public import SplitTest.LowerBound
public import SplitTest.Threshold

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {m n : ℕ} {α β δ : ℝ}

theorem chance_compl {A : Type} [Fintype A] {p : A → ℝ} (law : Law p) (B : A → Prop) :
    chance p (fun x => ¬B x) = 1 - chance p B := by
  unfold chance
  trans avg p (fun x => 1 - (if B x then 1 else 0))
  · congr 1
    funext x
    by_cases b : B x <;> simp [b]
  rw [avg_sub,law.const]

theorem binary_sufficient (hm : 0 < m) (hn : 0 < n) (ha : 0 < α) (hb : 0 < β)
    (hd : 0 < δ) (enough : budget (4*m) δ α β ≤ n) :
    Works (binaryTest n m α) δ α β := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have card : Fintype.card (Taxon m) = 4*m := by
    simp [Taxon,Slot,mul_comm]
  have count : (Fintype.card (Taxon m) : ℝ) = 4*m := by exact_mod_cast card
  constructor
  · intro x
    unfold binaryTest
    split <;> norm_num
  intro p law unit
  constructor
  · intro tie
    have l := level_for (X:=corr) hn ha law corr_bounded unit tie
    rw [count] at l
    exact l
  rintro ⟨a,b,c,d,gap⟩
  rw [← card] at enough
  have l := power_for (X:=corr) hn hb hd law corr_bounded unit gap enough
  rw [count,chance_compl (law.sample n)] at l
  exact (sub_le_comm.mp l)

theorem binary_necessary (hm : 0 < m)
    (ha : 0 < α) (sa : α ≤ 1/2) (hb : 0 < β) (sb : β ≤ 1/2)
    (hd : 0 < δ) (sd : δ ≤ 1/128)
    {φ : (Fin n → Pattern m) → ℝ} (test : Works φ δ α β) :
    demand m (32*δ) α β ≤ n := by
  have sparse : Sparse (32*δ) 0 := ⟨by positivity,by linarith,le_rfl,sq_nonneg _⟩
  have null := star_null m
  refine necessary hm sparse ha sa hb sb test.1
    ((test.2 _ null.1 null.2.1).1 null.2.2) ?_
  intro j
  obtain ⟨law,unit,gap⟩ := change_margin sparse j
  rw [show 32 * δ / 32 = δ by ring] at gap
  exact (test.2 _ law unit).2 ⟨_,_,_,_,gap⟩

end SplitTest
