module
public import TreeChoice.Patterns
public import TreeChoice.Cross
public import TreeChoice.Parity
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

theorem four (p q : Profile) (a b c d t : ℝ)
    (he : hamming p = hamming q) (hs : sites p = sites q) (small : sites p ≤ 4)
    (i : Fin 3) :
    leader (votes p a b c d t) i ↔ leader (votes q a b c d t) i := by
  have same : leader (votes (odds 0) a b c d t) i ↔
      leader (votes (evens 0) a b c d t) i := by
    simp only [leader, parity, add_le_add_iff_right]
  rcases short_fiber p q he hs small with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact same.symm
  · exact same

theorem extra (k : ℕ) (z : ℝ) (i : Fin 3) :
    tiedScore k z i = tiedScore 0 z i * model i (1/2) (1/2) (-z) (-z) (1/2) ^ k := by
  unfold tiedScore winner
  rw [even_score k,odd_score k,add_mul]

theorem crossing (k : ℕ) (pos : 0 < k) :
    ∃ z ∈ Set.Ioo (1/2:ℝ) 1, tiedScore k z 1 = tiedScore k z 0 := by
  have lo : tiedScore k (1/2) 1 < tiedScore k (1/2) 0 := by
    rw [extra,extra k _ 0]
    have eq : tiedScore 0 (1/2) 0 = tiedScore 0 (1/2) 1 := by
      norm_num [tiedScore,winner,votes,evens,odds,model,cherry]
    rw [eq]
    have h := advantage (1/2) ⟨le_rfl,by norm_num⟩
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h.2 h.1.le pos.ne')
      (by norm_num [tiedScore,winner,votes,evens,odds,model,cherry])
  have hi : tiedScore k 1 0 < tiedScore k 1 1 := by
    rw [extra,extra k _ 1]
    have eq : tiedScore 0 1 0 = 0 := by norm_num [tiedScore,winner,votes,evens,odds,model,cherry]
    rw [eq,zero_mul]
    exact mul_pos (by norm_num [tiedScore,winner,votes,evens,odds,model,cherry])
      (pow_pos (advantage 1 ⟨by norm_num,le_rfl⟩).1 _)
  have cont := (smooth k 1).sub (smooth k 0)
  obtain ⟨z,hz,eq⟩ := intermediate_value_Ioo (show (1/2:ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨sub_neg.mpr lo,sub_pos.mpr hi⟩)
  exact ⟨z,hz,sub_eq_zero.mp eq⟩


theorem shift (k : ℕ) (z : ℝ) (i : Fin 3) :
    winner z (odds k) i = winner z (evens k) i +
      parityGap (1/2) (1/2) z z (1/2) * model i (1/2) (1/2) (-z) (-z) (1/2) ^ k := by
  unfold winner
  rw [odd_score,even_score,parity,add_mul]

theorem longer (k : ℕ) (pos : 0 < k) :
    ∃ z ∈ Set.Ioo (1/2:ℝ) 1,
      ∀ i, ¬ (leader (winner z (evens k)) i ∧ leader (winner z (odds k)) i) := by
  obtain ⟨z,hz,eq⟩ := crossing k pos
  have fac : 0 < parityGap (1/2) (1/2) z z (1/2) := by
    have zz : 0 < z := lt_trans (by norm_num) hz.1
    have s : 0 < 1-z^2 := by nlinarith [hz.2]
    norm_num [parityGap]
    positivity
  have h := advantage z ⟨hz.1.le,hz.2.le⟩
  have strict := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h.2 h.1.le pos.ne') fac
  unfold tiedScore at eq
  have comp : winner z (evens k) 0 < winner z (evens k) 1 ∧
      winner z (odds k) 1 < winner z (odds k) 0 := by
    constructor <;> linarith only [strict,eq,shift k z 0,shift k z 1]
  refine ⟨z,hz,?_⟩
  rintro i ⟨first,last⟩
  fin_cases i
  · exact comp.1.not_ge (first 1)
  · exact comp.2.not_ge (last 0)
  · exact (show winner z (odds k) 2 < winner z (odds k) 0 by rw [← (second z k).2]; exact comp.2).not_ge
      (last 0)

theorem threshold (n : ℕ) :
    n ≤ 4 ↔ ∀ (p q : Profile), sites p = n → sites q = n → hamming p = hamming q →
      ∀ a b c d t : ℝ, (∀ x ∈ [a,b,c,d,t], x ∈ Set.Ioo (0:ℝ) 1) →
        ∃ i, leader (votes p a b c d t) i ∧ leader (votes q a b c d t) i := by
  constructor
  · intro hn p q hp hq eq a b c d t _
    obtain ⟨i,_,hi⟩ := exists_max_image univ (votes p a b c d t) univ_nonempty
    have win : leader (votes p a b c d t) i := fun j => hi _ (mem_univ j)
    exact ⟨i,win,(four p q _ _ _ _ _ eq (hp.trans hq.symm) (hp ▸ hn) i).mp win⟩
  intro h
  by_contra! hn
  let k := n-4
  obtain ⟨z,hz,bad⟩ := longer k (by unfold k; omega)
  obtain ⟨e,o,eq⟩ := trade k
  have hit : k+4 = n := by unfold k; omega
  obtain ⟨i,good⟩ := h _ _ (e.trans hit) (o.trans hit) eq (1/2) (1/2) z z (1/2) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl) <;> constructor <;> linarith [hz.1,hz.2])
  exact bad i good

end TreeChoice
