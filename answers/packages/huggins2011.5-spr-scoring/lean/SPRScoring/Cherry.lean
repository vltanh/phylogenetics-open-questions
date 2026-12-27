module
public import SPRScoring.Geometry
@[expose] public noncomputable section
namespace SPRScoring
open Finset SimpleGraph

def shape (a b c d : Fin 5) : Cherries := {{a,b},{c,d}}

def order5 (a b c d : Fin 5) := a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d

instance (a b c d : Fin 5) : Decidable (order5 a b c d) := by
  unfold order5
  infer_instance

theorem ordered {s : Finset (Fin 5)} (h : s.card = 2) :
    ∃ a b, a < b ∧ s = {a,b} := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp h
  rcases n.lt_or_gt with k|k
  · exact ⟨a,b,k,rfl⟩
  exact ⟨b,a,k,pair_comm _ _⟩

theorem encoding {T : Cherries} (v : valid5 T) :
    ∃ a b c d, order5 a b c d ∧ T = shape a b c d := by
  obtain ⟨t,w,n,rfl⟩ := card_eq_two.mp v.1
  have t' : t ∈ ({t,w} : Cherries) := by simp
  have w' : w ∈ ({t,w} : Cherries) := by simp
  have h := v.2.2 t' w' n
  obtain ⟨a,b,l,rfl⟩ := ordered (v.2.1 t t')
  obtain ⟨c,d,r,rfl⟩ := ordered (v.2.1 w w')
  simp only [disjoint_insert_left,mem_insert,mem_singleton,disjoint_singleton_left] at h
  by_cases e : a < c
  · exact ⟨a,b,c,d,by unfold order5;omega,rfl⟩
  exact ⟨c,d,a,b,by unfold order5;omega,pair_comm _ _⟩

theorem risk_start : risk5 start5 = 32 := by decide +kernel

def cases5 (T : Cherries) : Prop :=
  ((start5 ∩ T).card = 1 → dist5 T start5 = 6 ∧ dist5 T target5 = 14) ∧
  (T = start5 ∨ T = target5 ∨
    (dist5 T start5 = 6 ∧ dist5 T target5 = 14) ∨
    (dist5 T start5 = 14 ∧ dist5 T target5 = 6) ∨
    (14 ≤ dist5 T start5 ∧ 14 ≤ dist5 T target5))

instance (T : Cherries) : Decidable (cases5 T) := by unfold cases5;infer_instance

set_option maxHeartbeats 900000 in
theorem five_table : ∀ a b c d : Fin 5, order5 a b c d → cases5 (shape a b c d) := by
  decide +kernel

theorem five_cases (T : Cherries) (h : valid5 T) : cases5 T := by
  obtain ⟨a,b,c,d,u,rfl⟩ := encoding h
  exact five_table a b c d u

theorem risk_expand (T : Cherries) : risk5 T = dist5 T start5 + 2*dist5 T target5 := by
  unfold risk5 dist5
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem strictTrap :
    risk5 start5 = 32 ∧
    (∀ T : Cherries, valid5 T → (start5 ∩ T).card = 1 → risk5 T = 34) ∧
    risk5 neighbor5 = 26 := by
  refine ⟨risk_start,fun T h k => ?_,by decide +kernel⟩
  obtain ⟨a,b⟩ := (five_cases T h).1 k
  rw [risk_expand,a,b]
  norm_num

theorem values5 (w : ℝ) :
    loss5 w start5 = 16*w ∧ loss5 w neighbor5 = 14+6*w ∧ loss5 w target5 = 16 := by
  have facts : dist5 start5 start5 = 0 ∧ dist5 start5 target5 = 16 ∧
      dist5 neighbor5 start5 = 14 ∧ dist5 neighbor5 target5 = 6 ∧
      dist5 target5 start5 = 16 ∧ dist5 target5 target5 = 0 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := facts
  norm_num [loss5,a,b,c,d,e,f,mul_comm]

theorem weightedTrap (w : ℝ) (hw : 1 < w) (T : Cherries) (v : valid5 T) :
    (T ≠ target5 → loss5 w target5 < loss5 w T) ∧
    ((start5 ∩ T).card = 1 → (loss5 w start5 < loss5 w T ↔ w < 3)) ∧
    (T ≠ target5 → T ≠ start5 → loss5 w neighbor5 ≤ loss5 w T) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) := by
  obtain ⟨a,b,c⟩ := values5 w
  obtain ⟨m,k⟩ := five_cases T v
  have l (t : T ≠ target5) (s : T ≠ start5) : loss5 w neighbor5 ≤ loss5 w T := by
    rw [b]
    unfold loss5
    rcases k with g|g|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · contradiction
    · contradiction
    · rw [i,j];push_cast;linarith
    · rw [i,j];push_cast;linarith
    have i' : 14 ≤ (dist5 T start5 : ℝ) := by exact_mod_cast i
    have j' : 14 ≤ (dist5 T target5 : ℝ) := by exact_mod_cast j
    nlinarith
  refine ⟨?_,?_,l,by rw [a,b];constructor <;> intro <;> linarith⟩
  · intro t
    by_cases s : T = start5
    · rw [s,c,a];linarith
    linarith [l t s]
  intro r
  obtain ⟨i,j⟩ := m r
  rw [a,loss5,i,j]
  push_cast
  constructor <;> intro <;> linarith

end SPRScoring
