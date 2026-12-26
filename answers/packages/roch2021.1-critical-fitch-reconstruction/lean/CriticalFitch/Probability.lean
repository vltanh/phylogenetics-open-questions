import CriticalFitch.Defs

namespace CriticalFitch

open scoped BigOperators

theorem joinLaw_ofMessage (θ : ℝ) (a b : Message) :
    joinLaw θ (lawOfMessage a) (lawOfMessage b) = lawOfMessage (combine θ a b) := by
  funext k
  fin_cases k <;>
    norm_num [joinLaw, channel, lawOfMessage, flip, fitch, combine,
      Fin.sum_univ_succ] <;> ring

theorem law_eq_message (θ : ℕ → ℝ) (n : ℕ) (t : Cut) :
    law θ n t = lawOfMessage (message θ n t) := by
  induction t generalizing n with
  | leaf =>
      funext i
      fin_cases i <;> norm_num [law, message, leafLaw, leafMessage, lawOfMessage]
  | fork l r hl hr =>
      simp only [law, message, hl, hr]
      exact joinLaw_ofMessage (θ n) (message θ (n + 1) l) (message θ (n + 1) r)

theorem accuracy_eq_bias (θ : ℕ → ℝ) (n : ℕ) (t : Cut) :
    accuracy θ n t = (1 + (message θ n t).d) / 2 := by
  unfold accuracy
  rw [law_eq_message]
  simp [lawOfMessage]
  ring

theorem triangle_bounds (a : Message) (h : InTriangle a) :
    0 ≤ a.d ∧ a.d ≤ 1 ∧ a.u ≤ 1 := by
  rcases h with ⟨h0, hud, hphys⟩
  constructor
  · linarith
  constructor <;> linarith

theorem lawOfMessage_valid (a : Message) (h : InTriangle a) :
    (∀ i, 0 ≤ lawOfMessage a i) ∧ (∑ i, lawOfMessage a i) = 1 := by
  have hb := triangle_bounds a h
  rcases h with ⟨hu, hud, hphys⟩
  constructor
  · intro i
    fin_cases i <;> simp [lawOfMessage] <;> linarith [hb.1, hb.2.2]
  · norm_num [lawOfMessage, Fin.sum_univ_succ]
    ring

end CriticalFitch
