module

public import BiconvexInput.ScanDefs

@[expose] public section
namespace BiconvexInput
open Finset

theorem missed_change {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k)
    (h : (i,none) ∉ trail σ D) :
    scanValue σ none D = scanValue σ (some i) D := by
  induction D with
  | answer a => rfl
  | ask a s d j next ih =>
    simp only [trail,List.mem_cons,not_or] at h
    have eq : readSlot σ (some i) a s d j = readSlot σ none a s d j := by
      by_cases e : i = a
      · subst a
        cases w : σ i j with
        | none => exact False.elim (h.1 (by simp [w]))
        | some u => simp [readSlot,w,front]
      · simp [readSlot,e]
    rw [scanValue,scanValue,eq]
    exact ih _ h.2

theorem exchange_involutive {k : ℕ} (i : Fin k) (u : Token k) :
    Function.Involutive (exchange i u) := by
  intro σ
  funext a
  ext j
  by_cases e : a = i <;> simp [exchange,e]

theorem exchange_hit {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k) (u : Token k)
    (hit : (i,none) ∈ trail σ D) :
    (i,u) ∈ trail σ D ∨ (i,u) ∈ trail (exchange i u σ) D := by
  induction D with
  | answer a => cases hit
  | ask a s d j next ih =>
    rw [trail,List.mem_cons] at hit
    rw [trail,trail]
    by_cases e : (i,u) = (a,σ a j)
    · exact Or.inl (List.mem_cons.mpr (Or.inl e))
    by_cases m : (i,none) = (a,σ a j)
    · have w := congrArg Prod.fst m
      have y := congrArg Prod.snd m
      change i = a at w
      change none = σ a j at y
      subst a
      right
      apply List.mem_cons.mpr
      left
      simp [exchange,← y]
    have eq : exchange i u σ a j = σ a j := by
      by_cases w : a = i
      · subst a
        simp only [exchange,ite_true,Equiv.trans_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => m (by rw [h])) (fun h => e (by rw [h]))
      · simp [exchange,w]
    have rd : readSlot (exchange i u σ) none a s d j = readSlot σ none a s d j := by
      simp only [readSlot,eq]
    rw [rd]
    rcases ih _ (hit.resolve_left m) with t|t
    · exact Or.inl (List.mem_cons_of_mem _ t)
    · exact Or.inr (List.mem_cons_of_mem _ t)

theorem exchange_bound {k : ℕ} (D : Scan k) (i : Fin k) (u : Token k) :
    (∑ σ : Layout k, seen D σ i none) ≤ 2 * ∑ σ : Layout k, seen D σ i u := by
  let p := Function.Involutive.toPerm (exchange i u) (exchange_involutive i u)
  have eq : (∑ σ : Layout k, seen D (exchange i u σ) i u) =
      ∑ σ : Layout k, seen D σ i u := Equiv.sum_comp p (fun σ => seen D σ i u)
  rw [two_mul]
  conv_rhs => rhs; rw [← eq]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  have h := exchange_hit D σ i u
  unfold seen bit
  split_ifs <;> norm_num
  tauto

theorem exchange_row {k : ℕ} (D : Scan k) (i : Fin k) :
    ((k:ℝ)+2) * (∑ σ : Layout k, seen D σ i none) ≤
      2 * ∑ σ : Layout k, ∑ u : Token k, seen D σ i u := by
  have h := sum_le_sum (s := (univ : Finset (Fin k)))
    (fun j _ => exchange_bound D i (some j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  conv_rhs => rhs; rw [sum_comm,Fintype.sum_option]
  linarith

theorem trail_bound {k : ℕ} (D : Scan k) (σ : Layout k) :
    (∑ i : Fin k, ∑ u : Token k, seen D σ i u) ≤ ((trail σ D).length : ℝ) := by
  classical
  let qs := trail σ D
  have eq : (∑ c : Fin k × Token k, bit (c ∈ qs)) = (qs.toFinset.card : ℝ) := by
    have e : (univ.filter fun c => c ∈ qs) = qs.toFinset := by ext; simp
    have h := sum_boole (R := ℝ) (fun c => c ∈ qs) univ
    rw [e] at h
    rw [← h]
    apply sum_congr rfl
    intro c _
    by_cases hit : c ∈ qs <;> simp [bit,hit]
  rw [Fintype.sum_prod_type] at eq
  change (∑ i : Fin k, ∑ u : Token k, bit ((i,u) ∈ qs)) ≤ (qs.length : ℝ)
  rw [eq]
  exact_mod_cast List.toFinset_card_le qs

theorem layout_bound {k : ℕ} (D : Scan k) :
    ((k:ℝ)+2) * (∑ σ : Layout k, ∑ i, seen D σ i none) ≤
      2 * ∑ σ : Layout k, ((trail σ D).length : ℝ) := by
  have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => exchange_row D i)
  rw [← mul_sum,← mul_sum,sum_comm] at h
  conv_rhs at h => rhs; rw [sum_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun σ _ => trail_bound D σ)) (by norm_num))

end BiconvexInput
