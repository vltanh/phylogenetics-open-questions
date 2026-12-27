module

public import DisplayedAssignment.Risk

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem ordered_mass {A : Type} [Fintype A] [Nonempty A] (n : ℕ)
    (row : Fin n → (Fin n → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u v, (∀ j, j < i → u j = v j) → row i u = row i v) :
    ∑ u, ∏ i, row i u (u i) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let ext := fun (a : A) (u : Fin n → A) => Fin.cons (α := fun _ => A) a u
    let v : Fin (n + 1) → A := fun _ => Classical.choice inferInstance
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A)), Fintype.sum_prod_type,
      ← ht 0 v]
    refine sum_congr rfl fun a _ => ?_
    let sub := fun (i : Fin n) (u : Fin n → A) => row i.succ (ext a u)
    have hi : ∑ u, ∏ i, sub i u (u i) = 1 := by
      apply ih sub (fun i u => ht i.succ _)
      intro i u w h
      apply hc
      intro j hj
      cases j using Fin.cases with
      | zero => simp [ext]
      | succ j =>
        simp only [ext, Fin.cons_succ]
        exact h _ (Fin.succ_lt_succ_iff.mp hj)
    calc
      _ = ∑ u, row 0 v a * ∏ i, sub i u (u i) := by
        refine sum_congr rfl fun u _ => ?_
        change (∏ i, row i (ext a u) (ext a u i)) = _
        rw [Fin.prod_univ_succ, hc 0 (ext a u) v (by simp)]
        simp [ext, sub]
      _ = _ := by rw [← mul_sum, hi, mul_one]

theorem alignment_total {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
    (v n : ℕ) (row : Fin v → (Fin v → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u w, (∀ j, j < i → u j = w j) → row i u = row i w)
    (report : (Fin v → A) → Ω) :
    ∑ x : Fin n → Ω, alignment (fun t u => report u = x t)
      (fun u i => row i u (u i)) = 1 := by
  let p := fun o => ∑ u, if report u = o then ∏ i, row i u (u i) else 0
  have hs : ∑ o, p o = 1 := by
    unfold p
    rw [sum_comm]
    simpa using ordered_mass v row ht hc
  exact columns_total p hs n

theorem varying_reports {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
    (v n : ℕ) (row : Fin v → (Fin v → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u w, (∀ j, j < i → u j = w j) → row i u = row i w)
    (report : Fin n → (Fin v → A) → Ω) :
    ∑ x : Fin n → Ω, alignment (fun t u => report t u = x t)
      (fun u i => row i u (u i)) = 1 := by
  let p := fun t o => ∑ u, if report t u = o then ∏ i, row i u (u i) else 0
  have hs (t) : ∑ o, p t o = 1 := by
    unfold p
    rw [sum_comm]
    simpa using ordered_mass v row ht hc
  change ∑ x : Fin n → Ω, ∏ i, p i (x i) = 1
  rw [← Fintype.prod_sum p]
  simp [hs]

theorem simultaneous {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (bad : I → Ω → Prop) (error : Ω → Prop)
    (he : ∀ x, error x → ∃ i, bad i x) (α : I → ℝ) (hs : ∀ i, chance p (bad i) ≤ α i) :
    chance p error ≤ ∑ i, α i := by
  calc
    _ ≤ ∑ i, chance p (bad i) := by
      unfold chance
      rw [sum_comm (s := (univ : Finset I))]
      refine sum_le_sum fun x _ => ?_
      have hn (i : I) (_ : i ∈ univ) : 0 ≤ if bad i x then p x else 0 := by
        split
        exacts [hp x, le_rfl]
      split
      · rename_i hx
        obtain ⟨i, hi⟩ := he x hx
        simpa [hi] using single_le_sum hn (mem_univ i)
      · exact sum_nonneg hn
    _ ≤ _ := sum_le_sum fun i _ => hs i

end DisplayedAssignment
