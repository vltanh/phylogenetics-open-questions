module

public import RTDMosaic.BudgetDefs
public import RTDMosaic.Decoded

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

variable {A : Type*} [DecidableEq A] {n r t : ℕ} {x z : ℕ → A}

theorem runs_same (hs : z n = z (n+1)) :
    Runs (n+1) r t z ↔ Runs n r (t-1) z := by
  rw [Runs,Runs,switches_succ,ite_eq_left hs]
  have he : ∀ b ∈ switches n z, b+t ≤ n+1+1 ↔ b+(t-1) ≤ n+1 := by
    intro b hb
    have := ((mem_switches _ _ _).mp hb).1.2
    omega
  constructor
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨by omega,fun b hb => ⟨(h₁ b hb).1,(he b hb).mp (h₁ b hb).2⟩,h₂⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨by omega,fun b hb => ⟨(h₁ b hb).1,(he b hb).mpr (h₁ b hb).2⟩,h₂⟩

theorem runs_jump (hs : z n ≠ z (n+1)) :
    Runs (n+1) r t z ↔ t ≤ 1 ∧ Runs n r r z := by
  rw [Runs,Runs,switches_succ,ite_eq_right hs]
  have hi := mem_insert_self (n+1) (switches n z)
  constructor
  · rintro ⟨_,h₁,h₂⟩
    have h := h₁ (n+1) hi
    refine ⟨by omega,h.1,?_,fun b hb d hd => h₂ b (mem_insert_of_mem hb) d (mem_insert_of_mem hd)⟩
    intro b hb
    have := ((mem_switches _ _ _).mp hb).1.2
    exact ⟨(h₁ b (mem_insert_of_mem hb)).1,
      h₂ b (mem_insert_of_mem hb) _ hi (by omega)⟩
  · rintro ⟨ht,h,h₁,h₂⟩
    refine ⟨by omega,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ⟨h,by omega⟩
      · have := ((mem_switches _ _ _).mp hb).1.2
        exact ⟨(h₁ b hb).1,by omega⟩
    · intro b hb d hd hlt
      rcases mem_insert.mp hb with rfl|hb
      · rcases mem_insert.mp hd with rfl|hd
        · omega
        · have := ((mem_switches _ _ _).mp hd).1.2
          omega
      · rcases mem_insert.mp hd with rfl|hd
        · exact (h₁ b hb).2
        · exact h₂ b hb d hd hlt

theorem mismatches_succ (n : ℕ) (x z : ℕ → A) :
    (mismatches (n+1) x z).card = (mismatches n x z).card + charge (x (n+1)) (z (n+1)) := by
  have hn : n+1 ∉ mismatches n x z := by simp [mismatches]
  unfold mismatches at *
  rw [range_add_one, filter_insert,charge]
  split
  · rw [card_insert_of_notMem hn]
  next h => simp [not_not.mp h]

theorem mismatches_congr (n : ℕ) (x y z : ℕ → A) (h : ∀ i ≤ n, y i = z i) :
    mismatches n x y = mismatches n x z := by
  ext i
  simp only [mismatches,mem_filter,mem_range]
  by_cases hi : i ≤ n
  · rw [h i hi]
  · simp [show ¬i<n+1 by omega]

/-- `prop:budget` The reachability recurrence is equivalent to fitting a bounded number of errors with prescribed run constraints. -/
theorem budget_dp (x : ℕ → A) (r n e j t : ℕ) (a : A) :
    reach x r n e j t a ↔ ∃ z, z n = a ∧ (mismatches n x z).card ≤ e ∧
      (switches n z).card = j ∧ Runs n r t z := by
  induction n generalizing e j t a with
  | zero =>
    have he (z : ℕ → A) : (mismatches 0 x z).card = charge (x 0) (z 0) := by
      by_cases h : x 0 = z 0 <;> simp [mismatches,charge,h,Finset.filter_singleton]
    rw [reach]
    constructor
    · rintro ⟨hc,rfl,ht⟩
      exact ⟨fun _ => a,rfl,by rw [he]; exact hc,by simp [switches],
        by simp [Runs,ht,switches]⟩
    · rintro ⟨z,rfl,hc,hj,ht⟩
      rw [he] at hc
      exact ⟨hc,by simpa [switches] using hj.symm,ht.1⟩
  | succ n ih =>
    rw [reach]
    dsimp only
    constructor
    · rintro ⟨hw,h⟩
      have extend (y : ℕ → A) (hy : (mismatches n x y).card ≤ e - charge (x (n+1)) a) :
          ∃ z, z (n+1) = a ∧ z n = y n ∧ (mismatches (n+1) x z).card ≤ e ∧
            switches n z = switches n y := by
        let z := Function.update y (n+1) a
        have h : ∀ i ≤ n, z i = y i :=
          fun i hi => Function.update_of_ne (by omega : i ≠ n+1) a y
        have ha : z (n+1) = a := Function.update_self _ _ _
        refine ⟨z,ha,h n le_rfl,?_,switches_congr n z y h⟩
        rw [mismatches_succ,ha,mismatches_congr n x z y h]
        omega
      rcases h with h|⟨hj,ht,b,hb,h⟩
      · obtain ⟨y,ha,hy,hc,hr⟩ := (ih _ _ _ _).mp h
        obtain ⟨z,hz,hn,hm,he⟩ := extend y hy
        have hza : z n = z (n+1) := hn.trans (ha.trans hz.symm)
        refine ⟨z,hz,hm,?_,(runs_same hza).mpr ?_⟩
        · rw [switches_succ,ite_eq_left hza,he,hc]
        · rw [Runs,he]
          exact hr
      · obtain ⟨y,ha,hy,hc,hr⟩ := (ih _ _ _ _).mp h
        obtain ⟨z,hz,hn,hm,he⟩ := extend y hy
        have hza : z n ≠ z (n+1) := by rw [hn,ha,hz]; exact hb
        refine ⟨z,hz,hm,?_,(runs_jump hza).mpr ⟨ht,?_⟩⟩
        · rw [switches_succ,ite_eq_right hza,he,card_insert_of_notMem
            (by simp [mem_switches]),hc,Nat.sub_add_cancel hj]
        · rw [Runs,he]
          exact hr
    · rintro ⟨z,rfl,hm,hj,hr⟩
      rw [mismatches_succ] at hm
      rw [switches_succ] at hj
      refine ⟨by omega,?_⟩
      by_cases hs : z n = z (n+1)
      · rw [ite_eq_left hs] at hj
        exact Or.inl ((ih _ _ _ _).mpr ⟨z,hs,by omega,hj,(runs_same hs).mp hr⟩)
      · rw [ite_eq_right hs,card_insert_of_notMem (by simp [mem_switches])] at hj
        obtain ⟨ht,hr'⟩ := (runs_jump hs).mp hr
        exact Or.inr ⟨by omega,ht,z n,hs,(ih _ _ _ _).mpr ⟨z,rfl,by omega,by omega,hr'⟩⟩

end RTDMosaic
