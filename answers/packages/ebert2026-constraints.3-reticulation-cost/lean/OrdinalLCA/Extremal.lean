module

public import OrdinalLCA.Entropy

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

lemma sparse {m s : ℕ} (hm : 4^s ≤ m) : s * blockBound m s ≤ 24*m^2 := by
  have ha : s ≤ 2^s := Nat.lt_two_pow_self.le
  have hb := ha.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) s).trans hm)
  have hc : (s + 2*2^s)^2 ≤ 9*m := by
    calc
      _ ≤ (3*2^s)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9*4^s := by rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have hk : s * (m/s + 1) ≤ 2*m := by
    rw [mul_add, mul_one]
    have := Nat.mul_div_le m s
    omega
  unfold blockBound
  rw [mul_add, ← mul_assoc s (m/s + 1)]
  calc
    _ ≤ m * (2*m) + (2*m) * (9*m + 2*m) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hb) (Nat.mul_le_mul hk (Nat.add_le_add_right hc _))
    _ = _ := by ring

theorem support_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (s : ℕ) (hs : 0 < s)
    (hm : 4^s ≤ modelSize X P) : feasible Q (24 * modelSize X P ^ 2 / s) := by
  obtain ⟨m, G, l, hg, hphy, hb⟩ := block_upper Q E label h s hs
  refine ⟨m, G, l, hg, hphy, hb.trans ?_⟩
  apply (Nat.le_div_iff_mul_le hs).mpr
  rw [mul_comm]
  exact sparse hm

lemma table_cost {s : ℕ} (hs : 6 ≤ s) :
    entropyBound (2*4^s + 1) (4^s * 4^s / (96*s)) < 2^(4^s * 4^s) := by
  have hr : 288*s ≤ 4^s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih => rw [pow_succ]; omega
  let r : ℕ := 4^s
  let T := 2*r + 1 + r*r/(96*s)
  have hr' : 1 ≤ r := by unfold r; omega
  have ht : 2*r + 1 ≤ T := Nat.le_add_right _ _
  have hk : 48*s*T ≤ r*r := by
    have h₁ : 96*s*(2*r+1) ≤ r*r := by
      calc
        _ ≤ 96*s*(3*r) := Nat.mul_le_mul_left _ (by omega)
        _ = 288*s*r := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hr
    have h₂ := Nat.mul_div_le (r*r) (96*s)
    have hh : 96*s*T ≤ r*r + r*r := by
      unfold T
      rw [mul_add]
      exact Nat.add_le_add h₁ h₂
    rw [show 96*s*T = 2*(48*s*T) by ring] at hh
    omega
  have hb : 2*T + 1 ≤ 2^(6*s) := by
    have hlow := (Nat.le_mul_of_pos_left T (by omega : 0 < 48*s)).trans hk
    calc
      _ ≤ 4*(r*r) := by omega
      _ = 2^(2 + 4*s) := by
        unfold r
        rw [pow_add, show 4*s = 2*s + 2*s by omega, pow_add, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  change (2*T+1)^(1+(2*r+1)+6*T) < 2^(r*r)
  refine (Nat.pow_le_pow_left hb _).trans_lt ?_
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ < 6*s*(8*T) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = 48*s*T := by ring
    _ ≤ _ := hk

theorem support_lower (mode : Mode) (s : ℕ) (hs : 6 ≤ s) :
    ∃ A : Square (4^s),
      ¬ feasible (table A mode) (4^s * 4^s / (96*s)) ∧
      feasible (table A mode) (24 * (6*4^s+2)^2 / s) := by
  obtain ⟨A, ha, h⟩ := table_lower _ _ mode (table_cost hs)
  have hp : 0 < s := by omega
  obtain ⟨n, E, l, hg, hphy, hb⟩ := h s hp
  refine ⟨A, ha, n, E, l, hg, hphy, hb.trans ?_⟩
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [mul_comm]
  exact sparse (by omega)

theorem scale_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label)
    (m : ℕ) (hm : 4 ≤ m) (hM : modelSize X P ≤ m) :
    feasible Q (24*m^2 / Nat.log 4 m) := by
  have hs : 0 < Nat.log 4 m :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 4) (by omega : m ≠ 0)).mpr (by simpa using hm)
  obtain ⟨k, G, l, hg, hphy, hb⟩ := block_upper Q E label h (Nat.log 4 m) hs
  refine ⟨k, G, l, hg, hphy, hb.trans ?_⟩
  have hc : blockBound (modelSize X P) (Nat.log 4 m) ≤ blockBound m (Nat.log 4 m) := by
    unfold blockBound
    gcongr
  refine hc.trans ((Nat.le_div_iff_mul_le hs).mpr ?_)
  rw [mul_comm]
  exact sparse (Nat.pow_log_le_self 4 (by omega))

theorem scale_lower (mode : Mode) (m : ℕ) (hm : 6*4^6+2 ≤ m) :
    ∃ (r : ℕ) (A : Square r), 6*r+2 ≤ m ∧ m < 24*r+2 ∧
      ¬ feasible (table A mode) ((m-2)^2 / (55296 * Nat.log 4 m)) ∧
      feasible (table A mode) (24*m^2 / Nat.log 4 m) := by
  let s := Nat.log 4 ((m-2)/6)
  have hp : (m-2)/6 ≠ 0 := by omega
  have hs : 6 ≤ s :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 4) hp).mpr (by omega)
  have hl : s ≤ Nat.log 4 m := Nat.log_mono_right (by omega)
  have h1 : 4^s ≤ (m-2)/6 := Nat.pow_log_le_self 4 hp
  have h2 : (m-2)/6 < 4^s * 4 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨A, ha, hb⟩ := support_lower mode s hs
  refine ⟨4^s, A, by omega, by omega, ?_, ?_⟩
  · rintro ⟨n, E, l, hg, hphy, hc⟩
    refine ha ⟨n, E, l, hg, hphy, hc.trans ?_⟩
    let k := (m-2)^2 / (55296 * Nat.log 4 m)
    have hu : 55296 * Nat.log 4 m * k ≤ (m-2)^2 := Nat.mul_div_le _ _
    have ht : 576 * (k * (96*s)) ≤ 576 * (4^s * 4^s) := by
      calc
        _ = 55296 * s * k := by ring
        _ ≤ 55296 * Nat.log 4 m * k := by gcongr
        _ ≤ (m-2)^2 := hu
        _ ≤ (24 * 4^s)^2 := Nat.pow_le_pow_left (by omega) 2
        _ = _ := by ring
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 96*s)).mpr (by change k * _ ≤ _; omega)
  obtain ⟨n,E,l,hg,_⟩ := hb
  apply scale_upper _ E l hg m (by omega)
  simp [modelSize, Taxa, Side]
  omega

end OrdinalLCA
