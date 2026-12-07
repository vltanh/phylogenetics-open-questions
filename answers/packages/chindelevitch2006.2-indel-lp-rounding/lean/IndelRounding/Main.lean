module
public import IndelRounding.Defs

public section

namespace IndelRounding

theorem mismatch_capacity (P : Instance) (Q : Fractional P) (hQ : Q.Base)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges) (i : Site P.width) :
    max (Q.x e.2 i - Q.x e.1 i) 0 ≤ Q.u e false i ∧
      max (Q.x e.1 i - Q.x e.2 i) 0 ≤ Q.u e true i := by
  obtain ⟨_, _, _, _, state⟩ := hQ
  obtain ⟨hp, _, _, _, _, _, hp'⟩ := state e he false i
  obtain ⟨hm, _, _, _, _, _, hm'⟩ := state e he true i
  simp only [Bool.false_eq_true, ↓reduceIte] at hp' hm'
  constructor
  · exact max_le (by linarith [hp'.1]) hp
  · exact max_le (by linarith [hm'.1]) hm

theorem printed_infeasible (P : Instance) (i : Site P.width) (hi : RealSite i)
    (a b : Fin P.tree.order) (ha : P.tree.Leaf a) (hb : P.tree.Leaf b)
    (hd : P.observations a i ≠ P.observations b i) :
    ¬ ∃ Q : Fractional P, Q.Printed := by
  rintro ⟨Q, hQ⟩
  obtain ⟨_, leaf, _, _, state⟩ := hQ.1
  have memory (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
      (d : Direction) (j : Site P.width) : Q.v e d j = 0 := by
    have bounded (n : ℕ) (h : n < P.width + 2) : Q.v e d ⟨n,h⟩ = 0 := by
      induction n with
      | zero => exact (state e he d ⟨0,h⟩).2.2.2.2.2.1 rfl
      | succ n ih =>
          have ⟨_, _, _, _, hw, _, lower⟩ :=
            hQ.2 e he d ⟨n+1,h⟩ (Nat.zero_lt_succ _)
          have hp : previous (⟨n+1,h⟩ : Site P.width) = ⟨n, by omega⟩ := by
            apply Fin.ext
            simp [previous]
          rw [hp, ih (by omega)] at hw lower
          exact le_antisymm (by linarith) (state e he d ⟨n+1,h⟩).2.1
    exact bounded j.val j.isLt
  have edge (u v : Fin P.tree.order) (he : (u,v) ∈ P.tree.edges) : Q.x u i = Q.x v i := by
    obtain ⟨hp, hm⟩ := mismatch_capacity P Q hQ.1 (u,v) he i
    have bound (d : Direction) : Q.u (u,v) d i ≤ 0 := by
      have h := (hQ.2 (u,v) he d i hi.1).1
      rwa [memory (u,v) he d i] at h
    have hp' := (le_max_left _ _).trans (hp.trans (bound false))
    have hm' := (le_max_left _ _).trans (hm.trans (bound true))
    linarith
  have root (v : Fin P.tree.order) : Q.x P.tree.root i = Q.x v i := by
    have path := P.tree.connected v
    induction path with
    | refl => rfl
    | tail _ he ih => exact ih.trans (edge _ _ he)
  have hx := (root a).symm.trans (root b)
  rw [leaf a i ha hi, leaf b i hb hi] at hx
  cases hA : P.observations a i <;> cases hB : P.observations b i <;>
    simp_all [bit]

theorem opening_telescope {L : ℕ} (V W : Site L → ℝ)
    (hstep : ∀ i : Site L, 0 < i.val → V i ≤ V (previous i) + W i)
    (a i : Site L) (hai : a ≤ i) :
    V i ≤ V a + openingBudget W a.val i.val := by
  have empty (n : ℕ) (hn : n ≤ a.val) : openingBudget W a.val n = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    omega
  have bound (n : ℕ) (hn : n < L + 2) (ha : a.val ≤ n) :
      V ⟨n, hn⟩ ≤ V a + openingBudget W a.val n := by
    induction n with
    | zero =>
        have h : (⟨0, hn⟩ : Site L) = a := Fin.ext (by change 0 = a.val; omega)
        rw [h, empty 0 (Nat.zero_le _), add_zero]
    | succ n ih =>
        let j : Site L := ⟨n+1, hn⟩
        by_cases he : a.val = n+1
        · have ha' : j = a := Fin.ext he.symm
          change V j ≤ V a + openingBudget W a.val (n+1)
          rw [ha', empty _ (by omega), add_zero]
        · have hprev : previous j = ⟨n, by omega⟩ := by apply Fin.ext; simp [previous, j]
          have hs := hstep j (Nat.zero_lt_succ n)
          rw [hprev] at hs
          have hprevBound := ih (by omega) (by omega)
          have split :
              (Finset.univ.filter fun t : Site L => a.val < t.val ∧ t.val ≤ n+1) =
                insert j (Finset.univ.filter fun t : Site L => a.val < t.val ∧ t.val ≤ n) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            rw [Fin.ext_iff]
            change a.val < t.val ∧ t.val ≤ n+1 ↔ t.val = n+1 ∨ a.val < t.val ∧ t.val ≤ n
            omega
          have hj : j ∉ Finset.univ.filter (fun t : Site L => a.val < t.val ∧ t.val ≤ n) := by
            simp [j]
          change V j ≤ V a + openingBudget W a.val (n+1)
          unfold openingBudget at hprevBound ⊢
          rw [split, Finset.sum_insert hj]
          linarith
  exact bound i.val i.isLt hai

theorem anchor_memory_zero (P : Instance) (Q : Fractional P) (hQ : Q.Corrected)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
    (a : Site P.width) (ha : P.Forced a e.1) (hb : P.Forced a e.2)
    (d : Direction) : Q.v e d a = 0 := by
  obtain ⟨_, _, forced, anchor, state⟩ := hQ.1
  obtain ⟨_, hn, _, _, _, hz, hu⟩ := state e he d a
  by_cases h0 : a.val = 0
  · exact hz h0
  have hnot : 0 < a.val := Nat.pos_of_ne_zero h0
  have hu' := (hQ.2 e he d a hnot).2.2.2.1
  have hanchor := (anchor e he a).2.1
  have ha' := forced e.1 a ha
  have hb' := forced e.2 a hb
  rw [ha', hb'] at hu hanchor
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_self] at hu <;>
    have := hu.2 <;> linarith

theorem anchor_bound (P : Instance) (Q : Fractional P) (hQ : Q.Corrected)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
    (a i : Site P.width) (hBefore : a < i)
    (hA : P.Forced a e.1) (hB : P.Forced a e.2) :
    |Q.x e.1 i - Q.x e.2 i| ≤ Q.u e false i + Q.u e true i ∧
      Q.u e false i + Q.u e true i ≤
        ∑ j ∈ (Finset.univ.filter fun j : Site P.width => a < j ∧ j ≤ i),
          (Q.w e false j + Q.w e true j) := by
  obtain ⟨hp, hm⟩ := mismatch_capacity P Q hQ.1 e he i
  have hpn := (le_max_right _ _).trans hp
  have hmn := (le_max_right _ _).trans hm
  constructor
  · apply abs_le.mpr
    have hx := (le_max_left _ _).trans hp
    have hy := (le_max_left _ _).trans hm
    constructor <;> linarith
  have receipt (d : Direction) : Q.u e d i ≤ openingBudget (Q.w e d) a.val i.val := by
    have step (j : Site P.width) (hj : 0 < j.val) :
        Q.v e d j ≤ Q.v e d (previous j) + Q.w e d j := by
      have h := (hQ.2 e he d j hj).2.2.2.2.2.2
      linarith
    have h := opening_telescope (Q.v e d) (Q.w e d) step a i hBefore.le
    rw [anchor_memory_zero P Q hQ e he a hA hB d, zero_add] at h
    have hi : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hBefore
    exact (hQ.2 e he d i hi).1.trans h
  rw [Finset.sum_add_distrib]
  exact add_le_add (receipt false) (receipt true)

end IndelRounding
