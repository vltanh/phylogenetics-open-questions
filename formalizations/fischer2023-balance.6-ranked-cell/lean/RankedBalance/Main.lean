module
public import RankedBalance.Defs
import all RankedBalance.Defs
public noncomputable section

namespace RankedBalance

private theorem states_zero : states 0 = [([1, 1], [])] := rfl

private theorem states_succ (d : ℕ) :
    states (d + 1) = (states d).flatMap fun st =>
      let a := st.1
      (List.range a.length).map fun i =>
        (a.eraseIdx i ++ [a.length, a.length], st.2 ++ [a[i]?.getD 0]) := rfl

private theorem pool_append (ps : Parents) (r : ℕ) :
    pool (ps ++ [r]) = (pool ps).erase r ++ [(pool ps).length, (pool ps).length] := by
  simp [pool, List.foldl_append]

private theorem stateProperties {d : ℕ} {st : State} (h : st ∈ states d) :
    st.2.length = d ∧ st.1.length = d + 2 ∧ (pool st.2).Perm st.1 ∧
    (∀ i (hi : i < st.2.length), st.2[i] ∈ pool (st.2.take i)) := by
  induction d generalizing st with
  | zero =>
    simp only [states_zero, List.mem_singleton] at h
    subst st
    simp [pool]
  | succ d ih =>
    rw [states_succ, List.mem_flatMap] at h
    obtain ⟨prior, hprior, h⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    simp only [List.getElem?_eq_getElem hi', Option.getD_some]
    obtain ⟨hlen, hpool, hperm, hvalid⟩ := ih hprior
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have he := List.length_eraseIdx_add_one hi'
      omega
    · rw [pool_append, hperm.length_eq]
      exact ((hperm.erase _).trans (List.erase_getElem hi')).append_right _
    · intro j hj
      by_cases hlt : j < prior.2.length
      · simpa [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
          using hvalid j hlt
      · have hj' : j = prior.2.length := by
          simp at hj
          omega
        subst j
        simpa using (hperm.mem_iff.mpr (List.getElem_mem hi'))

private theorem rank_mem {ps : Parents} (hp : valid ps) (i : ℕ) (hi : i < ps.length) :
    ps[i] ∈ pool (ps.take i) := by
  rw [valid, paths, Nat.add_sub_cancel] at hp
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp
  exact (stateProperties hst).2.2.2 i hi

private theorem pool_take_length {ps : Parents} (hp : valid ps) (i : ℕ) (hi : i ≤ ps.length) :
    (pool (ps.take i)).length = i + 2 := by
  induction i with
  | zero => simp [pool]
  | succ i ih =>
    have hlt : i < ps.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, pool_append]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hm := rank_mem hp i hlt
    have he := List.length_erase_of_mem hm
    have hlen := ih (by omega)
    omega

private theorem entry_step {ps : Parents} (hp : valid ps) (t j : ℕ)
    (ht : 2 ≤ t ∧ t ≤ ps.length + 1) (hj : j < t) :
    (entry ps t j : ℤ) = (entry ps (t - 1) j : ℤ) - (if rankAt ps t ≤ j then 1 else 0) := by
  have hi : t - 2 < ps.length := by omega
  have hlim : t - 2 + 1 = t - 1 := by omega
  have hd : t - 1 - 1 = t - 2 := by omega
  have hpast : j ≤ t - 1 := by omega
  have hr : rankAt ps t = ps[t - 2] := by simp [rankAt, List.getElem?_eq_getElem hi]
  have hpool : (pool (ps.take (t - 2))).length = t := by
    rw [pool_take_length hp (t - 2) (Nat.le_of_lt hi)]
    omega
  unfold entry
  rw [ite_eq_left (Nat.le_of_lt hj), ite_eq_left hpast, hd, ← hlim,
    List.take_succ_eq_append_getElem hi, pool_append, hpool, hr]
  have he := ((List.perm_cons_erase (rank_mem hp (t - 2) hi)).filter
    (fun v => decide (v ≤ j))).length_eq
  by_cases h : ps[t - 2] ≤ j <;>
    simp [h, Nat.not_le.mpr hj] at he ⊢ <;> omega

theorem cellUpdate (p q : Parents) (hp : valid p) (hq : valid q) (hl : p.length = q.length)
    (t j : ℕ) (ht : 2 ≤ t ∧ t ≤ p.length + 1) (hj : 1 ≤ j ∧ j < t) :
    diff p q t j = diff p q (t - 1) j + increment (rankAt p t) (rankAt q t) j := by
  have htq : 2 ≤ t ∧ t ≤ q.length + 1 := hl ▸ ht
  unfold diff increment
  rw [entry_step hp t j ht hj.2, entry_step hq t j htq hj.2]
  ring

end RankedBalance
