module

public import LongEdgeParsimony.PadMarkers

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {M q b : ℕ}


theorem chain_get (l : List (Signed M)) (f : Adjacency M) (hf : f ∈ chain l) :
    ∃ i, ∃ h : i+1 < l.length, f = Joint l[i] l[i+1] := by
  induction l with
  | nil => simp [chain] at hf
  | cons a l ih =>
    cases l with
    | nil => simp [chain] at hf
    | cons b l =>
      rcases mem_insert.mp hf with hf | hf
      · exact ⟨0, by simp, hf⟩
      obtain ⟨i,hi,hf⟩ := ih hf
      exact ⟨i+1, by simpa using hi, by simpa using hf⟩

noncomputable def code (P : Padding M q) (x : Fin M) : ℕ := by
  let _ : Nonempty (Fin q) := ⟨⟨0,P.qPositive⟩⟩
  exact (Function.invFun P.marker x).val

theorem code_marker (P : Padding M q) (h : GoodPad P) (i : Fin q) :
    code P (P.marker i) = i.val := by
  let _ : Nonempty (Fin q) := ⟨⟨0,P.qPositive⟩⟩
  exact congrArg Fin.val (Function.leftInverse_invFun h.injective i)

def pad_step (P : Padding M q) (d : ℕ) (a b : Fin M) : Prop :=
  if a = P.left then 2*d ≡ code P b [MOD q]
  else if b = P.right then d ≡ code P a [MOD q]
  else code P a + d ≡ code P b [MOD q]

theorem pad_step_of_mem (P : Padding M q) (h : GoodPad P) (d : ℕ) (f : Adjacency M)
    (hf : f ∈ chain (PadWord P d)) :
    ∃ a b, f = Joint (a,true) (b,true) ∧ pad_step P d a b := by
  have hq := P.qPositive
  have ht : (track P d).length = q := List.length_ofFn
  have hn : track P d ≠ [] := by simpa [← List.length_pos_iff, ht]
  rw [show PadWord P d = [(P.left,true)] ++ track P d ++ [(P.right,true)] by rfl,
    chain_append, chain_append] at hf
  simp only [chain,List.singleton_append,empty_union,union_empty,mem_union] at hf
  rcases hf with (hf|hf)|hf
  · obtain ⟨i,hi,hf⟩ := chain_get _ _ hf
    simp only [track, List.getElem_ofFn] at hf
    refine ⟨_,_,hf,?_⟩
    rw [pad_step, ite_eq_right (h.left_ne _).symm, ite_eq_right (h.right_ne _).symm,
      code_marker P h, code_marker P h]
    simp only [Nat.ModEq, residue, Nat.mod_add_mod, Nat.mod_mod]
    rw [show (i+2)*d + d = (i+1+2)*d by ring]
  · rw [link, dite_eq_left ⟨by simp, hn⟩, mem_singleton, List.head_eq_getElem] at hf
    simp only [track,List.getElem_ofFn,List.getLast_singleton] at hf
    refine ⟨_,_,hf,?_⟩
    rw [pad_step, ite_eq_left rfl, code_marker P h]
    exact (Nat.mod_modEq _ _).symm
  · rw [link, dite_eq_left ⟨by simp,by simp⟩, mem_singleton, List.head_cons,
      List.getLast_cons hn, List.getLast_eq_getElem] at hf
    simp only [track, List.getElem_ofFn, List.length_ofFn] at hf
    refine ⟨_,_,hf,?_⟩
    rw [pad_step, ite_eq_right (h.left_ne _).symm, ite_eq_left rfl, code_marker P h]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    change d ≡ (q-1+2)*d [MOD q]
    rw [show q-1+2 = q+1 by omega]
    simpa using (Nat.add_modEq_left (n := q) (a := 1)).symm.mul_right d

theorem pad_step_unique (P : Padding M q) (h : GoodPad P) (ho : Odd q)
    (d k : ℕ) (hd : d < q) (hk : k < q) (f : Adjacency M)
    (hf : f ∈ chain (PadWord P d)) (hf' : f ∈ chain (PadWord P k)) : d = k := by
  obtain ⟨a,b,rfl,hd'⟩ := pad_step_of_mem P h d f hf
  obtain ⟨c,z,he,hk'⟩ := pad_step_of_mem P h k _ hf'
  have ha : a = c := by
    have hmem : (a,false) ∈ Joint (c,true) (z,true) := by rw [← he]; simp [Joint]
    simpa [Joint] using hmem
  have hb : b = z := by
    have hmem : (b,true) ∈ Joint (c,true) (z,true) := by rw [← he]; simp [Joint]
    simpa [Joint] using hmem
  subst c z
  apply Nat.ModEq.eq_of_lt_of_lt _ hd hk
  unfold pad_step at *
  by_cases hl : a = P.left
  · rw [ite_eq_left hl] at hd' hk'
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_left.mpr ho).symm (hd'.trans hk'.symm)
  rw [ite_eq_right hl] at hd' hk'
  by_cases hr : b = P.right
  · rw [ite_eq_left hr] at hd' hk'
    exact hd'.trans hk'.symm
  rw [ite_eq_right hr] at hd' hk'
  exact Nat.ModEq.add_left_cancel' _ (hd'.trans hk'.symm)

end LongEdgeParsimonyProof
