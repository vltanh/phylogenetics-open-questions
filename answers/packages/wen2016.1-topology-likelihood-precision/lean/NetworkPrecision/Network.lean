module

public import NetworkPrecision.Core

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}

def order (n : ℕ) := List.ofFn (fun i : Vertex n => i)

def owes (N : BinaryNetwork n X) (vs : List (Vertex n)) (v : Vertex n) :=
  (vs.filter (fun x => (N.parents x).contains v)).length

def out (N : BinaryNetwork n X) := owes N (order n)

lemma owes_cons (v : Vertex n) (vs : List (Vertex n)) (w : Vertex n) :
    owes N (v::vs) w = owes N vs w + if w ∈ N.parents v then 1 else 0 := by
  by_cases h : w ∈ N.parents v <;> simp [owes,h]

lemma BinaryNetwork.fan (N : BinaryNetwork n X) (v : Vertex n) :
    if v = Fin.last n then
      (N.parents v).length = 0 ∧ out N v = 2
    else if ∃ x, N.leaf x = v then
      (N.parents v).length = 1 ∧ out N v = 0
    else
      ((N.parents v).length = 1 ∧ out N v = 2) ∨
      ((N.parents v).length = 2 ∧ out N v = 1) := N.degree v

lemma BinaryNetwork.tip (N : BinaryNetwork n X) (x : X) :
    (N.parents (N.leaf x)).length = 1 ∧ out N (N.leaf x) = 0 := by
  have d := N.fan (N.leaf x)
  rw [ite_eq_right (N.leafIsNonRoot x),ite_eq_left (by exact ⟨x,rfl⟩)] at d
  exact d

lemma BinaryNetwork.not_tip (N : BinaryNetwork n X) (m : p ∈ N.parents v) :
    ¬ ∃ x, N.leaf x = p := by
  rintro ⟨x,rfl⟩
  have pos : 0 < out N (N.leaf x) :=
    List.length_filter_pos_iff.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,by simpa⟩
  rw [(N.tip x).2] at pos
  omega

lemma BinaryNetwork.inhabited (N : BinaryNetwork n X) : Nonempty X := by
  have h : out N 0 = 0 := by
    unfold out owes
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro v _
    simp only [List.contains_iff_mem]
    intro s
    exact (not_lt_of_ge (Fin.zero_le v)) (N.older _ _ s)
  have g := N.fan 0
  split at g
  · omega
  split at g
  · rename_i hx
    exact ⟨hx.choose⟩
  omega

lemma BinaryNetwork.cases (N : BinaryNetwork n X) (v : Vertex n) :
    (N.parents v = [] ∧ v = Fin.last n ∧ out N v = 2) ∨
    (∃ p, N.parents v = [p] ∧ out N v ≤ 2) ∨
    (∃ p q, N.parents v = [p,q] ∧ p ≠ q ∧ out N v = 1) := by
  have d := N.fan v
  split at d
  · exact Or.inl ⟨List.length_eq_zero_iff.mp d.1,by assumption,d.2⟩
  have j (g : (N.parents v).length = 1) (u : out N v ≤ 2) :
      ∃ p, N.parents v = [p] ∧ out N v ≤ 2 :=
    (List.length_eq_one_iff.mp g).imp (fun _ h => ⟨h,u⟩)
  right
  split at d
  · exact Or.inl (j d.1 (by omega))
  rcases d with g|g
  · exact Or.inl (j g.1 (by omega))
  have z : ∃ p q, N.parents v = [p,q] := by
    have l := g.1
    cases h : N.parents v with
    | nil => simp [h] at l
    | cons p ps =>
      simp [h] at l
      obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp l
      exact ⟨p,q,rfl⟩
  obtain ⟨p,q,z⟩ := z
  exact Or.inr ⟨p,q,z,by simpa [z] using N.distinctParents v,g.2⟩

variable [Fintype X] [DecidableEq X]

def births (N : BinaryNetwork n X) (v : Vertex n) : Forest X :=
  (univ.filter (fun x => N.leaf x = v)).toList.map leafLineage

lemma no_birth (d : ¬ ∃ x, N.leaf x = v) : births N v = [] := by
  have g : univ.filter (fun x => N.leaf x = v) = ∅ := by
    ext x
    simp [show N.leaf x ≠ v from fun p => d ⟨x,p⟩]
  simp [births,g]

lemma births_tip (x : X) : births N (N.leaf x) = [leafLineage x] := by
  have g : univ.filter (fun z => N.leaf z = N.leaf x) = {x} := by
    ext z
    simp [N.injectiveLeaf.eq_iff]
  simp [births,g]

lemma births_bound (N : BinaryNetwork n X) (v : Vertex n) :
    out N v + (births N v).length ≤ 2 := by
  by_cases h : ∃ x, N.leaf x = v
  · obtain ⟨x,rfl⟩ := h
    simp [births_tip,(N.tip x).2]
  rw [no_birth h,List.length_nil]
  have d := N.fan v
  split_ifs at d <;> omega

lemma births_two (r : (N.parents v).length = 2) : births N v = [] := by
  apply no_birth
  rintro ⟨x,rfl⟩
  rw [(N.tip x).1] at r
  omega

lemma births_last (N : BinaryNetwork n X) : births N (Fin.last n) = [] :=
  no_birth (by rintro ⟨x,h⟩;exact N.leafIsNonRoot x h)

end
end NetworkPrecision
