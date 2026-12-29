module

public import MasnHardness.Groups

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}
variable {A B C : Set (Point q t)} {x y z : Point q t}
  {s l r : Form (Token q t)} {hq : 0 < q} {h : DegreeThree M}
open Point

abbrev Owner (q : ℕ) := Option (Slot q ⊕ (Axis × Slot q))

def source : Point q t → Owner q
  | .seat i | .fallback i | .triple i | .rest i | .row i _ _ |
    .tip (.localPair i _) => some (.inl i)
  | .column c j _ | .hub c j | .side c j |
    .tip (.occurrence c j _) => some (.inr (c,j))
  | _ => none

def track : Point q t → Option Axis
  | .row _ c _ | .column c _ _ | .hub c _ | .side c _ |
    .tip (.occurrence c _ _) => some c
  | _ => none

def bank (i : Slot q) (L : List (Triple q)) : Set (Point q t) :=
  {x | source x = some (.inl i) ∨ ∃ e ∈ L, ∃ c, source x = some (.inr (c,port e c))}

def line (i : Slot q) (e : Triple q) (c : Axis) : Set (Point q t) :=
  {x | x ∈ bank i [e] ∧ track x = some c}

lemma line_sub : line i e c ⊆ (bank i [e] : Set (Point q t)) := fun _ g => g.1

lemma line_apart {c d : Axis} (n : c ≠ d) :
    Disjoint (line i e c : Set (Point q t)) (line i e d) := by
  apply Set.disjoint_left.mpr
  intro x h g
  exact n (Option.some.inj (h.2.symm.trans g.2))

lemma bank_row {L : List (Triple q)} (g : source x = some (.inl i)) : x ∈ bank i L := Or.inl g

lemma line_row (j : Slot q) : (row i c j : Point q t) ∈ line i e c := ⟨Or.inl rfl,rfl⟩

lemma line_col (m : source x = some (.inr (c,port e c))) (g : track x = some c) :
    x ∈ line i e c := ⟨Or.inr ⟨e,by simp,c,m⟩,g⟩

lemma board_step (g : y ∈ output x) : Edge (board hq t) x y := grid_edge.mpr g

lemma route_hub (hq : 0 < q) (h : DegreeThree M) (i : Slot q) (e : Triple q) (c : Axis) :
    Span (board hq t) (line i e c) (.hub c (port e c)) (.leaf (receipt h e c)) := by
  have m : (hub c (port e c) : Point q t) ∈ line i e c := line_col rfl rfl
  have g : (side c (port e c) : Point q t) ∈ line i e c := line_col rfl rfl
  have z : ∀ j, (tip (.occurrence c (port e c) j) : Point q t) ∈ line i e c :=
    fun _ => line_col rfl rfl
  unfold receipt
  generalize rank h e c = j
  fin_cases j
  · exact .pass m (board_step (by simp [output])) (.tip (z 0) rfl)
  · exact .pass m (board_step (by simp [output]))
      (.pass g (board_step (by simp [output])) (.tip (z 1) rfl))
  · exact .pass m (board_step (by simp [output]))
      (.pass g (board_step (by simp [output])) (.tip (z 2) rfl))

lemma route_column (hq : 0 < q) (h : DegreeThree M) (i : Slot q) (e : Triple q)
    (c : Axis) (j : Slot q) :
    Span (board hq t) (line i e c) (.column c (port e c) j) (.leaf (receipt h e c)) := by
  refine .pass (line_col rfl rfl) (v:=Point.down c (port e c) j)
    (board_step (by simp [output])) ?_
  unfold Point.down
  split
  next g => exact route_column hq h i e c (advance j)
  next => exact route_hub hq h i e c
termination_by q-j.val
decreasing_by rw [adv_eq (i:=j) (by assumption)]; omega

lemma route_row (hq : 0 < q) (h : DegreeThree M) (i : Slot q) (e : Triple q)
    (c : Axis) (j : Slot q) (hj : j.val ≤ (port e c).val) :
    Span (board hq t) (line i e c) (.row i c j) (.leaf (receipt h e c)) := by
  rcases hj.eq_or_lt with p|p
  · obtain rfl := Fin.ext p
    exact .pass (line_row _) (board_step (by simp [output])) (route_column hq h i e c i)
  · have g : j.val < q := by omega
    exact .pass (line_row _) (board_step (by simp [output,Point.via,g]))
      (route_row hq h i e c (advance j) (by rw [adv_eq g];omega))
termination_by q-j.val
decreasing_by rw [adv_eq (i:=j) (by assumption)]; omega

lemma seat_triple (hq : 0 < q) (h : DegreeThree M) (i : Slot q) (e : Triple q) :
    Span (board hq t) (bank i [e]) (.seat i) (parcel h e) := by
  let R : Set (Point q t) := bank i [e] \ line i e 0
  have sub : ∀ {d : Axis}, d ≠ 0 → line i e d ⊆ R := by
    intro d n x m
    exact ⟨line_sub m, fun k => Set.disjoint_left.mp (line_apart n) m k⟩
  have rest : Span (board hq t) R (.rest i)
      (.fork (.leaf (receipt h e 1)) (.leaf (receipt h e 2))) := by
    refine .fork ⟨Or.inl rfl,fun k => ?_⟩ (board_step (by simp [output]))
      (board_step (by simp [output])) (sub (d:=1) (by decide)) (sub (d:=2) (by decide))
      (line_apart (by decide)) (route_row hq h i e 1 0 (Nat.zero_le _))
      (route_row hq h i e 2 0 (Nat.zero_le _))
    have e := k.2
    contradiction
  have whole : Span (board hq t) (bank i [e]) (.triple i) (parcel h e) :=
    .fork (Or.inl rfl) (board_step (by simp [output])) (board_step (by simp [output]))
      line_sub Set.sdiff_subset (Set.disjoint_left.mpr (fun _ m g => g.2 m))
      (route_row hq h i e 0 0 (Nat.zero_le _)) rest
  exact .pass (Or.inl rfl) (board_step (by simp [output])) whole

lemma seat_pair (hq : 0 < q) (i : Slot q) :
    Span (board hq t) (bank i []) (.seat i) (pair i) := by
  refine .pass (Or.inl rfl) (v:=fallback i) (board_step (by simp [output])) ?_
  refine .fork (B:={tip (.localPair i false)}) (C:={tip (.localPair i true)})
    (Or.inl rfl) (board_step (by simp [output])) (board_step (by simp [output]))
    (Set.singleton_subset_iff.mpr (Or.inl rfl)) (Set.singleton_subset_iff.mpr (Or.inl rfl))
    (by simp) (.tip (Set.mem_singleton _) rfl) (.tip (Set.mem_singleton _) rfl)

end
end MasnHardnessChallenge
