module

public import SampledNetwork.Descendants

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Pooled

abbrev Z := Fin 11
abbrev L := Fin 4
abbrev State := Bool × Bool

def rows (turn : Bool) : Z → List Z :=
  if turn then ![[1,2],[3,4],[3,10],[5],[7,6],[9,6],[8],[],[],[],[]]
  else ![[1,2],[3,7],[3,5],[4],[8,6],[10,6],[9],[],[],[],[]]

def panel (turn : Bool) : Table 11 4 where
  edge u v := (rows turn u).contains v
  root := 0
  leaf := ⟨![7,8,9,10],by
    change ∀ ⦃i j : L⦄, (![7,8,9,10] : L → Z) i = ![7,8,9,10] j → i = j
    decide +kernel⟩
  time := ![0,1,1,1,2,2,2,3,3,3,3]

def pick (b : State) (v : Z) : Z :=
  if v = 3 then (if b.1 then 2 else 1) else (if b.2 then 5 else 4)

def table : Bool → State → Z → Finset L
  | false, (false,false) => ![{0,1,2,3},{0,1,2},{3},{1,2},{1,2},{3},{2},{0},{1},{2},{3}]
  | false, (false,true) => ![{0,1,2,3},{0,1},{2,3},{1},{1},{2,3},{2},{0},{1},{2},{3}]
  | false, (true,false) => ![{0,1,2,3},{0},{1,2,3},{1,2},{1,2},{3},{2},{0},{1},{2},{3}]
  | false, (true,true) => ![{0,1,2,3},{0},{1,2,3},{1},{1},{2,3},{2},{0},{1},{2},{3}]
  | true, (false,false) => ![{0,1,2,3},{0,1,2},{3},{2},{0,1},{2},{1},{0},{1},{2},{3}]
  | true, (false,true) => ![{0,1,2,3},{0,1,2},{3},{1,2},{0},{1,2},{1},{0},{1},{2},{3}]
  | true, (true,false) => ![{0,1,2,3},{0,1},{2,3},{2},{0,1},{2},{1},{0},{1},{2},{3}]
  | true, (true,true) => ![{0,1,2,3},{0},{1,2,3},{1,2},{0},{1,2},{1},{0},{1},{2},{3}]

set_option maxHeartbeats 4000000 in
lemma valid : ∀ d, (panel d).good ∧ (panel d).all_trees := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma cert : ∀ d b, (panel d).row_ok (pick b) (table d b) := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma legal : ∀ d b w, (panel d).input w = 2 → (panel d).edge (pick b w) w := by decide +kernel

lemma rep (d : Bool) (s : Z → Z) (hs : (panel d).net.legalSwitch s) :
    ∃ b, ∀ w, (panel d).input w = 2 → pick b w = s w := by
  have test : ∀ d w, (panel d).input w = 2 ↔ w = 3 ∨ w = 6 := by decide +kernel
  have p : s 3 = 1 ∨ s 3 = 2 := by
    have edge : (panel d).edge (s 3) 3 := hs _ (by
      rw [Network.retic,(panel d).ins,test]; exact .inl rfl)
    exact (show ∀ d x, (panel d).edge x 3 → x = 1 ∨ x = 2 by decide +kernel) d _ edge
  have q : s 6 = 4 ∨ s 6 = 5 := by
    have edge : (panel d).edge (s 6) 6 := hs _ (by
      rw [Network.retic,(panel d).ins,test]; exact .inr rfl)
    exact (show ∀ d x, (panel d).edge x 6 → x = 4 ∨ x = 5 by decide +kernel) d _ edge
  refine ⟨(decide (s 3 = 2),decide (s 6 = 5)),?_⟩
  intro w r
  rcases (test _ _).mp r with rfl|rfl
  · rcases p with e|e <;> simp [pick,e]
  rcases q with e|e <;> simp [pick,e]

def menus (d : Bool) := univ.image (fun b => Table.listed (table d b))

lemma all (d : Bool) : (panel d).net.restrictions univ = menus d :=
  (panel d).display_list (valid d).1 pick (table d) (cert d) (legal d) (rep d)

lemma soft (d : Bool) : (panel d).net.softwired = (menus d).biUnion id := by
  rw [← all]
  ext C
  simp [Network.softwired,Network.restrictions]

lemma apart : ¬(panel false).net.isomorphic (panel true).net := by
  rintro ⟨f,_,lab,arc⟩
  let B := panel true
  have p : B.net.arc (f 6) (B.net.leaf 2) := by
    rw [← lab]
    exact (arc _ _).mp (by rfl)
  have p5 : f 6 = 5 := Network.one_pa ((B.binary (valid _).1).leaf_in _) p (by rfl)
  have x : B.net.arc (f 4) (f 6) := (arc _ _).mp (by rfl)
  have y : B.net.arc (f 5) (f 6) := (arc _ _).mp (by rfl)
  rw [p5] at x y
  have one : B.net.indegree 5 = 1 := by rw [B.ins]; decide +kernel
  exact (show (4:Z) ≠ 5 by decide) (f.injective (Network.one_pa one x y))

end Pooled

namespace Proof
open Pooled

/-- Theorem `thm:pooled`. Pooling even all clusters can lose the labelled topology. -/
theorem pooled_ambiguity :
    ∃ N M : Network (Fin 11) (Fin 4), N.binaryTreeChild ∧ M.binaryTreeChild ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧ N.softwired = M.softwired ∧
      N.restrictions univ ≠ M.restrictions univ ∧ ¬N.isomorphic M := by
  refine ⟨(panel false).net,(panel true).net,(panel _).tree (valid _).1 (valid _).2,
    (panel _).tree (valid _).1 (valid _).2,⟨_,(panel _).temporal (valid _).1⟩,
    ⟨_,(panel _).temporal (valid _).1⟩,?_,?_,apart⟩
  · rw [soft,soft]
    decide +kernel
  rw [all,all]
  decide +kernel

end Proof

end

end SampledNetwork
