module

public import SampledNetwork.Tables

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Stacks

abbrev Z := Fin 15
abbrev L := Fin 5

def rows (cross : Bool) : Z → List Z :=
  if cross then ![[1,2],[3,4],[5,6],[10,7],[11,8],[12,7],[13,8],[9],[9],[14],[],[],[],[],[]]
  else ![[1,2],[3,4],[5,6],[10,7],[11,7],[12,8],[13,8],[9],[9],[14],[],[],[],[],[]]

def panel (cross : Bool) : Table 15 5 where
  edge u v := (rows cross u).contains v
  root := 0
  leaf := ⟨![10,11,12,13,14],by
    change ∀ ⦃i j : L⦄, (![10,11,12,13,14] : L → Z) i = ![10,11,12,13,14] j → i = j
    decide +kernel⟩
  time := ![0,1,1,2,2,2,2,2,2,2,3,3,3,3,3]

def endpoint : Z → Z := ![0,1,2,3,4,5,6,14,14,14,10,11,12,13,14]

abbrev A := panel false
abbrev B := panel true

set_option maxHeartbeats 4000000 in
lemma valid : ∀ d, (panel d).good := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma exact_exit : ∀ d, (panel d).exits endpoint := by decide +kernel

lemma same (v : Z) : (¬A.net.retic v) ↔ (¬B.net.retic v) := by
  rw [Network.retic,Network.retic,A.ins,B.ins]
  exact (show ∀ i, A.input i ≠ 2 ↔ B.input i ≠ 2 by decide +kernel) v

lemma arms (x y : Z) : (∃ z, A.edge x z ∧ endpoint z = y) ↔
    (∃ z, B.edge x z ∧ endpoint z = y) := by
  have same_rows : ∀ u, (rows false u).map endpoint = (rows true u).map endpoint := by
    decide +kernel
  simp only [A,B,panel,List.contains_iff_mem,← List.mem_map,same_rows]


lemma from_rows {n k : ℕ} (D E : Table n k)
    (root : D.root = E.root) (labels : D.leaf = E.leaf)
    (a : D.good) (b : E.good) (f : Fin n → Fin n)
    (d : D.exits f) (e : E.exits f)
    (same' : ∀ i, (¬D.net.retic i) ↔ (¬E.net.retic i))
    (edge : ∀ x y, (∃ z, D.edge x z ∧ f z = y) ↔ (∃ z, E.edge x z ∧ f z = y)) :
    D.net.skeletonIso E.net := by
  let g : D.net.Solid ≃ E.net.Solid :=
    ⟨fun x => ⟨x.val,(same' _).mp x.property⟩,fun x => ⟨x.val,(same' _).mpr x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨g,?_,?_,?_⟩
  · intro u
    change u.val = D.root ↔ u.val = E.root
    rw [root]
  · intro u i
    change u.val = D.leaf i ↔ u.val = E.leaf i
    rw [labels]
  intro u v
  change D.net.skeletonArc u.val v.val ↔ E.net.skeletonArc u.val v.val
  rw [D.skeleton a f d,E.skeleton b f e]
  refine and_congr ?_ (edge _ _)
  rw [← D.ins,← E.ins]
  exact same' _

lemma same_graph : A.net.skeletonIso B.net :=
  from_rows A B rfl rfl (valid _) (valid _) endpoint (exact_exit _) (exact_exit _) same arms

lemma apart : ¬A.net.isomorphic B.net := by
  rintro ⟨f,_,lab,arc⟩
  have p : B.net.arc (f 3) (B.net.leaf 0) := by
    rw [← lab]
    exact (arc _ _).mp (by rfl)
  have q : B.net.arc (f 4) (B.net.leaf 1) := by
    rw [← lab]
    exact (arc _ _).mp (by rfl)
  have p3 : f 3 = 3 := Network.one_pa ((B.binary (valid _)).leaf_in _) p (by rfl)
  have q4 : f 4 = 4 := Network.one_pa ((B.binary (valid _)).leaf_in _) q (by rfl)
  have x : B.net.arc (f 3) (f 7) := (arc _ _).mp (by rfl)
  have y : B.net.arc (f 4) (f 7) := (arc _ _).mp (by rfl)
  rw [p3] at x
  rw [q4] at y
  exact (show ∀ z, B.edge 3 z → B.edge 4 z → False by decide +kernel) _ x y

end Stacks

namespace Proof
open Stacks

/-- Theorem `thm:stack`. Distinct temporal binary resolutions can have identical displays. -/
theorem stack_ambiguity :
    ∃ N M : Network (Fin 15) (Fin 5), N.binary ∧ M.binary ∧
      (∃ τ, N.temporal τ) ∧ (∃ σ, M.temporal σ) ∧
      N.restrictions univ = M.restrictions univ ∧ N.softwired = M.softwired ∧
      ¬N.isomorphic M := by
  have tn := A.temporal (valid _)
  have tm := B.temporal (valid _)
  have e := (displays_iff A.net B.net (A.binary (valid _)) (B.binary (valid _))
    _ _ tn tm).mpr same_graph
  refine ⟨A.net,B.net,A.binary (valid _),B.binary (valid _),⟨_,tn⟩,⟨_,tm⟩,e,?_,apart⟩
  have soft (N : Network Z L) : N.softwired = (N.restrictions univ).biUnion id := by
    ext C
    simp [Network.softwired,Network.restrictions]
  rw [soft,soft,e]

end Proof

end

end SampledNetwork
