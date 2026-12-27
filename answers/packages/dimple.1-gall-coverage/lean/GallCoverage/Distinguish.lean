module

public import GallCoverage.Switch

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Chain Chain.Vertex

namespace Ladder

variable {r : ℕ}


lemma full_row (s : Bool) (i : Fin r) (a : Bool) (v : Vertex r) :
    edge s none (row i.castSucc a) v ↔ v = gate i a ∨ v = wire i (!a) := by
  simpa using by_row s none i a v

lemma final_row (s : Bool) (a : Bool) (v : Vertex r) :
    edge s none (row (Fin.last r) a) v ↔ v = tip (.inr (terminal a)) ∨ v = fork a := by
  simp [edge]

def attach : Taxon r → Vertex r
  | none => entry
  | some i => tip i

lemma parent (s : Bool) (x : Taxon r) (u : Vertex r) :
    edge s none u (leaf x) ↔ u = attach x := by
  cases u with
  | row j a =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [final_row]
      cases x <;> simp [attach]
    · rw [full_row]
      cases x <;> simp [attach]
  | tip i => cases x <;> simp [edge,attach,eq_comm]
  | _ => cases x <;> simp [edge,attach]

end Ladder

open Ladder

/-- `lem:distinct` -/
theorem chain_distinct (r : ℕ) : ¬ Chain.Same (r:=r) none := by
  rintro ⟨e,fixLeaf,eq⟩
  have keep (x : Taxon r) : e (attach x) = attach x := by
    have h := (eq _ _).mp ((parent false x _).mpr rfl)
    rwa [fixLeaf,parent] at h
  have fixed (z : Tip r) : e (tip z) = tip z := keep (some z)
  have move (i : Fin (r+1)) : e (row i false) = row i true := by
    induction i using Fin.induction with
    | zero =>
      have starts : e entry = entry := keep none
      have h := (eq _ _).mp (show edge false none (entry : Vertex r) (row 0 false) by simp [edge])
      have ne : e (row 0 false) ≠ leaf none := by rw [←fixLeaf]; simp
      rw [starts] at h
      simpa [edge,ne] using h
    | succ i ih =>
      have g := (eq _ _).mp ((full_row false i false _).mpr (.inl rfl))
      rw [ih,full_row] at g
      have h := (eq _ _).mp
        (show edge false none (gate i false) (tip (.inl i)) by simp [edge])
      rw [fixed] at h
      have g' : e (gate i false) = gate i true := by
        rcases g with g|g
        · exact g
        rw [g] at h
        simp [edge] at h
      have w := (eq _ _).mp
        (show edge false none (gate i false) (wire i false) by simp [edge])
      have ne : e (wire i false) ≠ tip (.inl i) := by rw [←fixed]; simp
      rw [g'] at w
      have w' : e (wire i false) = wire i true := by simpa [edge,ne] using w
      have next := (eq _ _).mp (show edge false none (wire i false) (row i.succ false) by rfl)
      rw [w'] at next
      exact next
  have h := (eq _ _).mp ((final_row false (r:=r) false _).mpr (.inl rfl))
  rw [move,fixed,final_row] at h
  simp [terminal] at h

end GallCoverageProof
