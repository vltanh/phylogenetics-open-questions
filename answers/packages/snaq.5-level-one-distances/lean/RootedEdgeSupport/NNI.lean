module

public import RootedEdgeSupport.NNIModel
public import RootedEdgeSupport.Rooted

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}




lemma tip_neq (a b : A) (u v : ℕ) :
    pendant a u = pendant b v ↔ a = b ∧ u = v := by
  simp [pendant]

lemma avoid_pendant {G : Graph A} {b : A} (quiet : absent G b) (i : ℕ) :
    pendant b i ∉ G := fun h => quiet _ h (Sym2.mem_iff.mpr (Or.inl rfl))

variable [DecidableEq A]

lemma pendant_at {G : Graph A} {a b c : A} {u v i : ℕ}
    (quiet : absent G b) (ne : b ≠ a) (diff : b ≠ c)
    (h : pendant b i ∈ triple G b a c u v) : i = u := by
  have outside : pendant b i ≠ stemEdge A u v := by simp [pendant,stemEdge]
  simpa [triple,frame,avoid_pendant quiet,tip_neq,ne,diff,outside] using h

lemma last_at {G : Graph A} {a b c : A} {u v i : ℕ}
    (quiet : absent G c) (ne : c ≠ a) (diff : c ≠ b)
    (h : pendant c i ∈ triple G b a c u v) : i = v := by
  have outside : pendant c i ≠ stemEdge A u v := by simp [pendant,stemEdge]
  simpa [triple,frame,avoid_pendant quiet,tip_neq,ne,diff,outside] using h

theorem nni_projection {A : Type u} [DecidableEq A] (G : Graph A)
    (a b c : A) (u v : ℕ) (ab : b ≠ a) (bc : b ≠ c) (ac : a ≠ c) (uv : u ≠ v)
    (left : absent G b) (right : absent G c) :
    capped distance 2 (topology (triple G a b c u v)) (topology (triple G b a c u v)) = 1 := by
  let X := triple G a b c u v
  let Y := triple G b a c u v
  have different : topology X ≠ topology Y := by
    intro h
    obtain ⟨p,hp⟩ := (topology_criterion X Y).mp h
    have moved (x : A) (hx : pendant x v ∈ X) : pendant x (p v) ∈ Y := by
      rw [←hp]
      exact (mem_names p).mpr hx
    have e := pendant_at left ab bc (moved b (by simp [X,triple]))
    have f := last_at right ac.symm bc.symm (moved c (by simp [X,triple,frame]))
    exact uv (e.symm.trans f)
  have d := two_replacements id _ _ different (frame G c u v)
    (pendant a u) (pendant b v) (pendant b u) (pendant a v) rfl rfl
  have cp := charge_metric _ (topology_metric (A := A)) 2 (by decide)
  apply exact_one cp different
  exact le_trans (le_max_left _ _) d.le

end Net

end RootedEdgeSupport
