module

public import LevelOneTriples.KWDegree

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

def depth : N → ℕ
  | root => 0
  | bridge | sent => 1
  | lane _ i => 1 + (F.k-i)
  | fork _ _ => F.k+2
  | hub _ | mark _ _ => F.k+3
  | bot _ => F.k+4
  | stem _ i => F.k+i+3
  | tip _ i => F.k+i+4

lemma depth_lt {u v : N} (hu : F.valid u) (h : v ∈ F.out u) : F.depth u < F.depth v := by
  have hk := F.hk
  cases u <;> simp [out,valid] at hu h
  all_goals rcases h with rfl|h
  all_goals try split at h
  all_goals try subst v
  all_goals simp [depth]
  all_goals omega

lemma reach_up {u v : N} (hu : F.valid u) (h : v ∈ F.out u) :
    Reach F.graph (F.code u) (F.code v) :=
  Relation.ReflTransGen.single (F.arcs hu h)

lemma from_root {v : N} (hv : F.valid v) : Reach F.graph (F.code root) (F.code v) := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hre : v = root
    · subst v; exact .refl
    have hpos : 0 < (F.inp v).card := by
      rw [in_count]
      cases v <;> simp [indegree] at hre ⊢
    obtain ⟨u,hu⟩ := card_pos.mp hpos
    have huv := F.inp_valid hv hu
    have e := (F.dual huv hv).mpr hu
    exact (ih _ ((F.depth_lt huv e).trans_eq hd) huv rfl).tail (F.arcs huv e)

variable {F} (hs : F.Sound)
include hs

lemma along {u : N} {b : Vertex} (hu : F.valid u) (h : Reach F.graph (F.code u) b) :
    ∃ v, F.valid v ∧ F.code v = b ∧ (v = u ∨ F.depth u < F.depth v) := by
  induction h with
  | refl => exact ⟨u,hu,rfl,.inl rfl⟩
  | tail h e ih =>
    obtain ⟨z,hz,rfl,hle⟩ := ih
    obtain ⟨v,hv,rfl⟩ := from_code hs hz e
    refine ⟨v,F.out_valid hz hv,rfl,.inr ?_⟩
    rcases hle with rfl|hlt
    · exact F.depth_lt hz hv
    · exact hlt.trans (F.depth_lt hz hv)

lemma compare {u v : N} (hu : F.valid u) (hv : F.valid v)
    (h : Reach F.graph (F.code u) (F.code v)) : v = u ∨ F.depth u < F.depth v := by
  obtain ⟨w,hw,he,hh⟩ := along hs hu h
  obtain rfl := F.inj hs hw hv he
  exact hh

lemma no_backtrack {u v : N} (hu : F.valid u) (e : v ∈ F.out u) :
    ¬ Reach F.graph (F.code v) (F.code u) := by
  intro h
  have lt := F.depth_lt hu e
  rcases compare hs (F.out_valid hu e) hu h with eq|lt'
  · exact lt.ne (congrArg F.depth eq)
  exact lt.not_ge lt'.le

lemma shortcuts {u v w : N} (hu : F.valid u) (hv : v ∈ F.out u) (hw : w ∈ F.out u)
    (hne : F.code w ≠ F.code v) : ¬ Reach F.graph (F.code w) (F.code v) := by
  intro h
  have hval := F.out_valid hu hv
  have hwval := F.out_valid hu hw
  rcases Relation.ReflTransGen.cases_tail h with he|⟨x,hx,e⟩
  · exact hne he.symm
  obtain ⟨z,y,hz,hy,rfl,he⟩ := F.unpackArc e
  obtain rfl := F.inj hs (F.out_valid hz hy) hval he
  have hh := (F.dual hu hval).mp hv
  have hh' := (F.dual hz hval).mp hy
  have lt : F.depth u < F.depth z := by
    rcases compare hs hwval hz hx with rfl|lt
    · exact F.depth_lt hu hw
    exact (F.depth_lt hu hw).trans lt
  have eq : F.depth u = F.depth z := by
    cases y with
    | hub i =>
      simp [inp] at hh hh'
      rcases hh with rfl|rfl <;> rcases hh' with rfl|rfl <;> rfl
    | stem b i =>
      cases i <;> simp [inp] at hh hh' <;> rw [hh,hh']
    | root => simp [inp] at hh
    | _ => simp [inp] at hh hh'; rw [hh,hh']
  exact lt.ne eq

end LevelOneTriples.KW.Frame
