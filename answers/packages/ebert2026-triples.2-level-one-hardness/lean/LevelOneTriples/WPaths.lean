module

public import LevelOneTriples.WDegree

@[expose] public noncomputable section

namespace LevelOneTriples.Witness.Frame
open Finset N

variable (F : Frame)

def depth : N → ℕ
  | root => 0
  | bridge | pad _ => 1
  | fork _ | sent => 2
  | hub => 3
  | bot => 4
  | stem _ i => i+3
  | tip _ i => i+4

lemma depth_lt {u v : N} (h : v ∈ F.out u) : depth u < depth v := by
  cases u <;> simp [out] at h
  · split at h
    · simp at h
      rcases h with rfl|rfl <;> simp [depth]
    · simp [treePorts] at h
      rcases h with rfl|rfl|⟨i,_,rfl⟩ <;> simp [depth]
  · rcases h with rfl|rfl <;> simp [depth]
  · rcases h with rfl|rfl <;> simp [depth]
  · subst v; decide
  · rcases h with rfl|h
    · simp [depth]
    split at h <;> subst v <;> simp [depth]

lemma reach_up {u v : N} (hu : F.valid u) (h : v ∈ F.out u) :
    Reach F.graph (F.code u) (F.code v) :=
  Relation.ReflTransGen.single (F.arcs hu h)

lemma from_root {v : N} (hv : F.valid v) : Reach F.graph (F.code root) (F.code v) := by
  induction hd : depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hre : v = root
    · subst v; exact .refl
    have hpos : 0 < (F.inp v).card := by rw [in_count, ite_eq_right hre]; split <;> decide
    obtain ⟨u,hu⟩ := card_pos.mp hpos
    have huv := F.inp_valid hv hu
    have e := (F.dual huv hv).mpr hu
    exact (ih _ ((F.depth_lt e).trans_eq hd) huv rfl).tail (F.arcs huv e)

variable {F} (hs : F.Sound)
include hs

lemma along {u : N} {b : Vertex} (hu : F.valid u) (h : Reach F.graph (F.code u) b) :
    ∃ v, F.valid v ∧ F.code v = b ∧ (v = u ∨ depth u < depth v) := by
  induction h with
  | refl => exact ⟨u,hu,rfl,.inl rfl⟩
  | tail h e ih =>
    obtain ⟨z,hz,rfl,hle⟩ := ih
    obtain ⟨v,hv,rfl⟩ := from_code hs hz e
    refine ⟨v,F.out_valid hz hv,rfl,.inr ?_⟩
    rcases hle with rfl|hlt
    · exact F.depth_lt hv
    · exact hlt.trans (F.depth_lt hv)

lemma compare {u v : N} (hu : F.valid u) (hv : F.valid v)
    (h : Reach F.graph (F.code u) (F.code v)) : v = u ∨ depth u < depth v := by
  obtain ⟨w,hw,he,hh⟩ := along hs hu h
  obtain rfl := F.inj hs hw hv he
  exact hh

lemma no_backtrack {u v : N} (hu : F.valid u) (e : v ∈ F.out u) :
    ¬ Reach F.graph (F.code v) (F.code u) := by
  intro h
  have lt := F.depth_lt e
  rcases compare hs (F.out_valid hu e) hu h with eq|lt'
  · exact lt.ne (congrArg depth eq)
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
  have lt : depth u < depth z := by
    rcases compare hs hwval hz hx with rfl|lt
    · exact F.depth_lt hw
    exact (F.depth_lt hw).trans lt
  by_cases eq : y = hub
  · subst y
    simp [inp] at hh hh'
    rcases hh with rfl|rfl <;> rcases hh' with rfl|rfl <;> exact Nat.lt_irrefl _ lt
  have nr : y ≠ root := fun hr => by rw [hr] at hh; simp [inp] at hh
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (F.inp y).card = 1 by rw [in_count,ite_eq_right nr,ite_eq_right eq])
  rw [hp,mem_singleton] at hh hh'
  exact lt.ne (congrArg depth (hh.trans hh'.symm))

end LevelOneTriples.Witness.Frame
