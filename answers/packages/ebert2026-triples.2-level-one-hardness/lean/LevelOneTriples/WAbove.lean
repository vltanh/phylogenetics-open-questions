module

public import LevelOneTriples.WRoot

@[expose] public noncomputable section

namespace LevelOneTriples.Witness.Frame
open Finset N

variable (F : Frame)

def side (b : Bool) : N → Prop
  | fork d | tip d _ | stem d _ => b = d
  | _ => False

def below (b : Bool) (i : ℕ) : N → Prop
  | tip d j | stem d j => b = d ∧ i ≤ j
  | _ => False

def above (u v : N) : Prop :=
  match u with
  | root => True
  | bridge => v = bridge ∨ v = sent ∨ v = hub ∨ v = bot ∨ side false v
  | fork b => v = hub ∨ v = bot ∨ side b v
  | hub => v = hub ∨ v = bot
  | stem b i => below b i v
  | _ => u = v

set_option maxHeartbeats 3000000 in
lemma above_step {u v : N} (hu : F.valid u) (hv : F.valid v) :
    above u v ↔ u = v ∨ ∃ p ∈ F.inp v, above u p := by
  cases v with
  | stem b i =>
    cases i with
    | zero =>
      cases u <;> cases h : F.net <;> simp [inp,above,side,below,h,valid] at hu hv ⊢
    | succ i =>
      cases u <;> simp [inp,above,side,below]
      cases b <;> cases ‹Bool› <;> simp_all <;> omega
  | tip b i =>
    cases u <;> simp [inp,above,side,below,valid] at hu hv ⊢
    cases b <;> cases ‹Bool› <;> simp_all <;> omega
  | fork b =>
    cases b <;> cases u <;> simp [inp,above,side,below]
  | _ =>
    cases u <;> simp [inp,above,side,below]

variable {F} (hs : F.Sound)
include hs

theorem reach_iff {u v : N} (hu : F.valid u) (hv : F.valid v) :
    Reach F.graph (F.code u) (F.code v) ↔ above u v := by
  induction hd : depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rw [F.above_step hu hv]
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_tail h with he|⟨x,hx,e⟩
      · exact .inl (F.inj hs hv hu he).symm
      obtain ⟨z,y,hz,hy,rfl,he⟩ := F.unpackArc e
      obtain rfl := F.inj hs (F.out_valid hz hy) hv he
      exact .inr ⟨z,(F.dual hz hv).mp hy,
        (ih _ ((F.depth_lt hy).trans_eq hd) hz rfl).mp hx⟩
    rintro (rfl|⟨p,hp,ha⟩)
    · exact .refl
    have hp' := F.inp_valid hv hp
    have e := (F.dual hp' hv).mpr hp
    exact ((ih _ ((F.depth_lt e).trans_eq hd) hp' rfl).mpr ha).tail (F.arcs hp' e)

lemma lca {u v w : N} (hu : F.valid u) (hv : F.valid v) (hw : F.valid w)
    (h₁ : above w u) (h₂ : above w v)
    (least : ∀ z, F.valid z → above z u → above z v → above z w) :
    Lca F.graph (F.code u) (F.code v) (F.code w) := by
  refine ⟨F.code_mem hw,(reach_iff hs hw hu).mpr h₁,(reach_iff hs hw hv).mpr h₂,?_⟩
  intro t ht h₁ h₂
  obtain ⟨z,hz,rfl⟩ := F.unpack ht
  exact (reach_iff hs hz hw).mpr (least z hz ((reach_iff hs hz hu).mp h₁)
    ((reach_iff hs hz hv).mp h₂))

lemma lca_unique {x y u v : Vertex}
    (h : Lca F.graph x y u) (g : Lca F.graph x y v) : u = v := by
  obtain ⟨p,hp,rfl⟩ := F.unpack h.1
  obtain ⟨q,hq,rfl⟩ := F.unpack g.1
  rcases compare hs hp hq (g.2.2.2 _ h.1 h.2.1 h.2.2.1) with eq|lt
  · rw [eq]
  rcases compare hs hq hp (h.2.2.2 _ g.1 g.2.1 g.2.2.1) with eq|lt'
  · rw [eq]
  exact (lt.not_ge lt'.le).elim

end LevelOneTriples.Witness.Frame
