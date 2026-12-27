module

public import LevelOneTriples.KWRoot

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

def fromLane (b : Bool) (i : ℕ) : N → Prop
  | lane d j | fork d j | mark d j => b = d ∧ j ≤ i
  | stem d _ | tip d _ => b = d
  | hub j | bot j => j ≤ i
  | _ => False

def fromFork (b : Bool) (i : ℕ) : N → Prop
  | fork d j | mark d j => b = d ∧ j = i
  | stem d _ | tip d _ => b = d ∧ i = 0
  | hub j | bot j => j = i
  | _ => False

def below (b : Bool) (i : ℕ) : N → Prop
  | tip d j | stem d j => b = d ∧ i ≤ j
  | _ => False

def above (u v : N) : Prop :=
  match u with
  | root => True
  | bridge => v ≠ root ∧ v ≠ sent
  | lane b i => fromLane b i v
  | fork b i => fromFork b i v
  | hub i => v = hub i ∨ v = bot i
  | stem b i => below b i v
  | _ => u = v

set_option maxHeartbeats 3000000 in
lemma above_step {u v : N} (hu : F.valid u) (hv : F.valid v) :
    above u v ↔ u = v ∨ ∃ p ∈ F.inp v, above u p := by
  cases v with
  | stem b i =>
    cases i <;> cases u <;> simp [inp,above,fromFork,fromLane,below,valid] at hu hv ⊢ <;> grind
  | lane b i =>
    cases u <;> simp [inp,above,fromFork,fromLane,below,valid] at hu hv ⊢
    all_goals split_ifs <;> simp <;> grind
  | _ =>
    cases u <;> simp [inp,above,fromFork,fromLane,below,valid] at hu hv ⊢ <;> grind

variable {F} (hs : F.Sound)
include hs

theorem reach_iff {u v : N} (hu : F.valid u) (hv : F.valid v) :
    Reach F.graph (F.code u) (F.code v) ↔ above u v := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rw [F.above_step hu hv]
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_tail h with he|⟨x,hx,e⟩
      · exact .inl (F.inj hs hv hu he).symm
      obtain ⟨z,y,hz,hy,rfl,he⟩ := F.unpackArc e
      obtain rfl := F.inj hs (F.out_valid hz hy) hv he
      exact .inr ⟨z,(F.dual hz hv).mp hy,
        (ih _ ((F.depth_lt hz hy).trans_eq hd) hz rfl).mp hx⟩
    rintro (rfl|⟨p,hp,ha⟩)
    · exact .refl
    have hp' := F.inp_valid hv hp
    have e := (F.dual hp' hv).mpr hp
    exact ((ih _ ((F.depth_lt hp' e).trans_eq hd) hp' rfl).mpr ha).tail (F.arcs hp' e)

lemma lca {u v w : N} (hu : F.valid u) (hv : F.valid v) (hw : F.valid w)
    (h₁ : above w u) (h₂ : above w v)
    (least : ∀ z, F.valid z → above z u → above z v → above z w) :
    Lca F.graph (F.code u) (F.code v) (F.code w) := by
  refine ⟨F.code_mem hw,(reach_iff hs hw hu).mpr h₁,(reach_iff hs hw hv).mpr h₂,?_⟩
  intro t ht h₁ h₂
  obtain ⟨z,hz,rfl⟩ := F.unpack ht
  exact (reach_iff hs hz hw).mpr (least z hz ((reach_iff hs hz hu).mp h₁)
    ((reach_iff hs hz hv).mp h₂))

end LevelOneTriples.KW.Frame
