module

public import LevelOneTriples.WLabels

@[expose] public noncomputable section

namespace LevelOneTriples.Witness
open Finset

inductive N where
  | root | bridge | fork (b : Bool) | hub
  | stem (b : Bool) (i : ℕ) | tip (b : Bool) (i : ℕ)
  | sent | bot | pad (i : ℕ)
  deriving DecidableEq

open N

structure Frame extends OrderData where
  net : Bool
  extra : ℕ
  compat : net = true → extra = 0

namespace Frame

variable (F : Frame)

def code : N → Vertex
  | root => .internal 0
  | bridge => .internal 1
  | fork b => .internal (if b then 3 else 2)
  | hub => .internal 4
  | stem b i => .internal ((if b then 6 else 5)+2*i)
  | tip b i => .leaf (F.name b i)
  | sent => .leaf .sentinel
  | bot => .leaf .bottom
  | pad i => .leaf (.dummy i)

def nodes : Finset N :=
  {root} ∪
    (if F.net then {bridge, fork false, fork true, hub, sent, bot} else ∅) ∪
    (range F.extra).image pad ∪
    univ.biUnion (fun b : Bool =>
      (range (F.last b)).image (stem b) ∪ (range (F.last b+1)).image (tip b))

def valid : N → Prop
  | root => True
  | bridge | fork _ | hub | sent | bot => F.net = true
  | stem b i => i < F.last b
  | tip b i => i ≤ F.last b
  | pad i => i < F.extra

@[simp] lemma nodes_iff (v : N) : v ∈ F.nodes ↔ F.valid v := by
  cases v <;> cases h : F.net <;> simp [nodes,valid,h]
  all_goals cases ‹Bool› <;> simp

def treePorts : Finset N := {stem false 0, stem true 0} ∪ (range F.extra).image pad

def out : N → Finset N
  | root => if F.net then {bridge,fork true} else F.treePorts
  | bridge => {sent,fork false}
  | fork b => {hub,stem b 0}
  | hub => {bot}
  | stem b i => {tip b i,if i+1 < F.last b then stem b (i+1) else tip b (i+1)}
  | _ => ∅

def inp : N → Finset N
  | root => ∅
  | bridge | fork true | pad _ => {root}
  | fork false => {bridge}
  | hub => {fork false,fork true}
  | sent => {bridge}
  | bot => {hub}
  | stem b 0 => if F.net then {fork b} else {root}
  | stem b (i+1) => {stem b i}
  | tip b i => {stem b (min i (F.last b-1))}

def graph : Network :=
  ⟨F.nodes.image F.code, F.nodes.biUnion fun u => (F.out u).image fun v => (F.code u,F.code v),
    F.code root⟩

def Sound : Prop := ∃ O c, Arranged F.toOrderData O c

set_option maxHeartbeats 1000000 in
lemma inj (hs : F.Sound) {u v : N} (hu : F.valid u) (hv : F.valid v)
    (he : F.code u = F.code v) : u = v := by
  obtain ⟨O,c,A⟩ := hs
  cases u <;> cases v <;> simp [code,valid] at hu hv he ⊢
  all_goals try solve | (split_ifs at he <;> simp_all <;> omega) | omega
  all_goals try exact (A.apart _ _ hu).1 he |>.elim
  all_goals try exact (A.apart _ _ hu).2.1 he |>.elim
  all_goals try exact (A.apart _ _ hu).2.2 _ he |>.elim
  all_goals try exact (A.apart _ _ hv).1 he.symm |>.elim
  all_goals try exact (A.apart _ _ hv).2.1 he.symm |>.elim
  all_goals try exact (A.apart _ _ hv).2.2 _ he.symm |>.elim
  rename_i b i d j
  have eq : b = d := (A.colour _ _ hu).symm.trans ((congrArg c he).trans (A.colour _ _ hv))
  subst d
  exact ⟨rfl,A.unique _ _ _ hu hv he⟩

lemma out_valid {u v : N} (hu : F.valid u) (h : v ∈ F.out u) : F.valid v := by
  cases u <;> simp [out,valid] at hu h
  · split at h
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    simp [treePorts] at h
    rcases h with rfl|rfl|⟨i,hi,rfl⟩
    · exact F.pos _
    · exact F.pos _
    · exact hi
  · rcases h with rfl|rfl <;> exact hu
  · rcases h with rfl|rfl
    · exact hu
    · exact F.pos _
  · subst v; exact hu
  · rcases h with rfl|h
    · exact le_of_lt hu
    split at h <;> subst v <;> simp only [valid] <;> omega

lemma inp_valid {u v : N} (hv : F.valid v) (h : u ∈ F.inp v) : F.valid u := by
  cases v with
  | fork b => cases b <;> simp [inp] at h <;> subst u <;> simp_all [valid]
  | stem b i =>
    cases i with
    | zero => simp [inp] at h; split at h <;> simp at h <;> subst u <;> simp_all [valid]
    | succ i => simp [inp] at h; subst u; exact Nat.lt_of_succ_lt hv
  | tip b i =>
    simp [inp] at h
    subst u
    simp only [valid]
    have := F.pos b
    omega
  | hub => simp [inp] at h; rcases h with rfl|rfl <;> exact hv
  | root => simp [inp] at h
  | _ => simp [inp] at h; subst u; simp_all [valid]

end Frame
end LevelOneTriples.Witness
