module

public import LevelOneTriples.WLabels
public import LevelOneTriples.KDefs

@[expose] public noncomputable section

namespace LevelOneTriples.KW
open Finset Witness

/-- The lane at index i spans forks zero through i. Each pair of forks
at the same index feeds one hybrid. The ordered tips attach at fork zero. -/
inductive N where
  | root | bridge | lane (b : Bool) (i : ℕ) | fork (b : Bool) (i : ℕ) | hub (i : ℕ)
  | stem (b : Bool) (i : ℕ) | tip (b : Bool) (i : ℕ)
  | sent | bot (i : ℕ) | mark (b : Bool) (i : ℕ)
  deriving DecidableEq

open N

structure Frame extends OrderData where
  k : ℕ
  hk : 2 ≤ k

namespace Frame
variable (F : Frame)

def code : N → Vertex
  | root => .internal 0
  | bridge => .internal 1
  | lane b i => .internal (2+b.toNat+7*i)
  | fork b i => .internal (4+b.toNat+7*i)
  | hub i => .internal (6+7*i)
  | stem b i => .internal (7+b.toNat+7*i)
  | tip b i => .leaf (F.name b i)
  | sent => .leaf .sentinel
  | bot i => .leaf (kDrop i)
  | mark b i => .leaf (kMark b i)

def nodes : Finset N :=
  {root,bridge,sent} ∪ ((range F.k).image hub ∪ (range F.k).image bot) ∪
    univ.biUnion (fun b : Bool =>
      (Ico 1 F.k).image (lane b) ∪ (range F.k).image (fork b) ∪
      (Ico 1 F.k).image (mark b) ∪ (range (F.last b)).image (stem b) ∪
      (range (F.last b+1)).image (tip b))

def valid : N → Prop
  | root | bridge | sent => True
  | lane _ i | mark _ i => 1 ≤ i ∧ i < F.k
  | fork _ i | hub i | bot i => i < F.k
  | stem b i => i < F.last b
  | tip b i => i ≤ F.last b

@[simp] lemma nodes_iff (v : N) : v ∈ F.nodes ↔ F.valid v := by
  cases v <;> simp [nodes,valid]
  all_goals cases ‹Bool› <;> simp

def out : N → Finset N
  | root => {bridge,sent}
  | bridge => {lane false (F.k-1),lane true (F.k-1)}
  | lane b i => {fork b i, if i = 1 then fork b 0 else lane b (i-1)}
  | fork b i => {hub i, if i = 0 then stem b 0 else mark b i}
  | hub i => {bot i}
  | stem b i => {tip b i,if i+1 < F.last b then stem b (i+1) else tip b (i+1)}
  | _ => ∅

def inp : N → Finset N
  | root => ∅
  | bridge | sent => {root}
  | lane b i => {if i+1 = F.k then bridge else lane b (i+1)}
  | fork b i => {lane b (max 1 i)}
  | hub i => {fork false i,fork true i}
  | bot i => {hub i}
  | mark b i => {fork b i}
  | stem b 0 => {fork b 0}
  | stem b (i+1) => {stem b i}
  | tip b i => {stem b (min i (F.last b-1))}

def graph : Network :=
  ⟨F.nodes.image F.code, F.nodes.biUnion fun u => (F.out u).image fun v => (F.code u,F.code v),
    F.code root⟩

def Sound : Prop := ∃ O c, Arranged F.toOrderData O c

set_option maxHeartbeats 2200000 in
lemma inj (hs : F.Sound) {u v : N} (hu : F.valid u) (hv : F.valid v)
    (he : F.code u = F.code v) : u = v := by
  obtain ⟨O,c,A⟩ := hs
  cases u <;> cases v <;> simp [code,valid,kMark,kDrop] at hu hv he ⊢
  all_goals try split_ifs at he
  all_goals try simp at he
  all_goals try omega
  all_goals try exact (A.apart _ _ hu).1 he |>.elim
  all_goals try exact (A.apart _ _ hu).2.1 he |>.elim
  all_goals try exact (A.apart _ _ hu).2.2 _ he |>.elim
  all_goals try exact (A.apart _ _ hv).1 he.symm |>.elim
  all_goals try exact (A.apart _ _ hv).2.1 he.symm |>.elim
  all_goals try exact (A.apart _ _ hv).2.2 _ he.symm |>.elim
  all_goals try solve | cases ‹Bool› <;> cases ‹Bool› <;> simp_all <;> omega
  all_goals try solve | cases ‹Bool› <;> simp_all <;> omega
  rename_i b i d j
  have eq : b = d := (A.colour _ _ hu).symm.trans ((congrArg c he).trans (A.colour _ _ hv))
  subst d
  exact ⟨rfl,A.unique _ _ _ hu hv he⟩

lemma out_valid {u v : N} (hu : F.valid u) (h : v ∈ F.out u) : F.valid v := by
  have hk := F.hk
  cases u <;> simp [out,valid] at hu h
  all_goals rcases h with rfl|h
  all_goals try split at h
  all_goals try subst v
  all_goals simp only [valid]
  all_goals first | exact F.pos _ | omega

lemma inp_valid {u v : N} (hv : F.valid v) (h : u ∈ F.inp v) : F.valid u := by
  have hk := F.hk
  cases v with
  | stem b i => cases i <;> simp [inp,valid] at h hv <;> subst u <;> simp [valid] <;> omega
  | tip b i =>
    simp [inp] at h
    subst u
    simp only [valid]
    have := F.pos b
    omega
  | hub i => simp [inp] at h; rcases h with rfl|rfl <;> exact hv
  | lane b i =>
    simp [inp,valid] at h hv
    split at h <;> subst u <;> simp [valid]
    omega
  | root => simp [inp] at h
  | bridge | sent | bot _ => simp [inp,valid] at h hv; subst u; simp_all [valid]
  | mark _ _ | fork _ _ => simp [inp,valid] at h hv; subst u; simp [valid]; omega

end Frame
end LevelOneTriples.KW
