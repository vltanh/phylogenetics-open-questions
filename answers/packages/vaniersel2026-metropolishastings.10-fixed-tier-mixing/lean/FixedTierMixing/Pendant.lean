module

public import FixedTierMixing.Arcs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:edits` -/
theorem pendant_head (M : ArcBag) (u v p c q b : ℕ)
    (old : SimpleDAG (M + arc u v + arc p v + arc v c + arc q b))
    (clean : (p,c) ∉ M) (different : u ≠ q) (vb : v ≠ b)
    (outside : ∀ x ∈ ({p,c,q,u} : Finset ℕ), x ≠ v ∧ x ≠ b)
    (outV : noExit M v) (inV : noEntry M v) (outB : noExit M b) (inB : noEntry M b) :
    let A := M + arc u v + arc p v + arc v c + arc q b
    let B := M + arc u v + arc p c + arc q v + arc v b
    HeadEdit A B ∧ Legal A B ∧ HeadEdit B A := by
  intro A B
  have h : HeadEdit A B := ⟨M,u,v,p,c,q,b,rfl,rfl⟩
  refine ⟨h,head_legal h ?_⟩
  have hp := outside p (by simp)
  have hc := outside c (by simp)
  have hq := outside q (by simp)
  have hu := outside u (by simp)
  have core : SimpleDAG (M + arc p c) := bypass old (fun _ e => by simp [e])
    (earlier (earlier (earlier (earlier old.1)))) clean
    (y:=v) (by simp [arc]) (by simp [arc])
  have noV : noEntry (M + arc p c) v := keep_entry inV hc.1
  have noB : noEntry (M + arc p c) b := keep_entry inB hc.2
  have mv : noExit (M + arc p c) v := keep_exit outV hp.1
  have mb : noExit (M + arc p c) b := keep_exit outB hp.2
  have one := add_sink core (noV u) mv hu.1
  have fresh : (q,v) ∉ M + arc p c + arc u v := by
    rw [Multiset.mem_add]
    exact not_or.mpr ⟨noV q,by simp [arc,Ne.symm different]⟩
  have two := add_sink one fresh (keep_exit mv hu.1) hq.1
  have three := add_sink two ((keep_entry (keep_entry noB vb) vb) v)
    (keep_exit (keep_exit mb hu.2) hq.2) vb
  unfold B
  rw [add_right_comm M (arc u v) (arc p c)]
  exact three

/-- `lem:edits` -/
theorem pendant_tail (M : ArcBag) (u v p c q a b : ℕ)
    (old : SimpleDAG (M + arc v b + arc p u + arc u v + arc u c + arc q a))
    (clean : (p,c) ∉ M) (uv : u ≠ v) (ua : u ≠ a) (ub : u ≠ b)
    (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (outside : ∀ x ∈ ({p,c,q} : Finset ℕ), x ≠ u ∧ x ≠ v ∧ x ≠ a ∧ x ≠ b)
    (outU : noExit M u) (outV : noExit M v) (outA : noExit M a) (outB : noExit M b)
    (inU : noEntry M u) (inA : noEntry M a) (inB : noEntry M b) :
    let A := M + arc v b + arc p u + arc u v + arc u c + arc q a
    let B := M + arc v b + arc p c + arc q u + arc u v + arc u a
    TailEdit A B ∧ Legal A B ∧ TailEdit B A := by
  intro A B
  have h : TailEdit A B := .atHost (M + arc v b) p u v c q a
  refine ⟨h,tail_legal h ?_⟩
  have hp := outside p (by simp)
  have hc := outside c (by simp)
  have hq := outside q (by simp)
  have core : SimpleDAG (M + arc p c) := bypass old (fun _ e => by simp [e])
    (earlier (earlier (earlier (earlier (earlier old.1))))) clean
    (y:=u) (by simp [arc]) (by simp [arc])
  have mu : noExit (M + arc p c) u := keep_exit outU hp.1
  have mv : noExit (M + arc p c) v := keep_exit outV hp.2.1
  have ma : noExit (M + arc p c) a := keep_exit outA hp.2.2.1
  have mb : noExit (M + arc p c) b := keep_exit outB hp.2.2.2
  have noU : noEntry (M + arc p c) u := keep_entry inU hc.1
  have noA : noEntry (M + arc p c) a := keep_entry inA hc.2.2.1
  have noB : noEntry (M + arc p c) b := keep_entry inB hc.2.2.2
  have one := add_sink core (noU q) mu hq.1
  have two := add_sink one ((keep_exit mu hq.1) v) (keep_exit mv hq.2.1) uv
  have three := add_sink two ((keep_entry (keep_entry noA ua) va) u)
    (keep_exit (keep_exit ma hq.2.2.1) ua) ua
  have four := add_sink three ((keep_entry (keep_entry (keep_entry noB ub) vb) ab) v)
    (keep_exit (keep_exit (keep_exit mb hq.2.2.2) ub) ub) vb
  convert four using 1
  unfold B
  ac_rfl

end FixedTierMixing.Proof
