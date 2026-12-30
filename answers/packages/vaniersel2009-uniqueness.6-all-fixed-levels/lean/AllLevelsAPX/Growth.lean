module

public import AllLevelsAPX.Core

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {n k p v a c u x : ℕ} {B C : Finset ℕ}

namespace Bud

variable (w : Bud N n k p)

theorem outside_tip (core : Core N B) : w.t ∉ w.extended B := by
  intro h
  unfold extended at h
  split at h
  · exact w.taxon (core.blob.2.1 ((mem_insert.mp h).resolve_left w.ne.symm))
  · exact w.taxon (core.blob.2.1 h)

theorem branch_in (core : Core N B) : w.b ∈ w.extended B ↔ p ∈ B := by
  refine ⟨?_,w.b_mem⟩
  intro h
  by_contra no
  rw [extended,ite_eq_right no] at h
  exact w.branch (core.blob.2.1 h)

theorem core (base : Core N B) : Core w.grow (w.extended B) := by
  refine ⟨w.blob base,?_,?_⟩
  · intro v h no
    rcases mem_insert.mp h with rfl|v'
    · exact w.fresh_degrees.1
    rcases mem_insert.mp v' with rfl|hv
    · exact w.fresh_degrees.2.2.1
    exact (w.old_degrees hv).1.trans (base.outside _ hv (fun g => no (w.extends_set g)))
  · intro a c e h
    rcases w.edges e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,edge⟩
    · exact w.extends_set (base.upstream _ _ w.edge ((w.branch_in base).mp h))
    · exact w.b_mem ((w.old_mem w.dest).mp h)
    · exact (w.outside_tip base h).elim
    · exact w.extends_set (base.upstream _ _ edge ((w.old_mem (w.rt.2.2.2.1 _ edge).2).mp h))

theorem level (base : Core N B) : levelAtMost w.grow.toGraph k := by
  intro C hc
  have sub := (w.core base).contains w.rooted_grow hc
  apply le_trans _ (w.valid.2.2.2.1 B base.blob)
  apply card_le_card
  intro v hv
  obtain ⟨h,deg⟩ := mem_filter.mp hv
  rcases mem_insert.mp (hc.2.1 h) with rfl|v'
  · rw [w.fresh_degrees.1] at deg; contradiction
  rcases mem_insert.mp v' with rfl|hv
  · rw [w.fresh_degrees.2.2.1] at deg; contradiction
  · exact mem_filter.mpr ⟨(w.old_mem hv).mp (sub h),(w.old_degrees hv).1.symm.trans deg⟩

theorem reduced_grow (base : Core N B) : reduced w.grow.toGraph := by
  intro C hc maximal
  have eq := maximal _ (w.blob base) ((w.core base).contains w.rooted_grow hc)
  rw [← eq]
  let test := fun D : Finset ℕ => fun e : ℕ × ℕ => decide (e.1 ∈ D ∧ e.2 ∉ D)
  have count := w.valid.2.2.1 B base.blob (base.maximal w.rt).2
  apply count.trans
  have keep : (N.arcs.erase (w.u,p)).filter (test (w.extended B)) =
      (N.arcs.erase (w.u,p)).filter (test B) := by
    apply List.filter_congr
    intro e he
    obtain ⟨ha,hc⟩ := w.rt.2.2.2.1 _ (List.erase_subset he)
    simp only [test,w.old_mem ha,w.old_mem hc]
  change (N.arcs.filter (test B)).length ≤ (w.grow.arcs.filter (test (w.extended B))).length
  rw [((List.perm_cons_erase w.edge).filter _).length_eq]
  simp only [grow, List.filter_cons, keep]
  have agree : test (w.extended B) (w.u,w.b) = test B (w.u,p) := by
    simp only [test,w.old_mem w.source,w.branch_in base]
  rw [agree]
  split_ifs <;> simp
  omega

theorem old_label (ha : a < n) : w.grow.leaf a = N.leaf a := by simp [grow,ha.ne]
theorem new_label : w.grow.leaf n = w.t := by simp [grow]

theorem inject_leaf : Set.InjOn w.grow.leaf (↑(range (n+1)) : Set ℕ) := by
  intro x hx y hy eq
  rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hx) with a|rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hy) with b|e
  · rw [w.old_label a, w.old_label b] at eq
    exact w.valid.2.2.2.2.1 (mem_range.mpr a) (mem_range.mpr b) eq
  · rw [w.old_label a,e,w.new_label] at eq
    exact False.elim (w.nt (label_tip w.valid a).1 eq.symm)
  · rw [w.new_label,w.old_label b] at eq
    exact False.elim (w.nt (label_tip w.valid b).1 eq)
  · exact e.symm

theorem labels :
    (range (n+1)).image w.grow.leaf = w.grow.V.filter (fun v => w.grow.toGraph.outdeg v = 0) := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with h|rfl
    · rw [w.old_label h]
      obtain ⟨hv,out⟩ := label_tip w.valid h
      exact mem_filter.mpr ⟨w.old hv,(w.old_degrees hv).2.trans out⟩
    · rw [w.new_label]
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self ..), w.fresh_degrees.2.2.2⟩
  · intro h
    obtain ⟨hv,zero⟩ := mem_filter.mp h
    rcases mem_insert.mp hv with rfl|v'
    · rw [w.fresh_degrees.2.1] at zero; contradiction
    rcases mem_insert.mp v' with rfl|hv
    · exact mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_self _),w.new_label⟩
    · have h : v ∈ N.V.filter (fun x => N.toGraph.outdeg x = 0) :=
        mem_filter.mpr ⟨hv,(w.old_degrees hv).2.symm.trans zero⟩
      rw [← w.valid.2.2.2.2.2.1] at h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨a,mem_range.mpr (by have := mem_range.mp ha; omega),
        w.old_label (mem_range.mp ha)⟩

theorem valid_grow (base : Core N B) : Valid w.grow (n+1) k := by
  refine ⟨w.rooted_grow,w.nd,w.reduced_grow base,w.level base,w.inject_leaf,w.labels,?_⟩
  intro v hv ne
  rcases mem_insert.mp hv with rfl|h
  · exact Or.inl ⟨w.fresh_degrees.1,Or.inr w.fresh_degrees.2.1⟩
  rcases mem_insert.mp h with rfl|h
  · exact Or.inl ⟨w.fresh_degrees.2.2.1,Or.inl w.fresh_degrees.2.2.2⟩
  · rw [(w.old_degrees h).1,(w.old_degrees h).2]
    exact w.valid.2.2.2.2.2.2 _ h ne

end Bud

end AllLevelsAPX
