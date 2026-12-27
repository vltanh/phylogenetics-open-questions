module
public import CherryDeficit.Graph
@[expose] public noncomputable section
namespace CherryDeficit
open Finset CherryDeficit.Tree

variable {X : Finset ℕ} {N : Network} {A : Finset Edge} {t : Tree}

theorem conserve (h : TreeChild X N) (sw : Switching N A) (m : ℕ → ℕ) :
    m N.root + ∑ v ∈ N.verts, ∑ w ∈ after A v, m w = ∑ v ∈ N.verts, m v := by
  have side (v) : after A v = N.verts.filter fun w => (v,w) ∈ A := by
    ext w;rw [in_after,mem_filter]
    exact ⟨fun e => ⟨(h.arcs (sw.1 e)).2,e⟩,And.right⟩
  have back (w) : before A w = N.verts.filter fun v => (v,w) ∈ A := by
    ext v;rw [in_before,mem_filter]
    exact ⟨fun e => ⟨(h.arcs (sw.1 e)).1,e⟩,And.right⟩
  have root : before A N.root = ∅ := by
    ext;rw [in_before];simp;exact fun e => h.nonroot (sw.1 e) rfl
  calc
    _ = m N.root + ∑ v ∈ N.verts, ∑ w ∈ N.verts, if (v,w) ∈ A then m w else 0 := by
      simp only [side,sum_filter]
    _ = ∑ w ∈ N.verts, ((if N.root = w then m w else 0) +
        ∑ v ∈ N.verts, if (v,w) ∈ A then m w else 0) := by
      rw [sum_comm,sum_add_distrib,sum_ite_eq,ite_eq_left h.2.1]
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      rw [← sum_filter,← back,sum_const,smul_eq_mul]
      by_cases e : w = N.root
      · simp [e,root]
      simp [Ne.symm e,sw.2 w hw e]

theorem read_labels (h : TreeChild X N) (sw : Switching N A)
    (rd : Reads X A N.root t) (x : ℕ) :
    (labels t).count x = if x ∈ X then 1 else 0 := by
  classical
  let : Nonempty Tree := ⟨t⟩
  choose! T allT using readings h sw
  let m := fun v => (labels (T v)).count x
  have unique {v u} (hv : v ∈ N.verts) (r : Reads X A v u) :
      m v = (labels u).count x :=
    List.perm_iff_count.mp ((allT v hv).unique r).permutation x
  have part {v u} (r : Reads X A v u) :
      (labels u).count x = (if x ∈ X ∧ x = v then 1 else 0) + ∑ w ∈ after A v, m w := by
    have down (w) (e : w ∈ after A v) := (h.arcs (sw.1 (in_after.mp e))).2
    have miss (e : (after A v).Nonempty) : ¬(x ∈ X ∧ x = v) := by
      rintro ⟨a,rfl⟩
      obtain ⟨w,b⟩ := e
      have z := in_after.mpr (sw.1 (in_after.mp b))
      rw [h.terminal a] at z;contradiction
    cases r with
    | leaf v a b => by_cases z : x = v <;> simp [labels,b,z,a,eq_comm]
    | unary p a =>
      rw [ite_eq_right (miss (by simp [p])),p,sum_singleton,zero_add,unique (down _ (by simp [p])) a]
    | fork ne p a b =>
      rw [ite_eq_right (miss (by simp [p])),p,Finset.sum_pair ne,zero_add,
        unique (down _ (by simp [p])) a,unique (down _ (by simp [p])) b,
        labels,List.count_append]
  have eq : (∑ v ∈ N.verts, m v) =
      ∑ v ∈ N.verts, ((if x ∈ X ∧ x = v then 1 else 0) + ∑ w ∈ after A v, m w) :=
    sum_congr rfl fun v hv => part (allT v hv)
  rw [←conserve h sw m,sum_add_distrib] at eq
  have value := Nat.add_right_cancel eq
  rw [←unique h.2.1 rd,value]
  by_cases e : x ∈ X
  · simp [e,h.1 e]
  simp [e]

theorem display_on (h : TreeChild X N) (ht : Displays X N t) : On X t := by
  obtain ⟨_,sw,r⟩ := ht
  constructor
  · exact List.nodup_iff_count_le_one.mpr fun x => by rw [read_labels h sw r];split <;> omega
  ext x
  rw [List.mem_toFinset,←List.count_pos_iff,read_labels h sw r];split <;> simp_all

end CherryDeficit
