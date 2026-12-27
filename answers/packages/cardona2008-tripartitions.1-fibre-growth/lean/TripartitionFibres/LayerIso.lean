module

public import TripartitionFibres.SameSet
public import TripartitionFibres.LayerCount
public import Mathlib.Order.Preorder.Finite

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} (w : Layout n) {i j : Fin n} {x y : V n}

variable {w} {u : Layout n} {e : V n ≃ V n} (a : Relabel (net w) (net u) e)
include a

theorem label_fixed (i : Fin n) : e (label i) = label i := by
  have h : e (taxon i.succ) = taxon i.succ := a.leaf i.succ
  simpa [taxon] using h

theorem position_fixed (t : Fin (2*n+1)) : e (atP t) = atP t := by
  have aux (i : Fin (2*n+1)) : ∃ j, e (atP i) = atP j := by
    cases he : e (atP i) with
    | atP j => exact ⟨j,rfl⟩
    | gate j =>
      have hh := a.inD (atP i)
      rw [he,indeg,indeg] at hh
      simp [startV] at hh
      split at hh <;> contradiction
    | label j =>
      have h := e.injective (he.trans (label_fixed a j).symm)
      cases h
  choose f hf using aux
  have hm : StrictMono f := by
    intro i j hij
    have hr := (a.reach _ _).mp (line w (s:=i) (t:=j) hij.le)
    rw [hf,hf,line_iff] at hr
    exact lt_of_le_of_ne hr (fun eq => hij.ne (V.atP.inj
      (e.injective ((hf i).trans ((congrArg atP eq).trans (hf j).symm)))))
  simpa [hm.eq_id] using hf t

theorem copies_primary (i : Fin n) : w.p i ≤ u.p i := by
  have hh := (a.reach _ _).mp (reach_label w i)
  unfold primary at hh
  rw [position_fixed a,label_fixed a,label_reach] at hh
  simp [stamp] at hh
  omega

theorem primary_fixed (i : Fin n) : e (primary w i) = primary u i := by
  have eq := (copies_primary a i).antisymm (copies_primary a.symm i)
  unfold primary
  rw [position_fixed a]
  exact congrArg atP (Fin.ext eq)

theorem gate_fixed (hp : w.pivot = u.pivot) (i : Fin n) : e (gate i) = gate i := by
  by_cases h : w.pivot i
  · have hh : (net w).arc (primary w i) (gate i) = true := (net_arc _).mpr (Or.inr rfl)
    rw [a.edge,primary_fixed a,net_arc,outP] at hh
    have hd := a.inD (gate i)
    rcases hh with he | he
    · exact he
    rw [he,pKid,← hp,ite_eq_left h,indeg,indeg] at hd
    simp [startV] at hd
  · have hh : (net w).arc (gate i) (label i) = true :=
      (net_arc _).mpr (show gate i = tail w i by simp [tail,h])
    rw [a.edge,label_fixed a,net_arc] at hh
    change e (gate i) = tail u i at hh
    simpa [tail,← hp,h] using hh

theorem relabel_inj (hp : w.pivot = u.pivot) : w.s = u.s ∧ w.p = u.p := by
  refine ⟨funext fun i => ?_,funext fun i => (copies_primary a i).antisymm (copies_primary a.symm i)⟩
  have hh : (net w).arc (donor w i) (gate i) = true := (net_arc _).mpr (Or.inl rfl)
  rw [a.edge,gate_fixed a hp,net_arc] at hh
  rcases hh with he | he
  · unfold donor at he
    rw [position_fixed a] at he
    exact congrArg Fin.val (V.atP.inj he)
  have he' := e.injective (he.trans (primary_fixed a i).symm)
  exact (w.separate i i (congrArg Fin.val (V.atP.inj he'))).elim

omit a in
theorem layer_bound (hn : 0 < n) {r : ℕ} {P : Layout n → Prop} (B : Family n r P) :
    ∃ G : Fin r → Network (n+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  obtain ⟨w,_,hp,he⟩ := B
  refine ⟨fun i => net (w i),fun i => binary _ hn,
    fun i j => layouts_share hn (hp i j),?_⟩
  rintro i j hn ⟨e,hr,hl,ha⟩
  have a : Relabel (net (w i)) (net (w j)) e := ⟨hr,hl,ha⟩
  exact hn (he i j (relabel_inj a (hp i j)).1 (relabel_inj a (hp i j)).2)

end Layers

end TripartitionFibresChallenge
