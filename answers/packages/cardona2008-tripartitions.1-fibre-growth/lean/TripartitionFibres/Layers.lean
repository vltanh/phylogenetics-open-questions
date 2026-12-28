module

public import TripartitionFibres.LayerGraph

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} (w : Layout n) {i j : Fin n} {x y : V n}

theorem outD (i : Fin n) (x : V n) :
    edge w (donor w i) x ↔ x = gate i ∨ x = afterS w i := by
  rw [out_form]
  have hd (j : Fin n) : donor w i = donor w j ↔ i = j := by
    simp [donor,Fin.ext_iff,w.donor.eq_iff]
  have hp (j : Fin n) : donor w i ≠ primary w j :=
    fun h => w.separate i j (congrArg Fin.val (V.atP.inj h))
  have hg (j : Fin n) : donor w i ≠ gate j := by simp [donor]
  simp [hd,hp,hg]

theorem outP (i : Fin n) (x : V n) :
    edge w (primary w i) x ↔ x = gate i ∨ x = pKid w i := by
  rw [out_form]
  have hp (j : Fin n) : primary w i = primary w j ↔ i = j :=
    ⟨fun h => w.primary.injective (congrArg Fin.val (V.atP.inj h)),fun h => h ▸ rfl⟩
  have hd (j : Fin n) : primary w i ≠ donor w j :=
    fun h => w.separate j i (congrArg Fin.val (V.atP.inj h.symm))
  have hg (j : Fin n) : primary w i ≠ gate j := by simp [primary]
  simp [hd,hp,hg]

theorem outG (i : Fin n) (x : V n) : edge w (gate i) x ↔ x = gKid w i := by
  simp [out_form,donor,primary]

theorem outL (i : Fin n) (x : V n) : ¬ edge w (label i) x := by
  simp [out_form,donor,primary]

theorem outC (x : V n) : ¬ edge w (lastV n) x := by
  have hp (j : Fin n) : lastV n ≠ primary w j :=
    fun h => (w.top j).ne (congrArg Fin.val (V.atP.inj h.symm))
  have hd (j : Fin n) : lastV n ≠ donor w j :=
    fun h => ((w.span j).trans (w.top j)).ne (congrArg Fin.val (V.atP.inj h.symm))
  have hg (j : Fin n) : lastV n ≠ gate j := by simp [lastV]
  simp [out_form,hp,hd,hg]

def Parent (w : Layout n) (v : V n) :=
  ∃ t, (net w).arc v t = true ∧ (net w).inDegree t = 1

theorem parent (h : edge w x y) (hy : ∀ i, y ≠ gate i) : Parent w x := by
  have hn : y ≠ startV n := by intro he;have := tick w h;rw [he] at this;simp [startV,stamp] at this
  exact ⟨y,(net_arc _).mpr h,by rw [indeg,ite_eq_right hn,ite_eq_right
    (show ¬ ∃ i, y = gate i from fun ⟨i,h⟩ => hy i h)]⟩

theorem outDeg (v : V n) :
    ((net w).outDegree v = 0 ∧ ∃ i, taxon i = v) ∨
    ((net w).outDegree v = 2 ∧ (∀ i, v ≠ gate i) ∧ Parent w v) ∨
    ((net w).outDegree v = 1 ∧ (∃ i, v = gate i) ∧ Parent w v) := by
  have two (x y : V n) (i : Fin n) (h : ∀ z, edge w x z ↔ z = gate i ∨ z = y)
      (ht : ∀ j, x ≠ gate j) (hy : ∀ j, y ≠ gate j) :
      (net w).outDegree x = 2 ∧ (∀ j, x ≠ gate j) ∧ Parent w x := by
    refine ⟨?_,ht,parent w ((h y).mpr (Or.inr rfl)) hy⟩
    rw [← card_succ]
    exact card_eq_two.mpr ⟨gate i,y,Ne.symm (hy _),by ext z;rw [mem_succ,net_arc,h,mem_insert,mem_singleton]⟩
  have dead (z : V n) (h : ∀ y, ¬ edge w z y) : (net w).outDegree z = 0 := by
    rw [← card_succ,card_eq_zero]
    ext y
    rw [mem_succ,net_arc]
    simp [h]
  cases v with
  | label j => exact Or.inl ⟨dead _ (outL w j),j.succ,by simp [taxon]⟩
  | gate j =>
    refine Or.inr (Or.inr ⟨?_,⟨j,rfl⟩,parent w ((outG w _ _).mpr rfl) ?_⟩)
    · rw [← card_succ]
      exact card_eq_one.mpr ⟨_,by ext z;rw [mem_succ,net_arc,outG,mem_singleton]⟩
    · intro i
      unfold gKid
      split <;> simp [afterP]
  | atP t =>
    rcases slots w t with h|⟨j,h⟩|⟨j,h⟩ <;> rw [h]
    · exact Or.inl ⟨dead _ (outC w),0,by simp [taxon]⟩
    · exact Or.inr (Or.inl (two _ _ j (outD w j) (by simp [donor]) (by simp [afterS])))
    · exact Or.inr (Or.inl (two _ _ j (outP w j) (by simp [primary])
        (by intro i;unfold pKid;split <;> simp [afterP])))

theorem spine_next {s t : Fin (2*n+1)} (h : s.val+1 = t.val) :
    (net w).reaches (atP s) (atP t) := by
  rcases w.total s.val (by omega) with ⟨i,hi⟩|⟨i,hi⟩
  · exact edge_reaches ((net_arc _).mpr
      (Or.inl ⟨i,hi ▸ h,congrArg atP (Fin.ext hi)⟩))
  · have e : atP s = primary w i := congrArg atP (Fin.ext hi)
    have hs : (net w).arc (step w i) (atP t) = true :=
      (net_arc _).mpr (Or.inr ⟨i,hi ▸ h,rfl⟩)
    rw [e]
    unfold step at hs
    split at hs
    · exact reaches_trans (v := gate i) (edge_reaches ((net_arc (y:=gate i) _).mpr (Or.inr rfl))) (edge_reaches hs)
    exact edge_reaches hs

theorem line {s t : Fin (2*n+1)} (h : s.val ≤ t.val) :
    (net w).reaches (atP s) (atP t) := by
  induction t using WellFounded.induction (measure (fun x : Fin (2*n+1) => x.val)).wf with
  | h t ih =>
    by_cases he : s.val = t.val
    · rw [Fin.ext he];exact reaches_self _
    let u : Fin (2*n+1) := ⟨t.val-1,by omega⟩
    have hu : u.val = t.val-1 := rfl
    have ht : u.val < t.val := by omega
    exact reaches_trans (ih u ht (by omega)) (spine_next w (by omega))

theorem line_iff (s t : Fin (2*n+1)) :
    (net w).reaches (atP s) (atP t) ↔ s.val ≤ t.val := by
  exact ⟨fun h => by have := monotone w h;simp [stamp] at this;omega,line w⟩

theorem reach_gate (i : Fin n) : (net w).reaches (primary w i) (gate i) :=
  edge_reaches ((net_arc _).mpr (Or.inr rfl))

theorem reach_label (i : Fin n) : (net w).reaches (primary w i) (label i) := by
  have h : (net w).reaches (tail w i) (label i) := edge_reaches ((net_arc _).mpr rfl)
  unfold tail at h
  split at h
  · exact h
  exact reaches_trans (reach_gate w i) h

theorem all_from (v : V n) : (net w).reaches (startV n) v := by
  cases v with
  | atP t => exact line w (Nat.zero_le _)
  | gate i => exact reaches_trans (line w (Nat.zero_le _)) (reach_gate w i)
  | label i => exact reaches_trans (line w (Nat.zero_le _)) (reach_label w i)

theorem rooted : (net w).Valid := ⟨all_from w,acyclic w⟩

theorem leaf_zero (i : Fin (n+1)) : (net w).outDegree (taxon i) = 0 := by
  rw [← card_succ,card_eq_zero]
  ext x
  rw [mem_succ,net_arc,taxon]
  split <;> simp [outC,outL]

theorem taxon_inj : Function.Injective (taxon (n:=n)) := by
  intro i j
  unfold taxon
  cases hi : finSuccEquiv n i <;> cases hj : finSuccEquiv n j <;> simp [lastV]
  · exact (finSuccEquiv n).injective (hi.trans hj.symm)
  · exact fun he => (finSuccEquiv n).injective (hi.trans ((congrArg some he).trans hj.symm))

theorem binary (hn : 0 < n) : (net w).treeChildBinary := by
  have hd : ∀ v : V n, v ≠ startV n → (∀ j, v ≠ gate j) → (net w).inDegree v = 1 := by
    intro v h hn
    rw [indeg,ite_eq_right h,ite_eq_right (show ¬ ∃ j, v = gate j from fun ⟨j,h⟩ => hn j h)]
  refine ⟨all_from w,acyclic w,by rw [indeg];exact ite_eq_left rfl,?_,taxon_inj,?_,?_,?_,?_⟩
  · change (net w).outDegree (startV n) = _
    rcases outDeg w (startV n) with ⟨_,i,he⟩|⟨hh,_⟩|⟨_,⟨j,hj⟩,_⟩
    · unfold taxon at he
      split at he <;> simp [startV,lastV,Fin.ext_iff] at he
      omega
    · exact hh
    · cases hj
  · intro v
    exact ⟨fun h => by rcases outDeg w v with ⟨_,l⟩|⟨h',_⟩|⟨h',_⟩ <;> first | exact l | omega,
      fun ⟨i,e⟩ => e ▸ leaf_zero w i⟩
  · intro i
    apply hd
    · change taxon _ ≠ _
      unfold taxon
      split <;> simp [startV,lastV,Fin.ext_iff]; omega
    · intro j
      change taxon _ ≠ _
      unfold taxon
      split <;> simp [lastV]
  · intro v hv hp
    rcases outDeg w v with ⟨h,_⟩|⟨h,ht,_⟩|⟨h,⟨j,hj⟩,_⟩
    · omega
    · exact Or.inl ⟨hd _ hv ht,h⟩
    · exact Or.inr ⟨by rw [hj,indeg];simp [startV],h⟩
  · intro v hp
    rcases outDeg w v with ⟨h,_⟩|⟨_,_,h⟩|⟨_,_,h⟩
    · omega
    · exact h
    · exact h

end Layers

end TripartitionFibresChallenge
