module

public import HybridBudget.Slim

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {N : Network}

lemma indeg_pred (N : Network) (v : Fin N.size) : indeg N v = (region (Inp (Arc N) v)).card := by
  classical
  unfold indeg
  refine card_bij' (fun e _ => e.1) (fun u _ => (u,v)) ?_ ?_ ?_ ?_
  · rintro ⟨u,w⟩ hw
    simp [Inp,Arc] at *
    exact hw.2 ▸ hw.1
  · intro u hu
    simp [Inp,Arc] at *
    exact hu
  · rintro ⟨u,w⟩ h
    simp at *
    exact h.2.symm
  intro u _
  rfl

lemma outdeg_pred (N : Network) (v : Fin N.size) : outdeg N v = (region (Arc N v)).card := by
  classical
  unfold outdeg
  refine card_bij' (fun e _ => e.2) (fun u _ => (v,u)) ?_ ?_ ?_ ?_
  · rintro ⟨w,u⟩ hw
    simp [Arc] at *
    exact hw.2 ▸ hw.1
  · intro u hu
    simp [Arc] at *
    exact hu
  · rintro ⟨w,u⟩ h
    simp at *
    exact h.2.symm
  intro u _
  rfl

lemma indeg_limit (h : BinaryOn N X) (v : Fin N.size) : indeg N v ≤ 2 := by
  have hv := h.2.2.2.2 v
  split at hv
  · exact hv.1.le.trans (by decide)
  rcases hv with p|p|p <;> omega

lemma outdeg_limit (h : BinaryOn N X) (v : Fin N.size) : outdeg N v ≤ 2 := by
  have hv := h.2.2.2.2 v
  split at hv
  · rcases hv.2 with p|p <;> omega
  rcases hv with p|p|p <;> omega

lemma join_iff (h : BinaryOn N X) (v : Fin N.size) : Join (Arc N) v ↔ Retic N v := by
  have le := indeg_limit h v
  rw [Join, one_iff, ← indeg_pred,Retic]
  omega

lemma mass_eq (h : BinaryOn N X) : mass (Arc N) = count N := by
  classical
  unfold mass count
  congr 1
  ext v
  simp [join_iff h]

lemma cap_iff (h : BinaryOn N X) : Cap (Arc N) k ↔ LevelAtMost N k := by
  classical
  have j : Join (Arc N) = Retic N := by funext v;exact propext (join_iff h v)
  unfold Cap
  rw [j]
  have eq : Ring (Arc N) = NonBridge N := by funext x y;rfl
  rw [eq]
  simp only [LevelAtMost,region,Path]

lemma frame_of_binary (h : BinaryOn N X) : Frame (Arc N) N.root := by
  refine ⟨h.1,fun u _ _ => h.2.1 u,?_,?_,?_⟩
  · intro v
    exact two_of_card ((indeg_pred N v) ▸ indeg_limit h v)
  · intro v
    exact two_of_card ((outdeg_pred N v) ▸ outdeg_limit h v)
  intro v j
  have i := (join_iff h _).mp j
  unfold Retic at i
  rw [one_iff,← outdeg_pred]
  have hv := h.2.2.2.2 v
  split at hv
  · omega
  rcases hv with p|p|p <;> omega

lemma label_of_binary (h : BinaryOn N X) (v : Fin N.size) (a : ℕ) (ha : N.taxon v = some a) :
    One (Inp (Arc N) v) ∧ ∀ w, ¬ Arc N v w := by
  have hv := h.2.2.2.2 v
  rw [ha] at hv
  have p : indeg N v ≤ 1 ∧ outdeg N v = 0 := by
    split at hv
    · rcases hv.2 with q|q
      · exact ⟨by omega,q.2.1⟩
      simp at q
    rcases hv with q|q|q
    · exact ⟨q.1.le,q.2.1⟩
    all_goals simp at q
  rw [one_iff,← indeg_pred]
  refine ⟨p.1,fun w e => ?_⟩
  have pos := card_pos.mpr (show (region (Arc N v)).Nonempty from ⟨w,mem_region.mpr e⟩)
  rw [← outdeg_pred,p.2] at pos
  exact lt_irrefl _ pos

lemma binary_labeling (h : BinaryOn N X) :
    ∃ L, Real (Arc N) N.root L X ∧ ∀ i v, N.taxon v = some i → L i = v := by
  classical
  have all (i : ℕ) : ∃ v, i ∈ X → N.taxon v = some i := by
    by_cases hi : i ∈ X
    · obtain ⟨v,p⟩ := (h.2.2.1 i).mp hi
      exact ⟨v, fun _ => p⟩
    exact ⟨N.root,fun t => (hi t).elim⟩
  choose L hl using all
  refine ⟨L,⟨frame_of_binary h,fun _ _ => h.2.1 _,?_,?_,?_⟩,?_⟩
  · exact fun i _ hi => (label_of_binary h _ i (hl i hi)).2 _
  · exact fun i hi => (label_of_binary h _ i (hl i hi)).1
  · intro i j hi hj eq
    have x := hl i hi
    rw [eq,hl j hj] at x
    exact (Option.some.inj x).symm
  exact fun i v e => h.2.2.2.1 i _ _ (hl i ((h.2.2.1 i).mpr ⟨v,e⟩)) e

def Under (A : Finset (Fin N.size × Fin N.size)) (u v : Fin N.size) := (u,v) ∈ A

lemma under_count (A : Finset (Fin N.size × Fin N.size)) (v : Fin N.size) :
    (A.filter (fun e => e.2 = v)).card = (region (Inp (Under (N:=N) A) v)).card := by
  let B := { N with arcs := A }
  exact indeg_pred B v

lemma switching_sel (h : BinaryOn N X) {A} (s : Switching N A) : Sel (Arc N) (Under (N:=N) A) := by
  refine ⟨fun _ _ p => s.1 p,?_,?_⟩
  · intro u v e
    by_cases j : Retic N v
    · have hc := s.2.2 _ j
      rw [under_count] at hc
      obtain ⟨p,t⟩ := card_pos.mp (show 0 < (region (Inp (Under (N:=N) A) v)).card by omega)
      exact ⟨p,(mem_region.mp t : Inp _ v p)⟩
    exact ⟨u,s.2.1 _ e j⟩
  intro u v w z e
  by_cases j : Retic N v
  · have hc := s.2.2 _ j
    rw [under_count] at hc
    exact one_iff.mpr hc.le z e
  have nj := (join_iff h _).not.mpr j
  exact (not_not.mp nj : One (Inp (Arc N) v)) (s.1 z) (s.1 e)

lemma sel_switching (h : BinaryOn N X) {S} (s : Sel (Arc N) S) :
    ∃ A, Switching N A ∧ Under (N:=N) A = S := by
  classical
  let A := region (fun z : Fin N.size × Fin N.size => S z.1 z.2)
  have eq : Under (N:=N) A = S := by
    funext u v
    exact propext mem_region
  refine ⟨A,⟨?_,?_,?_⟩,eq⟩
  · rintro ⟨u,v⟩ e
    have pu : S u v := by simpa [A] using e
    exact s.sub pu
  · rintro ⟨u,v⟩ e j
    obtain ⟨p,t⟩ := s.enter (show Arc N u v from e)
    have nj := (join_iff h _).not.mpr j
    have pu := (not_not.mp nj : One (Inp (Arc N) v)) (s.sub t) e
    subst p
    exact mem_region.mpr t
  intro v j
  rw [under_count,eq]
  obtain ⟨u,_,e,_⟩ := fail_one ((join_iff h _).mpr j)
  obtain ⟨p,t⟩ := s.enter (show Arc N u v from e)
  exact singleton_count (fun _ _ a b => s.one a b) t

lemma to_raw (h : Feasible X T k r) :
    ∃ (N : Network) (L : ℕ → Fin N.size), Real (Arc N) N.root L X ∧
      Meets (Arc N) L T ∧ Cap (Arc N) k ∧ mass (Arc N) ≤ r ∧
      ∀ i v, N.taxon v = some i → L i = v := by
  obtain ⟨N,g,p,c,q⟩ := h
  obtain ⟨L,l,u⟩ := binary_labeling g
  refine ⟨N,L,l,?_,(cap_iff g).mpr c,(mass_eq g).symm ▸ q,u⟩
  intro t ht
  obtain ⟨A,d,a,b,z,w,e1,e2,e3,r,s,neg⟩ := p t ht
  exact ⟨_,switching_sel g d,w,u _ _ e1 ▸ r,u _ _ e2 ▸ s,u _ _ e3 ▸ neg⟩

end HybridBudget
