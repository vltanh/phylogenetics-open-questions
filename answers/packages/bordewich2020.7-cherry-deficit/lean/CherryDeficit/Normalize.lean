module
public import CherryDeficit.Pad
@[expose] public noncomputable section
namespace CherryDeficit
open List
variable {X : Finset ℕ} {N : Network} {A : Finset Edge} {v : ℕ} {t : Tree}

theorem follows_arc (P : Tracks X N) (h : TreeChild X N) (s : Switching N A)
    (v) (m : v ∈ N.verts) (someChild : (after A v).Nonempty) : P.next v ∈ after A v := by
  have a : v ∉ X := by
    intro e
    obtain ⟨w,b⟩ := someChild
    have u := in_after.mpr (s.1 (in_after.mp b))
    rw [h.terminal e] at u;contradiction
  obtain ⟨b,c⟩ := P.stay _ m a
  exact in_after.mpr (retained_arc h s b c)

theorem tracking_read (P : Tracks X N) (h : TreeChild X N) (s : Switching N A)
    (D : Diagram) (valid : Valid X D) (inc : ∀ u, entries P u 0 <+ D.slots u)
    (g : Reads X A v t) (m : v ∈ N.verts) (nd : (labels t).Nodup) :
    Fits D t (P.tip v) (entries P (P.tip v) (P.height v)) := by
  have step {u w} (a : w ∈ after A u) := s.1 (in_after.mp a)
  induction g with
  | leaf x xX _ =>
    rw [P.fixed _ xX]
    exact .leaf ..
  | @unary v w t p _ ih =>
    have z := follows_arc P h s v m (by simp [p])
    rw [p,Finset.mem_singleton] at z
    subst w
    have a := step (show P.next v ∈ after A v by simp [p])
    have ok := ih (h.arcs a).2 nd
    rw [P.follows _ m] at ok
    exact ok.inc (later_entry _ (P.rises _ _ a).le)
  | @fork v w z t u ne p _ _ ih ij =>
    have a := step (show w ∈ after A v by simp [p])
    have b := step (show z ∈ after A v by simp [p])
    have l := ih (h.arcs a).2 (nodup_append.mp nd).1
    have r := ij (h.arcs b).2 (nodup_append.mp nd).2.1
    have full {w u} (k : Fits D u (P.tip w) (entries P (P.tip w) (P.height w))) :=
      k.inc ((later_entry P (Nat.zero_le _)).trans (inc _))
    have side {w z} (e : (v,w) ∈ N.arcs) (g : z ≠ P.next v) (f : (v,z) ∈ N.arcs) :
        D.order.idxOf (P.tip v) < D.order.idxOf (P.tip z) ∧
        P.tip z :: entries P (P.tip v) (P.height w) <+ entries P (P.tip v) (P.height v) := by
      have sub := side_entry P f g (P.rises _ _ e)
      have sel := sub.trans ((later_entry P (Nat.zero_le _)).trans (inc _))
      exact ⟨(valid.2.2.1 _ (P.onTip v m) _ (sel.subset (mem_cons_self ..))).2,sub⟩
    have c := follows_arc P h s v m (by simp [p])
    rw [p,Finset.mem_insert,Finset.mem_singleton] at c
    rcases c with e|e
    · obtain ⟨x,y⟩ := side a (by rw [e];exact ne.symm) b
      rw [←e,P.follows v m] at l
      rw [e] at l
      exact ((l.join (full r) x nd).1).inc y
    obtain ⟨x,y⟩ := side b (by rw [e];exact ne) a
    rw [←e,P.follows v m] at r
    rw [e] at r
    exact ((r.join (full l) x (perm_append_comm.nodup_iff.mp nd)).2).inc y

theorem normalize {X : Finset ℕ} (hn : 2 ≤ X.card) {N : Network} (hN : TreeChild X N) :
    ∃ D, Valid X D ∧ ∀ t, Displays X N t → DiagramDisplays D t := by
  obtain ⟨P⟩ := tracking hN
  have n : (serial P).Nodup := (byScore_perm ..).nodup_iff.mpr (Finset.nodup_toList _)
  have m : (serial P).toFinset = X := by ext;rw [mem_toFinset,serial_mem]
  obtain ⟨x,head⟩ : ∃ x, (serial P).head? = some x := by
    cases e : serial P with
    | nil => rw [e] at m;simp at m;subst X;simp at hn
    | cons x l => exact ⟨_,rfl⟩
  obtain ⟨D,h,_,inc⟩ := increase (s:=fun u => entries P u 0) n m head
    (fun _ _ _ e => spare_bounds P hN e) (fun v _ => spare_sum P hN v)
  refine ⟨D,h,fun t d => ?_⟩
  have nt := display_on hN d
  apply to_display h nt
  obtain ⟨A,sw,rd⟩ := d
  have z := tracking_read P hN sw D h inc rd hN.2.1 nt.1
  intro v _
  by_cases e : v = P.tip N.root
  · subst v;exact z.2.1.trans ((later_entry _ (Nat.zero_le _)).trans (inc _))
  exact z.2.2 _ e

end CherryDeficit
