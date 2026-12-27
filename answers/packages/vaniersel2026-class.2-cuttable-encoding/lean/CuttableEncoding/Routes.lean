module

public import CuttableEncoding.Links

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V : Type} {G : SimpleGraph V} {x y z : V} {m n : ℕ}

def WithinSteps (G : SimpleGraph V) (x y : V) (n : ℕ) :=
  ∃ p : G.Walk x y, p.length ≤ n

lemma WithinSteps.edge (e : G.Adj x y) : WithinSteps G x y 1 := ⟨.cons e .nil,le_rfl⟩

lemma WithinSteps.self (x : V) (n : ℕ) : WithinSteps G x x n := ⟨.nil,Nat.zero_le _⟩

lemma WithinSteps.symm (p : WithinSteps G x y n) : WithinSteps G y x n := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p.reverse,by simpa using hp⟩

lemma WithinSteps.trans (p : WithinSteps G x y n) (q : WithinSteps G y z m) :
    WithinSteps G x z (n+m) := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  exact ⟨p.append q,by simpa using Nat.add_le_add hp hq⟩

lemma WithinSteps.reach (p : WithinSteps G x y n) : G.Reachable x y := by
  obtain ⟨p,_⟩ := p
  exact p.reachable

namespace Switch

open Vertex

variable {h s : ℕ} (F : Frame h s) (choice : Bool)

abbrev net := simple (grove F choice)

lemma climb (r : Bool) (a : Hub) (w : List Bool) (hw : w.length ≤ h+3) (n : ℕ) :
    WithinSteps (net F choice) (feed F r a w hw)
      (feed F r a (w.drop n) (by rw [List.length_drop]; omega)) n := by
  induction n generalizing w with
  | zero =>
    simp only [List.drop_zero]
    exact WithinSteps.self _ _
  | succ n ih =>
    cases w with
    | nil =>
      exact WithinSteps.self _ _
    | cons b w =>
      have step : (net F choice).Adj (feed F r a (b :: w) hw)
          (feed F r a w (by rw [List.length_cons] at hw; omega)) := by
        have hw' : w.length < h+3 := hw
        rw [feed_node F r a ⟨w,hw'⟩]
        exact reverse_link F choice (feed_next F choice _ _ _ _ _)
      have p := (WithinSteps.edge step).trans (ih w (by rw [List.length_cons] at hw; omega))
      rw [add_comm 1] at p
      exact p

lemma through (r : Bool) {x y : Address h} {n : ℕ} (hc : Close x y n) :
    WithinSteps (net F choice) (tip F r x) (tip F r y) (n+n) := by
  have p := climb F choice r x.1 x.2.toList (by simp) n
  have q := climb F choice r y.1 y.2.toList (by simp) n
  rw [feed_tip] at p q
  refine p.trans ?_
  have eq : feed F r x.1 (x.2.toList.drop n) (by simp) =
      feed F r y.1 (y.2.toList.drop n) (by simp) := by
    congr 1
    · exact hc.1
    exact hc.2
  rw [eq]
  exact q.symm

lemma segment (t : Address h) (i : Fin (s+2)) :
    WithinSteps (net F choice) (port t 0) (port t i) i.val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact WithinSteps.self _ _
  | succ i ih =>
    have step : (net F choice).Adj (port t ⟨i,by omega⟩) (port t ⟨i+1,hi⟩) :=
      Or.inr (Or.inr (by simp [next,hi]))
    exact (ih (by omega)).trans (WithinSteps.edge step)

lemma cross (t : Address h) :
    WithinSteps (net F choice) (tip F false t) (tip F true (F.wire t)) (s+1) := by
  simpa [tip,channel,endAt] using segment F choice t (Fin.last _)

lemma detour (hs : Shortcut s F.wire) (x y : Address h) :
    ∃ p : (net F choice).Walk (port x 0) (port y 0), p.length < (h+4)+(h+4) := by
  obtain ⟨u,v,i,j,r,hu,hv,hr,b⟩ := hs x y
  have e := ((((through F choice false hu).trans (cross F choice u)).trans
    (through F choice true hr)).trans (cross F choice v).symm).trans
    (through F choice false hv).symm
  obtain ⟨p,hp⟩ := e
  exact ⟨p,hp.trans_lt (by omega)⟩

lemma reach_root (r : Bool) (a : Hub) (w : List Bool) (hw : w.length ≤ h+3) :
    (net F choice).Reachable (feed F r a w hw) (root r a) := by
  have p := climb F choice r a w hw w.length
  have eq : feed F r a (w.drop w.length) (by simp) = root r a := by
    simp [feed,root,emptyNode]
  rw [eq] at p
  exact p.reach

lemma connected : Connected (grove F choice).Adj := by
  have viaPeak (b : Bool) : (net F choice).Reachable (peak b) (peak false) := by
    cases b
    · exact .refl _
    exact SimpleGraph.Adj.reachable (show (net F choice).Adj (peak true) (peak false) from Or.inl rfl)
  have viaHub (a : Hub) : (net F choice).Reachable (root false a) (peak false) := by
    have step : (net F choice).Adj (root false a) (peak (half choice a)) := Or.inl rfl
    exact step.reachable.trans (viaPeak _)
  have viaPort (t : Address h) (i : Fin (s+2)) :
      (net F choice).Reachable (port t i) (peak false) := by
    have e := reach_root F choice false t.1 t.2.toList (by simp)
    rw [feed_tip] at e
    exact ((segment F choice t i).reach.symm.trans e).trans (viaHub _)
  have viaRoot (r : Bool) (a : Hub) : (net F choice).Reachable (root r a) (peak false) := by
    cases r
    · exact viaHub a
    let t : Address h := (a,List.Vector.replicate _ false)
    have e := reach_root F choice true t.1 t.2.toList (by simp)
    rw [feed_tip] at e
    exact e.symm.trans (viaPort _ _)
  have via (v : Vertex h s) : (net F choice).Reachable v (peak false) := by
    cases v with
    | peak b => exact viaPeak _
    | port t i => exact viaPort _ _
    | leaf t i =>
      have step : (net F choice).Adj (leaf t i) (port t i) := rfl
      exact step.reachable.trans (viaPort _ _)
    | node r a w =>
      have e := reach_root F choice r a w.val w.property.le
      rw [feed_node] at e
      exact e.trans (viaRoot _ _)
  exact fun x y => (reach_iff (G := net F choice)).mpr ((via x).trans (via y).symm)

end Switch

end CuttableEncodingProof
