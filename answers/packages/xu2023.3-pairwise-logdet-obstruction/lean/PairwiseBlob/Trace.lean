module

public import PairwiseBlob.Menus
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PairwiseBlob.Example

open Network Finset

variable {V : Type} [DecidableEq V] {G : DAG V} {l : Lengths V}
variable {x y z : V} {P : Finset V} {E : Arcs V}

private def distances (G : DAG V) (l : Lengths V) (x y : V) :=
  {s | ∃ E, Trek G x y E ∧ s = total l E}

private theorem distances_symm : distances G l x y = distances G l y x := by
  ext s
  exact ⟨fun ⟨_, p, he⟩ => ⟨_, p.symm, he⟩, fun ⟨_, p, he⟩ => ⟨_, p.symm, he⟩⟩

private theorem empty_of_return (p : Leg G x y P E) (h : x = y) : E = ∅ := by
  cases p with
  | base => rfl
  | step p e =>
    have hh := p.walk.le.trans_lt (G.rises e)
    exact (Nat.ne_of_lt hh (congrArg G.rank h)).elim

private theorem distances_same : distances G l x x = {0} := by
  ext s
  constructor
  · rintro ⟨_, ⟨t, _, _, _, _, p, q, hs, rfl⟩, rfl⟩
    have he := hs x p.walk.dst q.walk.dst
    rw [empty_of_return p he.symm, empty_of_return q he.symm]
    simp [total]
  intro hs
  exact ⟨∅ ∪ ∅, ⟨_, _, _, _, _, .base x, .base x, fun z hz _ => mem_singleton.mp hz, rfl⟩,
    by simpa [total] using hs⟩

private theorem step_cost (p : Leg G x y P E) (e : G.edge y z) :
    total l (insert (y,z) E) = total l E + l (y,z) := by
  have hn : (y,z) ∉ E := fun he =>
    (Nat.not_le_of_lt (G.rises e)) (p.walk.ranks (p.arc he).2.2.1).2.1
  unfold total
  rw [sum_insert hn, add_comm]

private theorem higher (h : G.rank x < G.rank y) (s : ℝ) :
    s ∈ distances G l x y ↔
      ∃ w, G.edge w y ∧ ∃ t ∈ distances G l x w, s = t + l (w,y) := by
  constructor
  · rintro ⟨_, ⟨u, L, R, F, H, p, q, hs, rfl⟩, rfl⟩
    cases q with
    | base => exact (Nat.not_le_of_lt h p.walk.le).elim
    | @step w _ Q E q e =>
      have hh := fun z hz hq => hs z hz (mem_insert_of_mem hq)
      refine ⟨w, e, _, ⟨_, ⟨_, _, _, _, _, p, q, hh, rfl⟩, rfl⟩, ?_⟩
      rw [total_union _ (p.fork (q.step e) hs), total_union _ (p.fork q hh),
        step_cost q e, add_assoc]
  rintro ⟨w, e, _, ⟨_, ⟨u, L, R, F, H, p, q, hs, rfl⟩, rfl⟩, rfl⟩
  have hh : ∀ z ∈ L, z ∈ insert y R → z = u := by
    intro z hz hr
    rcases mem_insert.mp hr with rfl | hr
    · exact ((Nat.not_le_of_lt h) (p.walk.ranks hz).2.1).elim
    exact hs z hz hr
  refine ⟨_, ⟨_, _, _, _, _, p, q.step e, hh, rfl⟩, ?_⟩
  rw [total_union _ (p.fork (q.step e) hh), total_union _ (p.fork q hs),
    step_cost q e, add_assoc]

private theorem support_extend (L : List Row) (t : Row → Table) (s : ℝ) :
    s ∈ support (L.flatMap fun r => extend r (t r)) ↔
      ∃ r ∈ L, ∃ u ∈ support (t r), s = u + (r.2.1 : ℝ) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact ⟨_, hr, _, ⟨_, hq, rfl⟩, Nat.cast_add ..⟩
  rintro ⟨r, hr, _, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨_, List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨q, hq, rfl⟩⟩,
    (Nat.cast_add ..).symm⟩

variable {N : Model Taxon Node} {M : Menu}

private theorem trace_step (h : Good M) (hn : Represents N M) (u v : Node)
    (hu : u.val < v.val) (t : Row → Table)
    (ih : ∀ r ∈ M v, support (t r) = distances N.toDAG (lengths M) u r.1) :
    support ((M v).flatMap fun r => extend r (t r)) = distances N.toDAG (lengths M) u v := by
  have hh : N.rank u < N.rank v := by rw [hn.2.2.1]; exact hu
  ext s
  rw [support_extend, higher hh]
  constructor
  · rintro ⟨r, hr, w, hw, hs⟩
    rw [ih r hr] at hw
    refine ⟨_, (hn.2.2.2 _ _).mpr (List.mem_map.mpr ⟨r, hr, rfl⟩), _, hw, ?_⟩
    simpa only [lengths, ((h _).2.1 r hr).2.2.2] using hs
  rintro ⟨z, he, w, hw, hs⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((hn.2.2.2 z v).mp he)
  rw [← ih r hr] at hw
  exact ⟨_, hr, _, hw, by simpa only [lengths, ((h _).2.1 r hr).2.2.2] using hs⟩

private theorem trace_support (h : Good M) (hn : Represents N M) (k : ℕ)
    (u v : Node) (hk : u.val + v.val ≤ k) :
    support (trace M k u v) = distances N.toDAG (lengths M) u v := by
  induction k generalizing u v with
  | zero =>
    have he : u = v := by apply Fin.ext; omega
    subst v; rw [distances_same]
    ext s
    simp [trace, support]
  | succ k ih =>
    rw [trace]
    split
    · subst v; rw [distances_same]
      ext s
      simp [support]
    split
    · apply trace_step h hn _ _ (by assumption) (fun r => trace M k u r.1)
      intro r hr
      have := ((h _).2.1 r hr).1
      exact ih _ _ (by omega)
    have hne : u.val ≠ v.val := fun eq => (show u ≠ v by assumption) (Fin.ext eq)
    rw [distances_symm]
    apply trace_step h hn _ _ (by omega) (fun r => trace M k r.1 v)
    intro r hr
    have := ((h _).2.1 r hr).1
    rw [distances_symm]
    exact ih _ _ (by omega)

theorem rows_eq_data (h : Good M) (hn : Represents N M) (a b : Taxon) :
    support (rows M a b) = N.data (lengths M) a b := by
  unfold rows Model.data
  rw [hn.2.1]
  exact trace_support h hn 20 _ _ (by omega)

end PairwiseBlob.Example
