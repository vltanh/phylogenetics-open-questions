module

public import CoopMinimumFaces.Surgery

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

def avoids (M : CombinatorialMap D) (x : D) (p : List D) :=
  ∀ a ∈ p, a ∈ M.keep {x}

theorem avoids.back (h : avoids M x p) : avoids M x (p.reverse.map M.rev) := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  exact M.rev_mem_keep_iff.mpr (h z (List.mem_reverse.mp hz))

theorem avoids.append (hp : avoids M x p) (hq : avoids M x q) : avoids M x (p ++ q) :=
  fun a ha => (List.mem_append.mp ha).elim (hp a) (hq a)

theorem avoids.route (hw : Lengths M w) (hr : walk M x q (M.rev x)) (ha : avoids M x q)
    (hc : total w q ≤ w x) (hp : walk M y p z) :
    ∃ r, walk M y r z ∧ avoids M x r ∧ total w r ≤ total w p := by
  have step : ∀ a ∈ M.darts, ∃ r, walk M a r (M.rev a) ∧ avoids M x r ∧ total w r ≤ w a := by
    intro a h
    by_cases hk : a ∈ M.keep {x}
    · exact ⟨[a], walk.single h, fun b hb => (List.mem_singleton.mp hb).symm ▸ hk, by simp⟩
    rw [keep_iff, not_not, edge_eq] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hr, ha, hc⟩
    · rw [M.rev_rev]
      exact ⟨_, hr.backwards, ha.back, by
        rw [hr.reverse_cost hw, hw.rev (rev_mem_darts_iff.mp h)]
        exact hc⟩
  induction p generalizing y with
  | nil => exact ⟨[], hp, by simp [avoids], le_rfl⟩
  | cons a p ih =>
    obtain ⟨r, hr, ha, hc⟩ := step _ hp.1
    obtain ⟨s, hs, hb, hd⟩ := ih hp.2.2
    exact ⟨_, (hr.start hp.2.1).append hs, ha.append hb, by
      rw [total_append, total_cons]; exact add_le_add hc hd⟩

variable [Finite D]

theorem avoids.link (ha : avoids M x p) (hp : walk M y p z) :
    Relation.ReflTransGen (M.AvoidStep x) y z := by
  induction p generalizing y with
  | nil => exact avoid_of_sameVertex hp
  | cons a p ih =>
    have hk := mem_keep_singleton.mp (ha a (by simp))
    have hs := (avoid_of_sameVertex (x := x) hp.2.1).tail
      (show M.AvoidStep x a (M.rev a) from Or.inr ⟨rfl, hk⟩)
    exact hs.trans (ih (fun b hb => ha _ (List.mem_cons_of_mem a hb)) hp.2.2)

theorem avoids.delete (ha : avoids M x p) (hp : walk M y p z)
    (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) : walk (M.delete {x}) y p z := by
  induction p generalizing y with
  | nil => exact (sameVertex_delete_iff _ hy hz).mpr hp
  | cons a p ih =>
    have hk := ha a (by simp)
    refine ⟨delete_mem.mpr ⟨hp.1, hk⟩, (sameVertex_delete_iff _ hy hk).mpr hp.2.1, ?_⟩
    rw [delete_rev hk]
    exact ih (fun b hb => ha _ (List.mem_cons_of_mem a hb)) hp.2.2 (M.rev_mem_keep_iff.mpr hk)

theorem walk.undelete (hp : walk (M.delete {x}) y p z) (hy : y ∈ M.keep {x}) (hz : z ∈ M.keep {x}) :
    walk M y p z := by
  induction p generalizing y with
  | nil => exact (sameVertex_delete_iff _ hy hz).mp hp
  | cons a p ih =>
    obtain ⟨hm, hk⟩ := delete_mem.mp hp.1
    refine ⟨hm, (sameVertex_delete_iff _ hy hk).mp hp.2.1, ?_⟩
    have h := hp.2.2
    rw [delete_rev hk] at h
    exact ih h (M.rev_mem_keep_iff.mpr hk)

structure Basis (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D) (d : MetricTable) : Prop
    extends Layout M w t where
  leaves : tips M t
  dist : models M w t d

structure Minimal (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D) (d : MetricTable) : Prop
    extends Basis M w t d where
  min : ∀ ⦃N : CombinatorialMap D⦄ ⦃v : D → ℚ⦄,
    Basis N v t d → genusRank N ≤ genusRank M → M.edges.ncard ≤ N.edges.ncard

theorem Basis.minimize (B : Basis M w t d) : ∃ N v, Minimal N v t d ∧ genusRank N ≤ genusRank M := by
  have ex : ∃ k : ℕ, ∃ N v, Basis N v t d ∧ genusRank N ≤ genusRank M ∧ N.edges.ncard = k :=
    ⟨_, _, _, B, le_rfl, rfl⟩
  obtain ⟨N, v, b, hr, he⟩ := Nat.find_spec ex
  refine ⟨N, v, ⟨b, ?_⟩, hr⟩
  intro Q u hq gq
  rw [he]
  exact Nat.find_min' ex ⟨_, _, hq, gq.trans hr, rfl⟩

theorem Minimal.needed (B : Minimal M w t d) (h0 : 0 < n) (hx : x ∈ M.darts)
    (hn : ¬ M.IsBridge x) (service : ∀ i j, ∃ p, walk M (t i) p (t j) ∧
      avoids M x p ∧ total w p ≤ d i.val j.val) : False := by
  have hk : ∀ i, t i ∈ M.keep {x} := by
    intro i
    refine mem_keep_singleton.mpr ⟨?_, ?_⟩
    · intro e
      exact hn (isBridge_of_rot_eq hx (Or.inl (e ▸ B.leaves i)))
    · intro e
      exact hn (isBridge_of_rot_eq hx (Or.inr (e ▸ B.leaves i)))
  have hf := mt (isBridge_iff_sameFace B.plane hx).mpr hn
  obtain ⟨hj, hf', _⟩ := B.connect.delete B.plane hx hf
  have hp := isPlanar_delete B.plane {x}
  have sub : Set.range t ⊆ M.keep {x} := by rintro _ ⟨i, rfl⟩; exact hk i
  have len : Lengths (M.delete {x}) w := by
    refine ⟨fun _ h => B.nonneg (delete_mem.mp h).1, ?_⟩
    intro y h
    rw [delete_rev (delete_mem.mp h).2, B.rev (delete_mem.mp h).1]
  have lay : Layout (M.delete {x}) w t :=
    ⟨len, fun i => delete_mem.mpr ⟨B.live i, hk i⟩, fun i j h =>
      B.sep ((sameVertex_delete_iff _ (hk i) (hk j)).mp h),
      ordered.delete B.toLayout hf sub, hj, hp⟩
  have leaf : tips (M.delete {x}) t := by
    intro i
    change (M.rot.firstReturn (M.keep {x})) (t i) = _
    rw [firstReturn_apply_of_mem _ (hk i) (by rw [B.leaves i]; exact hk i), B.leaves i]
  have dist : models (M.delete {x}) w t d := by
    intro i j
    obtain ⟨p, hw, ha, he⟩ := service i j
    exact ⟨⟨_, ha.delete hw (hk i) (hk j), le_antisymm he ((B.dist i j).2 _ hw)⟩,
      fun _ h => (B.dist i j).2 _ (h.undelete (hk i) (hk j))⟩
  have hh := edges_delete_one hx
  have he := shrinks ((B.connect.plane hx).mp B.plane) ((hj.plane (lay.live ⟨0, h0⟩)).mp hp) hf'.le
  have := B.min ⟨lay, leaf, dist⟩ he
  omega

theorem Minimal.no_bypass (B : Minimal M w t d) (h0 : 0 < n) (hx : x ∈ M.darts)
    (hr : walk M x p (M.rev x)) (ha : avoids M x p) (hc : total w p ≤ w x) : False := by
  apply B.needed h0 hx (fun hb => hb (ha.link hr))
  intro i j
  obtain ⟨q, hq, e⟩ := (B.dist i j).1
  rw [← e]
  exact avoids.route B.toLengths hr ha hc hq

theorem Minimal.plain (B : Minimal M w t d) (h0 : 0 < n) : Plain M := by
  have nl : ∀ x ∈ M.darts, ¬ M.SameVertex x (M.rev x) := fun x hx h =>
    B.no_bypass (p := []) h0 hx h (by simp [avoids]) (B.nonneg hx)
  have key : ∀ x ∈ M.darts, ∀ y ∈ M.darts, M.SameVertex x y →
      M.SameVertex (M.rev x) (M.rev y) → w y ≤ w x → x = y := by
    intro x hx y hy e e' h
    by_contra ne
    have hk : y ∈ M.keep {x} :=
      mem_keep_singleton.mpr ⟨Ne.symm ne, fun eq => nl _ hx (eq ▸ e)⟩
    exact B.no_bypass h0 hx (((walk.single hy).start e).stop e'.symm)
      (fun b hb => (List.mem_singleton.mp hb).symm ▸ hk) (by simpa using h)
  refine ⟨fun _ => nl _, fun x hx y hy e e' => ?_⟩
  rcases le_total (w y) (w x) with h | h
  · exact key x hx y hy e e' h
  · exact (key y hy x hx e.symm e'.symm h).symm

end
end CoopMinimumFaces
