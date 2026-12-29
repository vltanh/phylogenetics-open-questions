module

public import CoopMinimumFaces.Minimum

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

structure Potential (M : CombinatorialMap D) (w f : D → ℚ) : Prop where
  constant : ∀ ⦃x y⦄, x ∈ M.darts → y ∈ M.darts → M.SameVertex x y → f x = f y
  slope : ∀ ⦃x⦄, x ∈ M.darts → |f x - f (M.rev x)| ≤ w x

variable {f : D → ℚ}

theorem Potential.bound (h : Potential M w f) (hx : x ∈ M.darts) (hy : y ∈ M.darts)
    (hp : walk M x p y) : f y - f x ≤ total w p := by
  induction p generalizing x with
  | nil => rw [h.constant hx hy hp, sub_self, total_nil]
  | cons a q ih =>
    have hc := h.constant hx hp.1 hp.2.1
    have he := abs_le.mp (h.slope hp.1)
    have hs := ih (rev_active hp.1) hp.2.2
    rw [total_cons]
    linarith

theorem Potential.best_bound {c : ℚ} (h : Potential M w f) (hx : x ∈ M.darts)
    (hy : y ∈ M.darts) (hc : best M w x y c) : f y - f x ≤ c := by
  obtain ⟨p, hp, rfl⟩ := hc.1
  exact h.bound hx hy hp

def projects (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D)
    (N : CombinatorialMap D) (v : D → ℚ) (s : Fin n → D) :=
  ∀ f, Potential M w f → ∃ g, Potential N v g ∧ ∀ i, f (t i) = g (s i)

variable [Finite D]

theorem best_exists (h : joined M) (hw : Lengths M w)
    (hx : x ∈ M.darts) (hy : y ∈ M.darts) : ∃ c, best M w x y c := by
  let l := (tab M.darts).toList.map w
  have hpos : ∀ t ∈ l, 0 ≤ t := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact hw.nonneg (mem_tab.mp (mem_toList.mp ha))
  have mem : ∀ p, walk M x p y → ∀ a ∈ p, w a ∈ l :=
    fun _ hp _ ha => List.mem_map_of_mem (mem_toList.mpr (mem_tab.mpr (hp.active ha)))
  obtain ⟨p, hp, hmin⟩ := finite_cost_minimum w hpos mem (walk.of_linked hx (h hx hy))
  exact ⟨_, ⟨p, hp, rfl⟩, hmin⟩

omit [Finite D] in
theorem best.unique {a b : ℚ} (ha : best M w x y a) (hb : best M w x y b) : a = b := by
  obtain ⟨p, hp, rfl⟩ := ha.1
  obtain ⟨q, hq, rfl⟩ := hb.1
  exact le_antisymm (ha.2 _ hq) (hb.2 _ hp)

theorem potential_at (h : joined M) (hw : Lengths M w) (hx : x ∈ M.darts) :
    ∃ f, Potential M w f ∧ ∀ y ∈ M.darts, best M w x y (f y - f x) := by
  let f := fun y => if hy : y ∈ M.darts then (best_exists h hw hx hy).choose else 0
  have b : ∀ y ∈ M.darts, best M w x y (f y) := by
    intro y hy
    simpa [f, hy] using (best_exists h hw hx hy).choose_spec
  have step : ∀ a ∈ M.darts, f (M.rev a) ≤ f a + w a := by
    intro a ha
    obtain ⟨p, hp, e⟩ := (b _ ha).1
    have h' := (b _ (rev_active ha)).2 _ (hp.append (walk.single ha))
    simpa [e] using h'
  refine ⟨f, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · intro y z hy hz he
    obtain ⟨p, hp, ep⟩ := (b y hy).1
    obtain ⟨q, hq, eq⟩ := (b z hz).1
    exact le_antisymm ((b _ hy).2 _ (hq.stop he.symm) |>.trans_eq eq)
      ((b _ hz).2 _ (hp.stop he) |>.trans_eq ep)
  · intro y hy
    have h1 := step _ hy
    have h2 := step _ (rev_active hy)
    rw [M.rev_rev, hw.rev hy] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [(b _ hx).unique (best.self hw _), sub_zero]
    exact b y hy

theorem projects.compare {v : D → ℚ} {s : Fin n → D} (h : projects M w t N v s)
    (A : Layout M w t) (B : Layout N v s)
    {i j : Fin n} {a b : ℚ} (ha : best M w (t i) (t j) a) (hb : best N v (s i) (s j) b) :
    a ≤ b := by
  obtain ⟨f, hf, hf'⟩ := potential_at A.connect A.toLengths (A.live i)
  obtain ⟨g, hg, e⟩ := h f hf
  rw [ha.unique (hf' _ (A.live j)), e i, e j]
  exact hg.best_bound (B.live i) (B.live j) hb

theorem models.transfer {v : D → ℚ} {s : Fin n → D} (h : models M w t d)
    (A : Layout M w t) (B : Layout N v s) (p : projects M w t N v s)
    (q : projects N v s M w t) : models N v s d := by
  intro i j
  obtain ⟨c, hc⟩ := best_exists B.connect B.toLengths (B.live i) (B.live j)
  rw [le_antisymm (p.compare A B (h i j) hc) (q.compare B A hc (h i j))]
  exact hc

end
end CoopMinimumFaces
