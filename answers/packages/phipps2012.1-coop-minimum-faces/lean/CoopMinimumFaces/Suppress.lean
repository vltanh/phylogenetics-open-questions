module

public import CoopMinimumFaces.Corner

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

def stretch (M : CombinatorialMap D) (x : D) (w : D → ℚ) (y : D) : ℚ :=
  if M.SameVertex x y ∨ M.SameVertex x (M.rev y) then w x + w y else w y

theorem stretch_rev (hw : Lengths M w) (hy : y ∈ M.darts) :
    stretch M x w (M.rev y) = stretch M x w y := by
  simp only [stretch, M.rev_rev, hw.rev hy, or_comm]

theorem inside {a b r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : |a-b| ≤ r+s) :
    ∃ z, |z-a| ≤ r ∧ |z-b| ≤ s := by
  refine ⟨min (a+r) (b+s), ?_⟩
  rw [abs_le] at h
  rw [abs_le, abs_le]
  rcases le_total (a+r) (b+s) with he | he
  · rw [min_eq_left he]
    constructor <;> constructor <;> linarith
  · rw [min_eq_right he]
    constructor <;> constructor <;> linarith

namespace Corner

variable [Finite D] (H : Corner M t x)
include H

theorem lengths (hw : Lengths M w) : Lengths (M.contract {x}) (stretch M x w) := by
  constructor
  · intro a ha
    have hy := hw.nonneg (contract_mem.mp ha).1
    unfold stretch
    split
    · exact add_nonneg (hw.nonneg H.live) hy
    · exact hy
  · intro a ha
    rw [contract_rev (contract_mem.mp ha).2, stretch_rev hw (contract_mem.mp ha).1]

theorem down (hw : Lengths M w) : projects M w t (M.contract {x}) (stretch M x w) t := by
  intro f hf
  let g := fun y => if M.SameVertex x y then f (M.rev x) else f y
  have key : ∀ a ∈ M.darts, M.SameVertex a x ∨ M.SameVertex a (M.rev x) →
      g a = f (M.rev x) := by
    rintro a ha (h | h)
    · simp [g, show M.SameVertex x a from h.symm]
    · simp [g, hf.constant ha (rev_active H.live) h]
  refine ⟨g, ⟨?_, ?_⟩, fun i => by simp [g, H.hidden i]⟩
  · intro y z hy hz h
    obtain ⟨ay, ky⟩ := contract_mem.mp hy
    obtain ⟨az, kz⟩ := contract_mem.mp hz
    rcases (sameVertex_contract_iff H.apart ky kz).mp h with e | ⟨ey, ez⟩
    · have e' : M.SameVertex x y ↔ M.SameVertex x z :=
        ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
      simp only [g, e', hf.constant ay az e]
    · rw [key _ ay ey, key _ az ez]
  · intro y hy
    obtain ⟨ay, ky⟩ := contract_mem.mp hy
    rw [contract_rev ky]
    have ey := abs_le.mp (hf.slope ay)
    have ex := abs_le.mp (hf.slope H.live)
    have wx := hw.nonneg H.live
    have wy := hw.nonneg ay
    by_cases h : M.SameVertex x y
    · have e1 := hf.constant H.live ay h
      by_cases h' : M.SameVertex x (M.rev y)
      · simp only [g, stretch, h, h', true_or, ↓reduceIte, sub_self, abs_zero]
        exact add_nonneg wx wy
      · simp only [g, stretch, h, h', true_or, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · by_cases h' : M.SameVertex x (M.rev y)
      · have e1 := hf.constant H.live (rev_active ay) h'
        simp only [g, stretch, h, h', or_true, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simpa [g, stretch, h, h'] using hf.slope ay

theorem choose_value (hw : Lengths M w) {f : D → ℚ}
    (hf : Potential (M.contract {x}) (stretch M x w) f) :
    ∃ r, |r - f (M.rot (M.rev x))| ≤ w x ∧
      ∀ y ∈ M.keep {x}, M.SameVertex x y → |r - f (M.rev y)| ≤ w y := by
  let b := M.rot (M.rev x)
  by_cases h : ∃ y ∈ M.keep {x}, M.SameVertex x y
  · obtain ⟨y, hk, e⟩ := h
    have hy := contract_mem.mpr ⟨H.active e, hk⟩
    have hb := contract_mem.mpr ⟨rot_active (rev_active H.live), H.other⟩
    have eq := hf.constant hy hb ((sameVertex_contract_iff H.apart hk H.other).mpr
      (Or.inr ⟨Or.inl e.symm, Or.inr (sameVertex_rot _).symm⟩))
    have slope := hf.slope hy
    rw [eq, contract_rev hk, stretch, ite_eq_left (Or.inl e)] at slope
    obtain ⟨r, h1, h2⟩ := inside (hw.nonneg H.live) (hw.nonneg (H.active e)) slope
    exact ⟨r, h1, fun z hz ez => by rw [H.only hz hk ez e]; exact h2⟩
  · refine ⟨f b, by simpa [b] using hw.nonneg H.live, ?_⟩
    exact fun y hy he => (h ⟨_, hy, he⟩).elim

theorem up (hw : Lengths M w) (ht : tips M t) (P : Plain M) :
    projects (M.contract {x}) (stretch M x w) t M w t := by
  intro f hf
  obtain ⟨r, hr, hrest⟩ := H.choose_value hw hf
  let b := M.rot (M.rev x)
  let g := fun y => if M.SameVertex x y then r else if M.SameVertex (M.rev x) y then f b else f y
  have hb := contract_mem.mpr ⟨rot_active (rev_active H.live), H.other⟩
  have read : ∀ y ∈ M.darts, y ∈ M.keep {x} → ¬ M.SameVertex x y → g y = f y := by
    intro y ha hk h
    unfold g
    rw [ite_eq_right h]
    split
    · rename_i e
      exact hf.constant hb (contract_mem.mpr ⟨ha,hk⟩)
        ((sameVertex_contract_iff H.apart H.other hk).mpr
          (Or.inr ⟨Or.inr (sameVertex_rot _).symm, Or.inr e.symm⟩))
    · rfl
  refine ⟨g, ⟨?_, ?_⟩, fun i => by simp [g, H.hidden i, H.free ht i]⟩
  · intro y z hy hz e
    have e1 : M.SameVertex x y ↔ M.SameVertex x z :=
      ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
    have e2 : M.SameVertex (M.rev x) y ↔ M.SameVertex (M.rev x) z :=
      ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
    unfold g
    rw [e1, e2]
    split
    · rfl
    · rename_i e1'
      split
      · rfl
      · rename_i e2'
        have kz : z ∈ M.keep {x} := mem_keep_singleton.mpr
          ⟨fun e => e1' (by rw [e]; exact SameCycle.refl _ _),
            fun e => e2' (by rw [e]; exact SameCycle.refl _ _)⟩
        have ky : y ∈ M.keep {x} := mem_keep_singleton.mpr
          ⟨fun h => e1' (h ▸ e), fun h => e2' (h ▸ e)⟩
        exact hf.constant (contract_mem.mpr ⟨hy, ky⟩) (contract_mem.mpr ⟨hz, kz⟩)
          ((sameVertex_contract_iff H.apart ky kz).mpr (Or.inl e))
  · intro y hy
    have base : |g x - g (M.rev x)| ≤ w x := by
      have self : ∀ a, M.SameVertex a a := fun _ => SameCycle.refl _ _
      simpa [g, b, self, H.apart] using hr
    by_cases k : y ∈ M.keep {x}
    · have kr := M.rev_mem_keep_iff.mpr k
      by_cases e : M.SameVertex x y
      · have ne : ¬ M.SameVertex x (M.rev y) := fun h => P.noLoop hy (e.symm.trans h)
        rw [read _ (rev_active hy) kr ne, show g y = r by simp [g,e]]
        exact hrest _ k e
      · rw [read _ hy k e]
        by_cases e' : M.SameVertex x (M.rev y)
        · have h := hrest _ kr e'
          rw [M.rev_rev, hw.rev hy] at h
          rw [show g (M.rev y) = r by simp [g,e'], abs_sub_comm]
          exact h
        · have h := hf.slope (contract_mem.mpr ⟨hy, k⟩)
          rw [read _ (rev_active hy) kr e']
          simpa [stretch, e, e', contract_rev k] using h
    · rw [keep_iff, not_not, edge_eq] at k
      rcases k with rfl | rfl
      · exact base
      · rw [M.rev_rev, hw.rev H.live, abs_sub_comm]
        exact base

end Corner

variable [Finite D]

theorem Minimal.no_corner (B : Minimal M w t d) (h0 : 0 < n) (H : Corner M t x) : False := by
  obtain ⟨hj, hf, he⟩ := B.connect.contract B.plane H.live H.apart
  have hk := H.mark B.leaves
  have hm : ∀ i, t i ∈ (M.contract {x}).darts :=
    fun i => contract_mem.mpr ⟨B.live i, hk i⟩
  have single : ∀ i y, (M.contract {x}).SameVertex (t i) y → y = t i := by
    intro i y h
    have hy := (contract_mem.mp ((mem_darts_of_sameVertex h).mp (hm i))).2
    have e := (sameVertex_contract_iff H.apart (hk i) hy).mp h
    exact B.leaves.unique (e.resolve_right (fun h => H.clear B.leaves i h.1))
  have leaf : tips (M.contract {x}) t := fun i => single i _ (sameVertex_rot _)
  have sub : Set.range t ⊆ M.keep {x} := by rintro _ ⟨i, rfl⟩; exact hk i
  have L : Layout (M.contract {x}) (stretch M x w) t := by
    refine ⟨H.lengths B.toLengths, hm, ?_, ordered.contract B.toLayout sub, hj,
      isPlanar_contract B.plane _⟩
    intro i j e
    exact B.inj (single _ _ e).symm
  have dist := B.dist.transfer B.toLayout L (H.down B.toLengths)
    (H.up B.toLengths B.leaves (B.plain h0))
  have hr := shrinks ((B.connect.plane H.live).mp B.plane) ((hj.plane (hm ⟨0,h0⟩)).mp L.plane) hf
  have := B.min ⟨L, leaf, dist⟩ hr
  omega

theorem Minimal.degree (B : Minimal M w t d) (hn : 3 ≤ n) (ha : a ∈ M.darts)
    (h : ∀ i, ¬ M.SameVertex (t i) a) : 3 ≤ (vertex M a).ncard := by
  by_contra! small
  have s : (vertex M a).ncard ≤ 2 := by omega
  obtain ⟨x, hx, turn⟩ := hidden_exit B.toLayout hn ha s (fun i he => h i he.symm)
  have live := own_active ha hx
  have e := vertex_eq.mpr (show M.SameVertex a x from hx)
  exact B.no_corner (by omega) (x := x)
    ⟨live, (B.plain (by omega)).noLoop live, fun i hi => h i (SameCycle.trans hx hi).symm,
      turn, by rw [← e]; exact s⟩

theorem Minimal.compile (B : Minimal M w t d) (hn : 3 ≤ n) :
    ∃ g, normalized g ∧ realizes g d ∧ g.terminals.length = n ∧
      rank g = genusRank M ∧ g.vertices.card = M.vertices.ncard := by
  obtain ⟨g, hs, C, rec⟩ := encode B.toLayout
  have deg : ∀ v ∈ g.vertices, v ∉ g.terminals → 3 ≤ (g.rotation v).length := by
    intro v hv ht
    obtain ⟨x, hx, rfl⟩ := C.covered _ hv
    change 3 ≤ (g.rotation (C.name x)).length
    rw [C.degree hx]
    exact B.degree hn hx (fun i h => ht ((C.mark_iff B.toLayout rec hx).mpr ⟨i, h⟩))
  have leaf : ∀ v ∈ g.vertices, (g.rotation v).length = 1 ↔ v ∈ g.terminals := by
    intro v hv
    constructor
    · intro h
      exact by_contra fun he => by have := deg _ hv he; omega
    · intro h
      rw [rec.1, List.mem_ofFn] at h
      obtain ⟨i, rfl⟩ := h
      exact (C.degree (B.live i)).trans (leaf_size.mp (B.leaves i))
  have hc : isCOOP g := ⟨C.wrap B.toLayout (by omega) rec, by rw [rec.size]; exact hn, leaf⟩
  exact ⟨g, ⟨hc, hs (B.plain (by omega)), deg⟩,
    (C.model_iff rec B.toLayout).mpr B.dist, rec.size, C.rank_eq, C.num_vertices⟩

end
end CoopMinimumFaces
