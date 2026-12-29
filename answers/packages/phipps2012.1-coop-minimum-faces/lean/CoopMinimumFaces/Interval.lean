module

public import CoopMinimumFaces.GradientSpace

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

variable {r : Fin n → D} {σ : Perm D} {m c : Mask D} {i j k : Fin n}

def band (i j k : Fin n) : Bit := if i.val ≤ k.val ∧ k.val < j.val then 1 else 0

def impulse (i k : Fin n) : Bit := if i = k then 1 else 0

theorem jumps (h : i < j) (k : Fin n) :
    band i j k + band i j (prev k) = impulse i k + impulse j k := by
  simp only [band, impulse, prev, Fin.ext_iff]
  split_ifs <;> first | omega | decide

theorem constant_difference {a b : Fin n → Bit}
    (h : ∀ k, a k + a (prev k) = b k + b (prev k)) (i k : Fin n) :
    a k + b k = a i + b i := by
  have step : ∀ k, a k + b k = a (prev k) + b (prev k) := by
    have e : ∀ p q r s : Bit, p + q = r + s → p + r = q + s := by decide
    exact fun k => e _ _ _ _ (h k)
  have all : ∀ u : Fin n, a u + b u = a ⟨0,Nat.zero_lt_of_lt i.isLt⟩ +
      b ⟨0,Nat.zero_lt_of_lt i.isLt⟩ := by
    rintro ⟨u,hu⟩
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [step]
      have eq : prev (⟨u+1,hu⟩ : Fin n) = ⟨u,by omega⟩ := by ext; simp [prev]
      rw [eq]
      exact ih _
  exact (all k).trans (all i).symm

def marksBand (N : CombinatorialMap D) (r : Fin n → D) (i j : Fin n) (c : Mask D) :=
  ∀ k, c (vertex N (r k)) = band i j k

variable [Finite D]

def toll (N : CombinatorialMap D) (w : D → ℚ) (c : Mask D) : ℚ :=
  bill N w (gradient N c)

def minimumBand (N : CombinatorialMap D) (w : D → ℚ) (r : Fin n → D)
    (i j : Fin n) (b : ℚ) :=
  (∃ c, marksBand N r i j c ∧ toll N w c = 2 * b) ∧
  ∀ c, marksBand N r i j c → 2 * b ≤ toll N w c

def gapModel (N : CombinatorialMap D) (w : D → ℚ) (r : Fin n → D) (d : MetricTable) :=
  ∀ i j : Fin n, i < j → minimumBand N w r i j (d i.val j.val)

theorem bill_congr (w : D → ℚ) {m m' : Mask D} (e : ∀ v ∈ M.edges, m v = m' v) :
    bill M w m = bill M w m' := by
  apply sum_congr rfl
  intro x hx
  rw [fee, fee, e _ (pair_mem (mem_tab.mp hx))]

namespace Opposed

variable (P : Opposed M N t r σ)
include P

omit [Finite D] in
theorem dot_impulse (i k : Fin n) : dot (vertex M (t i)) (vertex M (t k)) = impulse i k := by
  have e : vertex M (t i) = vertex M (t k) ↔ i = k :=
    ⟨fun h => P.sep (vertex_eq.mp h), fun h => by rw [h]⟩
  simp only [dot, e, impulse]

theorem toll_eq (w : D → ℚ) (c : Mask D) : toll N w c = bill M w (gradient N c) := by
  simp only [toll, bill, P.darts, fee, P.edge]

theorem crossing (h : i < j) (hc : marksBand N r i j c) :
    oddPair M (gradient N c) (t i) (t j) := by
  intro V hv
  by_cases he : ∃ k, vertex M (t k) = V
  · obtain ⟨k, rfl⟩ := he
    rw [P.terminal_flux, hc, hc, jumps h, P.dot_impulse, P.dot_impulse]
  · push Not at he
    rw [P.hidden_flux c hv he]
    simp [dot, he]

theorem band_for_odd (h : i < j) (hm : oddPair M m (t i) (t j)) :
    ∃ c, marksBand N r i j c ∧ ∀ e ∈ M.edges, gradient N c e = m e := by
  have zero : ∀ V ∈ hidden M t, flux M m V = 0 := by
    intro V hv
    obtain ⟨hv, he⟩ := hidden_iff.mp hv
    rw [hm _ hv]
    simp [dot,he]
  obtain ⟨f, ef⟩ := P.gradient_complete i zero
  let a := fun k => f (vertex N (r k))
  have diff : ∀ k, a k + a (prev k) = band i j k + band i j (prev k) := by
    intro k
    have hv := class_mem (P.live k)
    unfold a
    rw [← P.terminal_flux f, flux_congr ef hv, hm _ hv, P.dot_impulse, P.dot_impulse, jumps h]
  let b := a i + band i j i
  let c : Mask D := fun v => f v + b
  refine ⟨c, ?_, ?_⟩
  · intro k
    have e : a k + band i j k = b := constant_difference diff i k
    change a k + b = _
    rw [← e, ← add_assoc, bit_double, zero_add]
  · rintro _ ⟨x,hx,rfl⟩
    change gradient N c (CoopMinimumFaces.edge M x) = m (CoopMinimumFaces.edge M x)
    rw [← ef _ (pair_mem hx), gradient_edge _ c hx, gradient_edge _ f hx]
    unfold c
    rw [add_add_add_comm, bit_double, add_zero]

theorem path_of_band (hw : Lengths M w) (h : i < j) (hc : marksBand N r i j c) :
    ∃ p, walk M (t i) p (t j) ∧ 2 * total w p ≤ toll N w c := by
  rw [P.toll_eq w c]
  exact (P.crossing h hc).extract hw (P.live _) (P.live _)

theorem band_of_path (hw : Lengths M w) (h : i < j) (hp : walk M (t i) p (t j)) :
    ∃ c, marksBand N r i j c ∧ toll N w c ≤ 2 * total w p := by
  obtain ⟨c,hc,he⟩ := P.band_for_odd h hp.odd
  exact ⟨c,hc,by rw [P.toll_eq, bill_congr _ he]; exact hp.bill_bound hw⟩

theorem metric_cut (hw : Lengths M w) (h : i < j) (b : ℚ) :
    best M w (t i) (t j) b ↔ minimumBand N w r i j b := by
  constructor
  · rintro ⟨⟨p,hp,rfl⟩, lower⟩
    have bound : ∀ c, marksBand N r i j c → 2 * total w p ≤ toll N w c := by
      intro c hc
      obtain ⟨q,hq,he⟩ := P.path_of_band hw h hc
      linarith [lower q hq]
    obtain ⟨c,hc,he⟩ := P.band_of_path hw h hp
    exact ⟨⟨c,hc,le_antisymm he (bound _ hc)⟩, bound⟩
  · rintro ⟨⟨c,hc,ec⟩, lower⟩
    have bound : ∀ p, walk M (t i) p (t j) → b ≤ total w p := by
      intro p hp
      obtain ⟨q,hq,he⟩ := P.band_of_path hw h hp
      linarith [lower q hq]
    obtain ⟨p,hp,he⟩ := P.path_of_band hw h hc
    exact ⟨⟨p,hp,le_antisymm (by linarith) (bound _ hp)⟩,bound⟩

theorem forward (hw : Lengths M w) (h : models M w t d) : gapModel N w r d :=
  fun i j lt => (P.metric_cut hw lt _).mp (h i j)

theorem inverse (hw : Lengths M w) (h : gapModel N w r d)
    (hd : wellFormedTable n d) : models M w t d := by
  intro i j
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact (P.metric_cut hw lt _).mpr (h _ _ lt)
  · rw [hd.1 _ i.isLt]
    exact best.self hw _
  · rw [hd.2.1 _ i.isLt _ j.isLt]
    exact ((P.metric_cut hw lt _).mpr (h _ _ lt)).symm hw

end Opposed

end
end CoopMinimumFaces
