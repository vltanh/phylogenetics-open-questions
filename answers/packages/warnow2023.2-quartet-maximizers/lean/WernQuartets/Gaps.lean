module
public import WernQuartets.Spine
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

variable {n : ℕ} (h : 6 ≤ n) {Q : Profile n} (sub : Q ⊆ cycleSupport n)
    (co : Coherent (resolve Q))

def cutAt (Q : Profile n) (x : Fin n) (g : ℕ) : Prop :=
  ∀ i, inside i →
    (i.val-1 ≤ g → resolve Q (lo h) i x (hi h)) ∧
    (g < i.val-1 → resolve Q (lo h) x i (hi h))

include sub co in
private lemma choose_gap {x : Fin n} (hx : x.val < 2) :
    ∃ g : ℕ, 1 ≤ g ∧ g < n-2 ∧ cutAt h Q x g := by
  let S := univ.filter fun i => i = lo h ∨ (inside i ∧ resolve Q (lo h) i x (hi h))
  have hn : S.Nonempty := ⟨lo h, mem_filter.mpr ⟨mem_univ _, .inl rfl⟩⟩
  obtain ⟨m,hm,bound⟩ := exists_max_image S Fin.val hn
  have mem := (mem_filter.mp hm).2
  have range : 2 ≤ m.val ∧ m.val < n-1 := by
    rcases mem with rfl | ⟨hi',_⟩
    · simp only [lo, Fin.val_mk]
      omega
    · unfold inside at hi'
      omega
  refine ⟨m.val-1,by omega,by omega,?_⟩
  intro i hi'
  have ap := inner h hi' hx
  have ri := hi'
  unfold inside at ri
  constructor
  · intro hle
    rcases mem with e | ⟨hm',em⟩
    · have eq : m.val = 2 := congrArg Fin.val e
      omega
    by_cases e : i = m
    · exact e.symm ▸ em
    have lt : i.val < m.val := by omega
    have ap' : Apart (lo h) i m (hi h) := by
      unfold inside at hm'
      simp only [Apart, lo, hi, ne_eq, Fin.ext_iff]
      omega
    exact before_trans co ap ap' (inner h hm' hx).2.2.2.1
      (ordinary h sub co hi' hm' lt) em
  · intro hlt
    rcases mixed h sub co hx hi' with e | e
    · have := bound i (mem_filter.mpr ⟨mem_univ _,.inr ⟨hi',e⟩⟩)
      omega
    · exact e

lemma witness_index {a b : ℕ} (ha : 1 ≤ a) (hlt : a < b) (hb : b < n-2) :
    ∃ i : Fin n, inside i ∧ a < i.val-1 ∧ i.val-1 ≤ b := by
  refine ⟨⟨b+1,by omega⟩, ?_⟩
  simp only [inside]
  omega

include co in
private lemma from_gap_lt {a b : ℕ} {x y : Fin n}
    (ap : Apart (lo h) x y (hi h)) (hx : x.val < 2) (hy : y.val < 2)
    (ha : 1 ≤ a) (hb : b < n-2) (lt : a < b)
    (ca : cutAt h Q x a) (cb : cutAt h Q y b) : resolve Q (lo h) x y (hi h) := by
  obtain ⟨i,hi',ai,ib⟩ := witness_index ha lt hb
  have ap' := inner h hi' hx
  exact before_trans co ap (by grind [Apart]) (inner h hi' hy).2.2.2.1
    ((ca i hi').2 ai) ((cb i hi').1 ib)

include sub co in
lemma choose_placement :
    ∃ p : Placement n, (p.cherry = true ↔ resolve Q (lo h) (hi h) (botA h) (botB h)) ∧
      ∀ x : Fin n, x.val < 2 → cutAt h Q x (if x.val = 0 then p.leftGap else p.rightGap) := by
  have ha : (botA h).val < 2 := by simp [botA]
  have hb : (botB h).val < 2 := by simp [botB]
  obtain ⟨a,ap,ar,ca⟩ := choose_gap h sub co ha
  obtain ⟨b,bp,br,cb⟩ := choose_gap h sub co hb
  have apart := bot_apart h
  have le : a ≤ b := by
    by_contra! lt
    have e := from_gap_lt h co (by grind [Apart]) hb ha bp ar lt cb ca
    have := comparable_order h sub (by grind [Apart]) e (.inl ⟨hb,ha⟩)
    simp [botA, botB] at this
  have same : resolve Q (lo h) (hi h) (botA h) (botB h) → a = b := by
    intro e
    by_contra ne
    have f := from_gap_lt h co apart ha hb ap br (lt_of_le_of_ne le ne) ca cb
    exact exclude co apart f e
  let p : Placement n := ⟨a,b,decide (resolve Q (lo h) (hi h) (botA h) (botB h)),
    ap,le,br,fun hc => same (of_decide_eq_true hc)⟩
  refine ⟨p, by simp [p], ?_⟩
  intro x hx
  split
  next he =>
    have eq : x = botA h := Fin.ext he
    exact eq.symm ▸ ca
  next he =>
    have eq : x = botB h := Fin.ext (show x.val = 1 by omega)
    exact eq.symm ▸ cb

lemma two_bottom {x y : Fin n} (ne : x ≠ y) (hx : x.val < 2) (hy : y.val < 2) :
    (x = botA h ∧ y = botB h) ∨ (x = botB h ∧ y = botA h) := by
  simp only [Fin.ext_iff,botA,botB]
  omega

include sub co in
lemma strict_rule {p : Placement n}
    (hc : p.cherry = true ↔ resolve Q (lo h) (hi h) (botA h) (botB h))
    (cuts : ∀ x : Fin n, x.val < 2 → cutAt h Q x (if x.val = 0 then p.leftGap else p.rightGap))
    {x y : Fin n} (ap : Apart (lo h) x y (hi h)) (lt : rank p x < rank p y) :
    resolve Q (lo h) x y (hi h) := by
  have range : (x.val < 2 ∨ inside x) ∧ (y.val < 2 ∨ inside y) := by
    simp only [Apart,lo,hi,ne_eq,Fin.ext_iff] at ap
    unfold inside
    omega
  obtain ⟨ax,ay⟩ := range
  rcases ax with hx | hx <;> rcases ay with hy | hy
  · have xy := rank_order p lt (.inl ⟨hx,hy⟩)
    have ne := ap.2.2.2.1
    have nc : p.cherry ≠ true := fun hch =>
      lt.ne ((tied p ne).mpr ⟨hch,hx,hy⟩)
    have ex : x = botA h := Fin.ext (show x.val = 0 by omega)
    have ey : y = botB h := Fin.ext (show y.val = 1 by omega)
    rw [ex,ey]
    exact (bottoms h sub co).resolve_right (mt hc.mpr nc)
  · apply ((cuts x hx) y hy).2
    unfold inside at hy
    unfold rank at lt
    split_ifs at * <;> omega
  · apply ((cuts y hy) x hx).1
    unfold inside at hx
    unfold rank at lt
    split_ifs at * <;> omega
  · apply ordinary h sub co hx hy
    apply rank_order p lt
    unfold inside at hx hy
    omega

include co in
lemma equal_rule {p : Placement n}
    (hc : p.cherry = true ↔ resolve Q (lo h) (hi h) (botA h) (botB h))
    {x y : Fin n} (ap : Apart (lo h) x y (hi h)) (eq : rank p x = rank p y) :
    resolve Q (lo h) (hi h) x y := by
  have ne := ap.2.2.2.1
  obtain ⟨c,hx,hy⟩ := (tied p ne).mp eq
  rcases two_bottom h ne hx hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hc.mp c
  · exact rev co (by grind [Apart]) (hc.mp c)

end LocalRanks
end WernQuartets
