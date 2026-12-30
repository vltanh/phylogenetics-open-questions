module

public import HaplotypeCuts.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.SplitIfs
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace HaplotypeCuts

open Finset
open scoped BigOperators

theorem bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_sum_eq_of_neq {x y z w : Bit} (hxy : x ≠ y) (hzw : z ≠ w) :
    x + y = z + w := by
  rcases bit_zero_or_one x with rfl | rfl <;>
  rcases bit_zero_or_one y with rfl | rfl <;>
  rcases bit_zero_or_one z with rfl | rfl <;>
  rcases bit_zero_or_one w with rfl | rfl <;> norm_num at *

theorem bit_sum_self (x : Bit) : x + x = 0 := by
  fin_cases x <;> decide

/-- Agreement of endpoint sums extends from a spanning cut family to every function. -/
theorem sums_eq_of_spanning {V : Type*} {C : Finset (Cut V)} (hc : SpanningCuts C)
    {u v x y : V} (h : ∀ c ∈ C, c u + c v = c x + c y) :
    ∀ c : Cut V, c u + c v = c x + c y := by
  intro c
  have mem : c ∈ Submodule.span Bit ((C : Set (Cut V)) ∪ {1}) := by
    rw [hc]; trivial
  induction mem using Submodule.span_induction with
  | mem c hc =>
      rcases hc with hc | hc
      · exact h c hc
      · rcases Set.mem_singleton_iff.mp hc with rfl; rfl
  | zero => simp
  | add c d _ _ hc hd =>
      simp only [Pi.add_apply]
      calc
        c u + d u + (c v + d v) = (c u + c v) + (d u + d v) := by ring
        _ = (c x + c y) + (d x + d y) := by rw [hc, hd]
        _ = c x + d x + (c y + d y) := by ring
  | smul z c _ hc =>
      simp only [Pi.smul_apply, smul_eq_mul]
      simpa only [mul_add] using congrArg (fun w : Bit => z * w) hc

/-- Two nonloop unordered pairs with the same sums for all vertex functions coincide. -/
theorem unordered_eq_of_sums {V : Type*} [DecidableEq V] {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y)
    (h : ∀ c : Cut V, c u + c v = c x + c y) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hx : u = x ∨ u = y := by
    by_contra hh
    have hhx : u ≠ x := (not_or.mp hh).1
    have hhy : u ≠ y := (not_or.mp hh).2
    have z := h (fun s => if s = u then 1 else 0)
    have hvu : v ≠ u := Ne.symm huv
    have hxu : x ≠ u := Ne.symm hhx
    have hyu : y ≠ u := Ne.symm hhy
    simp [hvu, hxu, hyu] at z
  rcases hx with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    by_contra hvy
    have z := h (fun s => if s = v then 1 else 0)
    simp [huv, Ne.symm hvy] at z
  · right; refine ⟨rfl, ?_⟩
    by_contra hvx
    have z := h (fun s => if s = v then 1 else 0)
    simp [huv, Ne.symm hvx] at z

theorem nonempty_separatingCuts {E V : Type*} [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e) (e : E) :
    (separatingCuts a b C e).Nonempty := by
  by_contra h
  have eqs : ∀ c ∈ C, c (a e) = c (b e) := by
    intro c hC
    by_contra hne
    exact h ⟨c, mem_filter.mpr ⟨hC, hne⟩⟩
  have all := sums_eq_of_spanning hc (u := a e) (v := b e)
      (x := a e) (y := a e) (by intro c hC; rw [eqs c hC])
  have zz := all (fun s => if s = a e then 1 else 0)
  have hn' : b e ≠ a e := Ne.symm (hn e)
  have hz : (1 : Bit) = 0 := by
    simpa only [ite_eq_left rfl, ite_eq_right hn', ite_true, add_zero, bit_sum_self] using zz
  exact (by decide : (1 : Bit) ≠ 0) hz

theorem one_cut_edges_unique {E V : Type*} [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f)
    {e f : E} {s : Cut V}
    (he : separatingCuts a b C e = {s}) (hf : separatingCuts a b C f = {s}) : e = f := by
  apply hi
  apply unordered_eq_of_sums (hn e) (hn f)
  apply sums_eq_of_spanning hc
  intro c hC
  by_cases hcs : c = s
  · have he' : c (a e) ≠ c (b e) := by
      have : c ∈ separatingCuts a b C e := by rw [he]; simp [hcs]
      exact (mem_filter.mp this).2
    have hf' : c (a f) ≠ c (b f) := by
      have : c ∈ separatingCuts a b C f := by rw [hf]; simp [hcs]
      exact (mem_filter.mp this).2
    exact bit_sum_eq_of_neq he' hf'
  · have he' : c (a e) = c (b e) := by
      by_contra hh
      have : c ∈ separatingCuts a b C e := mem_filter.mpr ⟨hC, hh⟩
      rw [he] at this
      exact hcs (mem_singleton.mp this)
    have hf' : c (a f) = c (b f) := by
      by_contra hh
      have : c ∈ separatingCuts a b C f := mem_filter.mpr ⟨hC, hh⟩
      rw [hf] at this
      exact hcs (mem_singleton.mp this)
    rw [he', hf', bit_sum_self, bit_sum_self]

theorem single_edge_count {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    (univ.filter fun e => (separatingCuts a b C e).card = 1).card ≤ C.card := by
  classical
  let S := univ.filter fun e => (separatingCuts a b C e).card = 1
  have choose : ∀ e ∈ S, ∃ c ∈ C, separatingCuts a b C e = {c} := by
    intro e he
    obtain ⟨c, hc'⟩ := card_eq_one.mp (mem_filter.mp he).2
    refine ⟨c, ?_, hc'⟩
    have : c ∈ separatingCuts a b C e := by rw [hc']; simp
    exact (mem_filter.mp this).1
  choose f hf hf' using choose
  let F : E → Cut V := fun e => if h : e ∈ S then f e h else 0
  have hmem : ∀ e ∈ S, F e ∈ C := by
    intro e he
    simpa [F, he] using hf e he
  have hinj : Set.InjOn F S := by
    intro e he g hg heq
    apply one_cut_edges_unique a b hc hn hi (hf' e he)
    have hfe : F e = f e he := dite_eq_left he
    have hfg : F g = f g hg := dite_eq_left hg
    have heq' : f e he = f g hg := hfe.symm.trans (heq.trans hfg)
    exact (hf' g hg).trans
      (congrArg (fun c => ({c} : Finset (Cut V))) heq'.symm)
  have : S.card ≤ C.card := by
    calc
      S.card = (S.image F).card := (card_image_iff.mpr hinj).symm
      _ ≤ C.card := card_le_card (by simpa only [image_subset_iff] using hmem)
  exact this

theorem incidence_count {E V : Type*} [Fintype E] (a b : E → V) (C : Finset (Cut V)) :
    (∑ e : E, (separatingCuts a b C e).card) = ∑ c ∈ C, cutSize a b c := by
  classical
  simp only [separatingCuts, cutSize, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

/-- `lem:density` The edge incidence inequality retains each cut capacity. -/
theorem cut_basis_density {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (∑ c ∈ C, cutSize a b c) + C.card := by
  classical
  have hp : ∀ e, 2 ≤ (separatingCuts a b C e).card +
      if (separatingCuts a b C e).card = 1 then 1 else 0 := by
    intro e
    have hh := card_pos.mpr (nonempty_separatingCuts a b hc hn e)
    split_ifs <;> omega
  have hs := sum_le_sum (s := (univ : Finset E)) (fun e _ => hp e)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
  have hid : (∑ e : E, if (separatingCuts a b C e).card = 1 then 1 else 0) =
      (univ.filter fun e => (separatingCuts a b C e).card = 1).card :=
    (Finset.card_filter (fun e => (separatingCuts a b C e).card = 1) univ).symm
  rw [hid, incidence_count] at hs
  have hb := single_edge_count a b hc hn hi
  omega

/-- `lem:density` Uniform capacities bound the number of edges. -/
theorem certificate_density {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (a b : E → V) {ℓ : ℕ} (cert : CutCertificate a b ℓ)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) := by
  have h := cut_basis_density a b cert.spanning hn hi
  have hsum : (∑ c ∈ cert.cuts, cutSize a b c) ≤ cert.cuts.card * ℓ := by
    calc
      _ ≤ ∑ _c ∈ cert.cuts, ℓ := sum_le_sum cert.capacities
      _ = _ := by simp
  have hsize : cert.cuts.card ≤ Fintype.card V - 1 := by have := cert.size; omega
  calc
    2 * Fintype.card E ≤ cert.cuts.card * ℓ + cert.cuts.card := h.trans (Nat.add_le_add_right hsum _)
    _ = (ℓ + 1) * cert.cuts.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsize

end HaplotypeCuts
