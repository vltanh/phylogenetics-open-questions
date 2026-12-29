module

public import OrderedDisplays.Shape
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {L : Type} {x y : L} {a b c d t : Hierarchy L} {p q r s : ℝ}

open Hierarchy

/-- An indexed expansion before collecting coincident bases. -/
def Expansion (n : ℕ) (f : ℕ → ℝ) (v : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (base weight : I → ℝ) (u : I),
    Fintype.card I ≤ 2^n ∧ base u = v ∧ weight u ≠ 0 ∧
    (∀ i, base i ≠ 0) ∧ (∀ i, i ≠ u → |v| < |base i|) ∧
    ∀ k : ℕ, f k = ∑ i : I, weight i * (base i)^k

lemma expansion_start {n : ℕ} (h : Switch p r) (hn : 1 ≤ n) :
    Expansion n (fun k => 1-r^k) r := by
  refine ⟨Bool,inferInstance,(fun z => if z then r else 1),
    (fun z => if z then -1 else 1),true,?_,rfl,neg_ne_zero.mpr one_ne_zero,?_,?_,?_⟩
  · simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
  · intro i
    cases i <;> simp [h.ne]
  · intro i hi
    cases i
    · simpa using h.2.2.2.1
    · exact (hi rfl).elim
  · intro k
    simp
    ring

lemma expansion_step {n n' : ℕ} {v : ℝ} {f : ℕ → ℝ} (h : Switch p r)
    (hn : 1 + n ≤ n') (hf : Expansion n f v) :
    Expansion n' (fun k => (1 + (1-p)/p * r^k)*f k) (r*v) := by
  obtain ⟨I,inst,base,weight,u,hcard,hb,hw,hz,hs,he⟩ := hf
  let α := (1-p)/p
  let g : Bool × I → ℝ := fun z => if z.1 then r * base z.2 else base z.2
  let w : Bool × I → ℝ := fun z => if z.1 then α * weight z.2 else weight z.2
  refine ⟨Bool × I,inferInstance,g,w,(true,u),?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool]
    apply le_trans _ (Nat.pow_le_pow_right (by decide) hn)
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ hcard
  · simp [g,hb]
  · exact mul_ne_zero h.odds.ne' hw
  · rintro ⟨z,i⟩
    cases z
    · exact hz i
    · exact mul_ne_zero h.ne (hz i)
  · rintro ⟨z,i⟩ hi
    rw [abs_mul]
    cases z
    · have hv : 0 < |v| := abs_pos.mpr (hb ▸ hz u)
      have le : |v| ≤ |base i| := by
        by_cases e : i = u
        · rw [e,hb]
        · exact (hs i e).le
      exact lt_of_lt_of_le (mul_lt_of_lt_one_left hv h.2.2.2.1) le
    · change |r| * |v| < |r * base i|
      rw [abs_mul]
      exact mul_lt_mul_of_pos_left (hs i (fun e => hi (by rw [e]))) h.2.2.1
  · intro k
    dsimp only
    rw [he,Fintype.sum_prod_type,Fintype.sum_bool,add_mul,one_mul,add_comm,Finset.mul_sum]
    simp only [g,w,ite_true,Bool.false_eq_true,ite_false]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    unfold α
    ring

lemma Expansion.collect {n : ℕ} {v : ℝ} {f : ℕ → ℝ} (hf : Expansion n f v) :
    ∃ (B : Finset ℝ) (c : ℝ → ℝ), B.card ≤ 2^n ∧ v ∈ B ∧
      (∀ a ∈ B, a ≠ 0 ∧ c a ≠ 0) ∧ (∀ a ∈ B, a ≠ v → |v| < |a|) ∧
      ∀ k : ℕ, f k = ∑ a ∈ B, c a * a^k := by
  classical
  obtain ⟨I,inst,base,weight,u,hcard,hb,hw,hz,hs,he⟩ := hf
  let B := Finset.univ.image base
  let c (a : ℝ) := ∑ i : I with base i = a, weight i
  have hu : c v = weight u := by
    apply Finset.sum_eq_single_of_mem u (by simp [hb])
    intro i hi hne
    have hi' : base i = v := (Finset.mem_filter.mp hi).2
    have h := hs i hne
    rw [hi'] at h
    exact (lt_irrefl _ h).elim
  refine ⟨B.filter fun a => c a ≠ 0,c,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hcard)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,Finset.mem_univ u,hb⟩,hu.symm ▸ hw⟩
  · intro a ha
    have ⟨hb',hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb'
    exact ⟨hz i,hc⟩
  · intro a ha hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact hs i (fun e => hn (e ▸ hb))
  · intro k
    have maps : ∀ i ∈ Finset.univ, base i ∈ B :=
      fun _ hi => Finset.mem_image_of_mem base hi
    rw [he, Finset.sum_filter_of_ne (fun x _ h => left_ne_zero_of_mul h),
      ← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold c
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

variable [DecidableEq L]

lemma lca_expansion (ht : Valid t) (hi : x ∈ labels t) (hj : y ∈ labels t)
    (hn : x ≠ y) : ∃ v, lcaBase x y t = some v ∧
      Expansion (depth t) (normalizedCross t x y) v := by
  induction t with
  | leaf i =>
    simp [labels] at hi hj
    exact (hn (hi.trans hj.symm)).elim
  | fork p r a b ia ib =>
    rw [labels,List.mem_append] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · obtain ⟨v,hv,he⟩ := ia ht.left hi hj
      refine ⟨r*v,by simp [lcaBase,hi,hj,hv],?_⟩
      rw [show normalizedCross (fork p r a b) x y = _ from funext (norm_L ht hi hj)]
      exact expansion_step ht.switch (by rw [depth]; omega) he
    · refine ⟨r,by simp [lcaBase,hi,hj,ht.noR hi,ht.noL hj],?_⟩
      rw [show normalizedCross (fork p r a b) x y = _ from funext (norm_split ht hi hj)]
      exact expansion_start ht.switch (by rw [depth]; omega)
    · refine ⟨r,by simp [lcaBase,hi,hj,ht.noL hi,ht.noR hj],?_⟩
      rw [show normalizedCross (fork p r a b) x y = (fun k => 1-r^k) from
        funext fun k => by rw [← norm_flip,norm_split ht.flip hi hj]]
      exact expansion_start ht.switch (by rw [depth]; omega)
    · obtain ⟨v,hv,he⟩ := ib ht.right hi hj
      refine ⟨r*v,by simp [lcaBase,hi,hj,ht.noL hi,hv],?_⟩
      rw [show normalizedCross (fork p r a b) x y = _ from funext (norm_R ht hi hj)]
      exact expansion_step ht.switch.flip (by rw [depth]; omega) he

theorem smallest_exponential_base
    (t : Hierarchy L) (ht : Valid t) (i j : L) (hi : i ∈ labels t) (hj : j ∈ labels t)
    (hij : i ≠ j) :
    ∃ (B : Finset ℝ) (coefficient : ℝ → ℝ) (b : ℝ),
      B.card ≤ 2^depth t ∧ lcaBase i j t = some b ∧ b ∈ B ∧
      (∀ a ∈ B, a ≠ 0 ∧ coefficient a ≠ 0) ∧
      (∀ a ∈ B, a ≠ b → |b| < |a|) ∧
      ∀ k : ℕ, normalizedCross t i j k = ∑ a ∈ B, coefficient a * a^k := by
  obtain ⟨v,hv,he⟩ := lca_expansion ht hi hj hij
  obtain ⟨B,c,hc,hm,h⟩ := he.collect
  exact ⟨B,c,v,hc,hv,hm,h⟩

end OrderedDisplays
