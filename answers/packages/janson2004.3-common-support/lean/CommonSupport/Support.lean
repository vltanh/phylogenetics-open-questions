module

public import CommonSupport.Defs

@[expose] public section

namespace CommonSupport

open scoped BigOperators

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem probability_pos_iff (M : A → A → NNReal) (n : ℕ)
    (a : A) (t : Boundary A B n) :
    0 < boundaryProbability M n a t ↔ Supports (fun i j => 0 < M i j) n a t := by
  induction n generalizing a with
  | zero =>
    classical
    change (0 < (if a = t then (1 : NNReal) else 0)) ↔ a = t
    by_cases h : a = t
    · rw [if_pos h]
      exact ⟨fun _ => h, fun _ => zero_lt_one⟩
    · rw [if_neg h]
      exact ⟨fun hp => False.elim ((lt_irrefl _) hp), fun hh => False.elim (h hh)⟩
  | succ n ih =>
    have hm : ∀ x y : NNReal, 0 < x * y ↔ 0 < x ∧ 0 < y := by
      intro x y
      simp only [pos_iff_ne_zero, mul_ne_zero_iff]
    have hp : ∀ f : B → NNReal, 0 < ∏ b, f b ↔ ∀ b, 0 < f b := by
      intro f
      simp [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    simp only [boundaryProbability, Supports, hp, Finset.sum_pos_iff,
      Finset.mem_univ, true_and, hm, ih]

theorem witness_zero_iff (R : A → A → Prop) (p : A × Finset A) :
    Witness (B := B) R 0 p ↔ p ∈ initial := by
  simp only [Witness, Supports, initial, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, hn⟩ hp
    exact hn p.1 hp ht
  · intro hp
    exact ⟨p.1, rfl, fun a ha heq => hp (heq ▸ ha)⟩

theorem witness_succ_iff (R : A → A → Prop) (n : ℕ)
    (E : Finset (A × Finset A)) (hE : ∀ p, p ∈ E ↔ Witness (B := B) R n p)
    (p : A × Finset A) :
    Witness (B := B) R (n + 1) p ↔ CanStep (B := B) R E p := by
  classical
  constructor
  · rintro ⟨t, hpos, hneg⟩
    change ∀ b : B, ∃ c : A, R p.1 c ∧ Supports R n c (t b) at hpos
    choose child hchild hsup using hpos
    refine ⟨child, fun b => Finset.univ.filter (fun a => ¬ Supports R n a (t b)), ?_, ?_⟩
    · intro b
      refine ⟨hchild b, (hE _).mpr ?_⟩
      exact ⟨t b, hsup b, fun a ha => (Finset.mem_filter.mp ha).2⟩
    · intro a ha
      have hn := hneg a ha
      change ¬ (∀ b : B, ∃ c : A, R a c ∧ Supports R n c (t b)) at hn
      push_neg at hn
      obtain ⟨b, hb⟩ := hn
      exact ⟨b, fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb c hc⟩⟩
  · rintro ⟨child, block, hc, hb⟩
    have hw : ∀ b : B, Witness (B := B) R n (child b, block b) :=
      fun b => (hE _).mp (hc b).2
    choose t htpos htneg using hw
    refine ⟨t, ?_, ?_⟩
    · intro b
      exact ⟨child b, (hc b).1, htpos b⟩
    · intro a ha hsup
      obtain ⟨b, hb⟩ := hb a ha
      obtain ⟨c, hcR, hcSup⟩ := hsup b
      exact htneg b c (hb c hcR) hcSup

theorem mem_exclusions_iff (R : A → A → Prop) (n : ℕ) (p : A × Finset A) :
    p ∈ exclusions (B := B) R n ↔ Witness (B := B) R n p := by
  classical
  induction n generalizing p with
  | zero => exact (witness_zero_iff R p).symm
  | succ n ih =>
    simp only [exclusions, step, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (witness_succ_iff (B := B) R n (exclusions (B := B) R n) ih p).symm

theorem common_iff_no_singleton (R : A → A → Prop) (n : ℕ) :
    CommonAt (B := B) R n ↔ ∀ a a' : A, (a, {a'}) ∉ exclusions (B := B) R n := by
  classical
  simp only [mem_exclusions_iff]
  constructor
  · intro h a a' hw
    obtain ⟨t, hp, hn⟩ := hw
    exact hn a' (Finset.mem_singleton_self _) ((h a a' t).mp hp)
  · intro h a a' t
    constructor
    · intro hp
      by_contra hn
      exact h a a' ⟨t, hp, by simpa using hn⟩
    · intro hp
      by_contra hn
      exact h a' a ⟨t, hp, by simpa using hn⟩

theorem common_probability_iff (M : A → A → NNReal) (n : ℕ) :
    (∀ (a a' : A) (t : Boundary A B n),
      (0 < boundaryProbability M n a t ↔ 0 < boundaryProbability M n a' t)) ↔
      CommonAt (B := B) (fun i j => 0 < M i j) n := by
  simp only [probability_pos_iff, CommonAt]

end CommonSupport
