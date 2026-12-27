module

public import CoverTransfer.Guards

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

theorem railSchedule {V E : Type} [Fintype E] (own : Inc E → V) :
    listedPair own (railOrder own) ∧
    (requests own).Nodup ∧
    (∀ d : Request E, terminal d false ≠ terminal d true) ∧
    ∀ w, (railOrder own w).Nodup ∧
      ∀ d i, (d,i) ∈ railOrder own w ↔ enabled own d ∧ ∃ b, terminal d b = w := by
  have m (w : Rail E) (d : Request E) (i : Bool) :
      (d,i) ∈ railOrder own w ↔ enabled own d ∧ ∃ b, terminal d b = w := by
    simp [railOrder,requests]
  have n : (requests own).Nodup := nodup_toList _
  refine ⟨fun d h i b => (m _ d i).mpr ⟨h,b,rfl⟩, n, ?_,
    fun w => ⟨List.Nodup.filter _ n,m w⟩⟩
  rintro (e|⟨i,j⟩) <;> simp [terminal]

private theorem sumDecoded {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (ps : List (Pass E)) (u : ℕ)
    (h : ∀ P ∈ ps, u ≤ uncut own (decode own order P)) :
    ps.length * u ≤ (ps.map (passCost own order)).sum := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    have a := (h P (by simp)).trans (passDecoding own order listed P)
    have b := ih fun Q hQ => h Q (by simp [hQ])
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    omega

theorem decodeBest {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) (pos : 0 < passes.length) :
    ∃ P ∈ passes, 4 * Fintype.card E + passes.length * uncut own (decode own order P) ≤
      networkScore own order B lab front back passes := by
  have h : passes.toFinset.Nonempty := by
    cases passes with
    | nil => simp at pos
    | cons x _ => exact ⟨x,by simp⟩
  obtain ⟨P,m,least⟩ := exists_min_image _ (fun P => uncut own (decode own order P)) h
  have a := sumDecoded own order listed passes _ (fun Q hm => least Q (List.mem_toFinset.mpr hm))
  exact ⟨P,List.mem_toFinset.mp m,(Nat.add_le_add_left a _).trans
    (guardAccount own order B lab front back passes)⟩

theorem uncutIdentity {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (B : Scaffold R E) (t : ℕ)
    (c : V → Bool) (least : ∀ x, uncut own c ≤ uncut own x) :
    IsLeast (netScores own order B t) (4 * Fintype.card E + t * uncut own c) := by
  constructor
  · exact ⟨_,_,_,_,List.length_replicate,staticScore own order B c t⟩
  rintro _ ⟨lab,front,back,passes,rfl,rfl⟩
  exact (Nat.add_le_add_left (sumDecoded own order listed passes _ (fun _ _ => least _)) _).trans
    (guardAccount own order B lab front back passes)

theorem uncutGap {V E R : Type} [Fintype E] (own : Inc E → V) (B : Scaffold R E)
    (k K t : ℕ) (positive : 1 ≤ k) (large : 4 * Fintype.card E ≤ t) (nonzero : 0 < t) :
    ((∃ c, uncut own c ≤ k) →
      ∃ s ∈ netScores own (railOrder own) B t, s ≤ 2 * t * k) ∧
    ((∀ c, K * k < uncut own c) →
      ∀ s ∈ netScores own (railOrder own) B t, K * t * k < s) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨_,⟨_,_,_,_,List.length_replicate,staticScore own (railOrder own) B c t⟩,?_⟩
    have a := Nat.mul_le_mul_left t h
    have b : t ≤ t * k := by simpa using Nat.mul_le_mul_left t positive
    rw [Nat.mul_assoc]
    omega
  intro far
  rintro _ ⟨lab,front,back,passes,rfl,rfl⟩
  obtain ⟨P,_,hp⟩ := decodeBest own (railOrder own) (railSchedule own).1 B lab front back
    passes nonzero
  have a := Nat.mul_lt_mul_of_pos_left (far (decode own (railOrder own) P)) nonzero
  rw [Nat.mul_comm K,Nat.mul_assoc]
  omega

end
end CoverTransfer
