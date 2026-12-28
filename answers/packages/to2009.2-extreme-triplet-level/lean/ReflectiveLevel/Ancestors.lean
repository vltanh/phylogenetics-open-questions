module

public import ReflectiveLevel.Frame

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {n : ℕ} {p : Fin n → Fin n} {v u a b c ρ : Fin n}

def TreeEdge (p : Fin n → Fin n) (ρ u v : Fin n) := v ≠ ρ ∧ u = p v

def ancestors (p : Fin n → Fin n) (ρ : Fin n) : ℕ → Fin n → ℕ
  | 0, v => 2 ^ v.val
  | d+1, v => 2 ^ v.val ||| if v = ρ then 0 else ancestors p ρ d (p v)

lemma ancestor_bit {age : Fin n → ℕ} (lt : ∀ v, v ≠ ρ → age (p v) < age v)
    {d : ℕ} (h : age v ≤ d) (i : ℕ) :
    (ancestors p ρ d v).testBit i = true ↔
      ∃ w : Fin n, w.val = i ∧ Path (TreeEdge p ρ) w v := by
  induction d generalizing v with
  | zero =>
    simp only [ancestors,Nat.testBit_two_pow,decide_eq_true_eq]
    refine ⟨fun t => ⟨v,t,.refl⟩,?_⟩
    rintro ⟨w,t,r⟩
    rcases r.cases_tail with eq|⟨_,_,e⟩
    · exact congrArg Fin.val eq |>.trans t
    exact ((lt v e.1).not_ge (h.trans (Nat.zero_le _))).elim
  | succ d ih =>
    rw [ancestors,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    by_cases eq : v = ρ
    · rw [ite_eq_left eq]
      simp only [Nat.zero_testBit,Bool.false_eq_true,or_false]
      refine ⟨fun t => ⟨v,t,.refl⟩,?_⟩
      rintro ⟨w,t,r⟩
      rcases r.cases_tail with e|⟨_,_,e⟩
      · exact congrArg Fin.val e |>.trans t
      exact (e.1 eq).elim
    rw [ite_eq_right eq,ih (v:=p v) (by have := lt v eq;omega)]
    constructor
    · rintro (t|⟨w,t,r⟩)
      · exact ⟨v,t,.refl⟩
      exact ⟨w,t,.tail r ⟨eq,rfl⟩⟩
    rintro ⟨w,t,r⟩
    rcases r.cases_tail with e|⟨u,q,_,rfl⟩
    · exact .inl ((congrArg Fin.val e).trans t)
    exact .inr ⟨w,t,q⟩

def splitMask (a b c : ℕ) : Bool := decide (a &&& b ≠ (a &&& b) &&& c)

lemma split_iff (a b c : ℕ) : splitMask a b c = true ↔
    ∃ i, a.testBit i = true ∧ b.testBit i = true ∧ ¬ c.testBit i = true := by
  simp only [splitMask,decide_eq_true_eq]
  constructor
  · intro ne
    by_contra! h
    apply ne
    apply Nat.eq_of_testBit_eq
    intro i
    specialize h i
    simp only [Nat.testBit_and]
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha,hb] at h ⊢
    exact h
  rintro ⟨i,x,y,z⟩ eq
  have t := congrArg (fun q => Nat.testBit q i) eq
  simp [Nat.testBit_and,x,y,z] at t

lemma close_iff_bit {age : Fin n → ℕ} (lt : ∀ v, v ≠ ρ → age (p v) < age v) (a b c : Fin n) :
    Close (TreeEdge p ρ) a b c ↔ splitMask
      (ancestors p ρ (age a) a) (ancestors p ρ (age b) b) (ancestors p ρ (age c) c) = true := by
  rw [split_iff]
  have mem (x) (i) := ancestor_bit lt (v:=x) le_rfl i
  simp only [mem]
  constructor
  · rintro ⟨u,f,g,h⟩
    refine ⟨u.val,⟨u,rfl,f⟩,⟨u,rfl,g⟩,?_⟩
    rintro ⟨w,e,p⟩
    exact h (Fin.ext e ▸ p)
  rintro ⟨i,⟨u,rfl,f⟩,⟨w,e,g⟩,h⟩
  exact ⟨u,f,Fin.ext e ▸ g,fun q => h ⟨u,rfl,q⟩⟩

end ReflectiveLevel
