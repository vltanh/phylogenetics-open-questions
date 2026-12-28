module

public import ReflectiveLevel.Frame
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

lemma one_two {P : V → Prop} (h : One P) : Two P :=
  fun _ _ _ e d _ ne => (ne (h e d)).elim

lemma split_two {P Q R : V → Prop} (s : One Q) (t : One R)
    (h : ∀ ⦃u⦄, P u → Q u ∨ R u) : Two P := by
  intro a b c e d p ne
  rcases h e with l|l <;> rcases h d with r|r
  · exact (ne (s l r)).elim
  · exact (h p).imp (fun z => s z l) (fun z => t z r)
  · exact ((h p).imp (fun z => s z r) (fun z => t z l)).symm
  exact (ne (t l r)).elim

lemma pair_two {P : V → Prop} (u v : V) (h : ∀ ⦃w⦄, P w → w = u ∨ w = v) : Two P :=
  split_two (Q:=fun x => x = u) (R:=fun x => x = v)
    (fun _ _ p q => p.trans q.symm) (fun _ _ p q => p.trans q.symm) h

lemma increasing_free (age : V → ℕ) (h : ∀ ⦃u v⦄, E u v → age u < age v) : Free E := by
  have inc {u v} (p : TransGen E u v) : age u < age v := by
    induction p with
    | single e => exact h e
    | tail _ e ih => exact lt_trans ih (h e)
  exact fun _ p => lt_irrefl _ (inc p)

namespace Spine

inductive Cell (n : ℕ)
  | root
  | chain (b : Bool) (i : Fin n)
  | gate (i : Fin n)
  | tip (i : Fin n)
  deriving Fintype, DecidableEq

open Cell

variable {n : ℕ} {P : Fin n → Bool → Prop} {v : Cell n}

def Wire (P : Fin n → Bool → Prop) : Cell n → Cell n → Prop
  | root, chain _ j => j.val = 0
  | chain b i, chain c j => b = c ∧ i.val + 1 = j.val
  | chain b i, gate j => i = j ∧ P i b
  | gate i, tip j => i = j
  | _, _ => False

def All (i : Fin n) (b : Bool) := b = true ∨ i.val ≠ 0

def age : Cell n → ℕ
  | root => 0
  | chain _ i => i.val + 1
  | gate _ => n + 1
  | tip _ => n + 2

lemma wire_free (P : Fin n → Bool → Prop) : Free (Wire P) := by
  apply increasing_free age
  rintro (⟨⟩|⟨b,i⟩|i|i) (⟨⟩|⟨c,j⟩|j|j) h <;> simp only [Wire,age] at * <;> omega

lemma chain_reach {i j : Fin n} {b}
    (le : i.val ≤ j.val) : Path (Wire P) (chain b i) (chain b j) := by
  induction eq : j.val using Nat.strong_induction_on generalizing j with
  | ind x ih =>
    by_cases e : i.val = j.val
    · rw [Fin.ext e]
    let w : Fin n := ⟨j.val - 1,by omega⟩
    have h : w.val + 1 = j.val := by dsimp [w]; omega
    exact .tail (ih _ (show w.val < x by omega) (by omega) rfl) ⟨rfl,h⟩

lemma all_reach (v : Cell n) : Path (Wire All) root v := by
  have f (b : Bool) (i : Fin n) : Path (Wire All) root (chain b i) :=
    .head (show Wire All root (chain b ⟨0,Nat.zero_lt_of_lt i.isLt⟩) from rfl) (chain_reach (by simp))
  have g (i : Fin n) : Path (Wire All) root (gate i) :=
    .tail (f true i) ⟨rfl,.inl rfl⟩
  cases v with
  | root => exact .refl
  | chain b i => exact f b i
  | gate i => exact g i
  | tip i => exact .tail (g i) rfl

lemma chain_pin (P : Fin n → Bool → Prop) (b : Bool) (i : Fin n) :
    One (Inp (Wire P) (chain b i)) := by
  rintro (⟨⟩|⟨c,j⟩|j|j) (⟨⟩|⟨d,k⟩|k|k) h q <;> simp only [Inp, Wire] at *
  · omega
  · omega
  rw [h.1,q.1,Fin.ext (show j.val = k.val by omega)]

lemma tip_pin (P : Fin n → Bool → Prop) (i : Fin n) :
    One (Inp (Wire P) (tip i)) := by
  rintro (⟨⟩|⟨c,j⟩|j|j) (⟨⟩|⟨d,k⟩|k|k) h q <;> simp only [Inp,Wire] at *
  rw [h,q]

lemma gate_parent {i : Fin n} (e : Wire P v (gate i)) :
    ∃ b, v = chain b i ∧ P i b := by
  cases v <;> simp only [Wire] at e
  next b j =>
    obtain ⟨rfl,d⟩ := e
    exact ⟨b,rfl,d⟩

lemma join_gate (e : Join (Wire P) v) :
    ∃ i, v = gate i ∧ P i false ∧ P i true := by
  cases v with
  | root => exact (e (by rintro (⟨⟩|⟨b,i⟩|i|i) _ h <;> simp [Inp,Wire] at h)).elim
  | chain b i => exact (e (chain_pin P b i)).elim
  | tip i => exact (e (tip_pin P i)).elim
  | gate i =>
    obtain ⟨a,b,t,p,ne⟩ := fail_one e
    obtain ⟨c,rfl,pc⟩ := gate_parent (show Wire P a (gate i) from t)
    obtain ⟨d,rfl,pd⟩ := gate_parent (show Wire P b (gate i) from p)
    refine ⟨i,rfl,?_⟩
    cases c <;> cases d
    · contradiction
    · exact ⟨pc,pd⟩
    · exact ⟨pd,pc⟩
    contradiction

lemma wire_frame (n : ℕ) : Frame (@Wire n All) root := by
  refine ⟨wire_free _,fun _ _ _ => all_reach _,?_,?_,?_⟩
  · intro v
    by_cases h : Join (Wire All) v
    · obtain ⟨i,rfl,_⟩ := join_gate h
      apply pair_two (chain false i) (chain true i)
      intro w t
      obtain ⟨b,rfl,_⟩ := gate_parent (show Wire All w (gate i) from t)
      cases b <;> simp
    exact one_two (not_not.mp h)
  · intro v
    cases v with
    | root =>
      apply split_two (Q:=fun v => ∃ i : Fin n, i.val = 0 ∧ v = chain false i)
        (R:=fun v => ∃ i : Fin n, i.val = 0 ∧ v = chain true i)
      · rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩
        rw [Fin.ext (a.trans b.symm)]
      · rintro _ _ ⟨i,a,rfl⟩ ⟨j,b,rfl⟩
        rw [Fin.ext (a.trans b.symm)]
      rintro (⟨⟩|⟨b,i⟩|i|i) e <;> simp only [Wire] at e
      cases b
      · exact .inl ⟨i,e,rfl⟩
      exact .inr ⟨i,e,rfl⟩
    | chain b i =>
      apply split_two (Q:=fun v => ∃ j : Fin n, i.val + 1 = j.val ∧ v = chain b j)
        (R:=fun v => v = gate i)
      · rintro _ _ ⟨j,a,rfl⟩ ⟨l,t,rfl⟩
        rw [Fin.ext (a.symm.trans t)]
      · exact fun _ _ a b => a.trans b.symm
      rintro (⟨⟩|⟨c,j⟩|j|j) e <;> simp only [Wire] at e
      · exact .inl ⟨j,e.2,by rw [e.1]⟩
      exact .inr (congrArg gate e.1.symm)
    | gate i =>
      apply one_two
      rintro (⟨⟩|⟨b,j⟩|j|j) (⟨⟩|⟨c,l⟩|l|l) p q <;> simp only [Wire] at *
      rw [← p,← q]
    | tip i =>
      apply one_two
      rintro (⟨⟩|⟨b,j⟩|j|j) _ p <;> simp only [Wire] at p
  intro v h
  obtain ⟨i,rfl,_⟩ := join_gate h
  rintro (⟨⟩|⟨b,j⟩|j|j) (⟨⟩|⟨c,l⟩|l|l) p q <;> simp only [Wire] at *
  rw [← p,← q]

end Spine

end ReflectiveLevel
