module
public import Acquisition.Defs

/-! # Exact representation of covers by sequencing plans -/
@[expose] public section
namespace Acquisition
open Taxon Locus
variable {U I : Type*} (S : I → Set U)

private theorem avoid : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide
private theorem exhaust : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    d ≠ a → d ≠ b → d ≠ c → ∀ j, j=a ∨ j=b ∨ j=c ∨ j=d := by decide

private theorem isolated {X : Type*} (f : X → Fin 4) (surj : Function.Surjective f) (x : X)
    (fails : ¬ ∀ j, ∃ t, t ≠ x ∧ f t = j) : ∀ t, f t = f x → t = x := by
  classical
  push Not at fails
  obtain ⟨j,h⟩ := fails
  obtain ⟨t,ht⟩ := surj j
  have tx : t=x := by by_contra ne; exact h t ne ht
  subst t
  intro y hy
  by_contra ne
  exact h y ne (hy.trans ht)

theorem of_cover (P : Set I) (cov : Covers S P) : FourWay (present S P) := by
  classical
  intro f surj
  by_cases ha : ∀ j, ∃ t, t ≠ a ∧ f t = j
  · exact ⟨omitA,ha⟩
  by_cases hb : ∀ j, ∃ t, t ≠ b ∧ f t = j
  · exact ⟨omitB,hb⟩
  have aa := isolated f surj a ha
  have bb := isolated f surj b hb
  have ab : f a ≠ f b := by intro h; cases bb a h
  have ac : f a ≠ f c := by intro h; cases aa c h.symm
  have bc : f b ≠ f c := by intro h; cases bb c h.symm
  obtain ⟨d,da,db,dc⟩ := avoid (f a) (f b) (f c)
  obtain ⟨t,ht⟩ := surj d
  cases t with
  | a => exact (da ht.symm).elim
  | b => exact (db ht.symm).elim
  | c => exact (dc ht.symm).elim
  | item x =>
    obtain ⟨i,pi,si⟩ := cov x
    refine ⟨candidate i,fun j => ?_⟩
    rcases exhaust _ _ _ _ ab ac bc da db dc j with h|h|h|h
    · exact ⟨a,pi,h.symm⟩
    · exact ⟨b,trivial,h.symm⟩
    · exact ⟨c,trivial,h.symm⟩
    · exact ⟨item x,si,ht.trans h.symm⟩

private noncomputable def cut (x : U) : Taxon U → Fin 4 := by
  classical
  exact fun t => match t with
    | a => 0 | b => 1 | c => 2 | item y => if y=x then 3 else 2

private theorem cut_surj (x : U) : Function.Surjective (cut x) := by
  intro j
  fin_cases j
  · exact ⟨a,rfl⟩
  · exact ⟨b,rfl⟩
  · exact ⟨c,rfl⟩
  · exact ⟨item x,by simp [cut]⟩

private theorem forced (x : U) (t : Taxon U) :
    (cut x t=0 → t=a) ∧ (cut x t=1 → t=b) ∧ (cut x t=3 → t=item x) := by
  classical
  cases t with
  | item y => by_cases h : y=x <;> simp [cut,h]
  | a | b | c => simp [cut]

theorem to_cover (P : Set I) (w : FourWay (present S P)) : Covers S P := by
  intro x
  obtain ⟨l,hit⟩ := w (cut x) (cut_surj x)
  obtain ⟨ta,ma,ca⟩ := hit 0
  obtain ⟨tb,mb,cb⟩ := hit 1
  obtain ⟨tx,mx,cx⟩ := hit 3
  rw [(forced x ta).1 ca] at ma
  rw [(forced x tb).2.1 cb] at mb
  rw [(forced x tx).2.2 cx] at mx
  cases l with
  | omitA => exact (ma rfl).elim
  | omitB => exact (mb rfl).elim
  | anchors => exact mx.elim
  | candidate i => exact ⟨i,ma,mx⟩

theorem equivalence (P : Set I) : FourWay (present S P) ↔ Covers S P :=
  ⟨to_cover S P,of_cover S P⟩

theorem pairwise_initial (x y : Taxon U) : ∃ l, present S ∅ l x ∧ present S ∅ l y := by
  cases x <;> cases y <;> first
    | (use omitA; simp [present]; done)
    | (use omitB; simp [present]; done)
    | (use anchors; simp [present])

theorem budget_iff [DecidableEq I] (cost : I → ℕ) (B : ℕ) :
    (∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ FourWay (present S (P : Set I))) ↔
    ∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ Covers S (P : Set I) := by
  simp only [equivalence]

end Acquisition
