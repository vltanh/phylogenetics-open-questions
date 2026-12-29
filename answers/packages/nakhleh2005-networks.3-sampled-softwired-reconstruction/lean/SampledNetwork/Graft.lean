module

public import SampledNetwork.Gall

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section


namespace Gall
open Network
variable {g : ℕ} {bits : Fin g → Bool} {u v w : Fin (g-1) ⊕ Fin g × Fin 7} {j : Fin g}

variable (pos : 0 < g) (bits : Fin g → Bool)


lemma root_base :
    (∃ k, root pos = .inl k) ∨ ∃ i, root pos = .inr (i,0) := by
  unfold root
  split
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

lemma base_not (h : (∃ k, u = .inl k) ∨ ∃ i, u = .inr (i,0)) :
    ¬(net pos bits).retic u := by
  unfold Network.retic
  rcases base_degrees (bits := bits) pos h with ⟨_,e⟩|⟨_,e⟩ <;> omega

lemma base_out (h : (∃ k, u = .inl k) ∨ ∃ i, u = .inr (i,0)) :
    (net pos bits).outdegree u = 2 := by
  rcases h with ⟨k,rfl⟩|⟨i,rfl⟩
  · exact joints pos k
  rw [outer]
  exact (small _).1.2.2.1

lemma hybrid (i : Fin g) (x : Node) :
    (net pos bits).retic (.inr (i,x)) ↔ x = 3 := by
  by_cases eq : x = 0
  · subst x
    exact iff_of_false (base_not pos bits (.inr ⟨i,rfl⟩)) (by decide)
  rw [Network.retic,inner pos i eq]
  exact (show ∀ b z, (localTable b).input z = 2 ↔ z = 3 by decide +kernel) _ _

lemma hybrids (v : Vtx g) :
    (net pos bits).retic v ↔ ∃ i, v = .inr (i,3) := by
  rcases v with k|⟨i,x⟩
  · exact iff_of_false (base_not pos bits (.inl ⟨k,rfl⟩)) (by simp)
  simp [hybrid]

lemma legal (flags : Fin g → Bool) : (net pos bits).legalSwitch (sw flags) := by
  intro v r
  obtain ⟨i,rfl⟩ := (hybrids pos bits v).mp r
  exact ⟨rfl,by cases e : flags i <;> simp [children]⟩

lemma degree (v : Vtx g) (ne : v ≠ root pos) :
    ((net pos bits).indegree v = 1 ∧ ((net pos bits).outdegree v = 2 ∨
      (net pos bits).outdegree v = 0)) ∨
    ((net pos bits).indegree v = 2 ∧ (net pos bits).outdegree v = 1) := by
  by_cases base : (∃ k, v = .inl k) ∨ ∃ i, v = .inr (i,0)
  · exact .inl ⟨((base_degrees pos base).resolve_left (fun e => ne e.1)).2,
      .inl (base_out pos bits base)⟩
  rcases v with k|⟨i,x⟩
  · exact (base (.inl ⟨_,rfl⟩)).elim
  have neq : x ≠ 0 := fun e => base (.inr ⟨i,e ▸ rfl⟩)
  rw [inner _ _ neq,outer]
  exact (show ∀ b z, z ≠ 0 →
    (((localTable b).input z = 1 ∧ ((localTable b).output z = 2 ∨ (localTable b).output z = 0)) ∨
      ((localTable b).input z = 2 ∧ (localTable b).output z = 1)) by decide +kernel) _ _ neq

lemma rooted (v : Vtx g) : (net pos bits).Above (root pos) v := by
  induction v using (measure (@rank g)).wf.induction with
  | h v ih =>
    by_cases eq : v = root pos
    · exact eq.symm ▸ ReflTransGen.refl
    have one : 0 < (net pos bits).indegree v := by
      rcases degree pos bits v eq with ⟨e,_⟩|⟨e,_⟩ <;> omega
    obtain ⟨u,mem⟩ := card_pos.mp (show 0 < ((net pos bits).pa v).card from one)
    have a := mem_pa.mp mem
    exact (ih _ (forward a)).tail a

lemma tree : (net pos bits).binaryTreeChild := by
  have root_degrees := ((base_degrees (bits := bits) pos (root_base pos)).resolve_right
    (fun e => e.1 rfl)).2
  refine ⟨?_,fun _ => reach_iff.mpr (rooted pos bits _),root_degrees,
    base_out pos bits (root_base pos),?_,?_,?_,?_⟩
  · have strict {u v} (e : TransGen (net pos bits).arc u v) : rank u < rank v := by
      induction e with
      | single b => exact forward b
      | tail _ b ih => exact ih.trans (forward b)
    exact fun _ e => lt_irrefl _ (strict e)
  · rintro (k|⟨i,x⟩)
    · rw [joints]; simp [net,tip]
    rw [outer,(small (bits i)).1.2.2.2.1]
    constructor
    · rintro ⟨j,e⟩
      exact ⟨(i,j),congrArg (fun y => Sum.inr (i,y)) e⟩
    rintro ⟨⟨l,j⟩,e⟩
    obtain ⟨rfl,t⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨j,t⟩
  · rintro ⟨i,l⟩
    change (net pos bits).indegree (.inr (i,slot (bits i) l)) = 1
    rw [inner pos i ((show ∀ b z, slot b z ≠ 0 by decide +kernel) _ _)]
    exact (small _).1.2.2.2.2.1 l
  · intro v ne p
    rcases degree pos bits v ne with ⟨e,a⟩|a
    · exact .inl ⟨e,a.resolve_right (Nat.ne_of_gt p)⟩
    exact .inr a
  rintro (k|⟨i,x⟩) p
  · let i : Fin g := ⟨k.val,by omega⟩
    have a : arc (.inl k) (.inr (i,0)) := ⟨rfl,.inl rfl⟩
    refine ⟨.inr (i,0),a,((base_degrees pos (.inr ⟨i,rfl⟩)).resolve_left ?_).2⟩
    intro e
    have no := ((stem pos (root_base pos)).resolve_right (fun t => t.1 rfl)).2
    exact no _ (e.1 ▸ a)
  rw [outer] at p
  obtain ⟨z,a,e⟩ := (small _).2 _ p
  have nz : z ≠ 0 := by rintro rfl; exact Nat.not_lt_zero _ ((small _).1.1 _ _ a)
  exact ⟨.inr (i,z),⟨rfl,a⟩,(inner pos i nz).trans e⟩

lemma temporal : (net pos bits).temporal age := by
  rintro (k|⟨i,x⟩) (l|⟨j,y⟩) a
  · have no := base_not pos bits (.inl ⟨l,rfl⟩)
    change l.val = k.val + 1 at a
    unfold retic at no
    simp [age,no,a]
  · have eq : y = 0 := a.1
    subst y
    have no := base_not pos bits (.inr ⟨j,rfl⟩)
    unfold retic at no
    rw [ite_eq_right no]
    change k.val < g + _
    omega
  · exact False.elim a
  obtain ⟨rfl,d⟩ := a
  have ne : y ≠ 0 := by rintro rfl; exact Nat.not_lt_zero _ ((small false).1.1 _ _ d)
  rw [inner pos i ne]
  have c := (small (bits i)).1.2.2.2.2.2.2.2 _ _ d
  change if _ then g + time x = g + time y else g + time x < g + time y
  split at c
  · next e => rw [ite_eq_left e]; exact congrArg (g + ·) c
  next e => rw [ite_eq_right e]; exact Nat.add_lt_add_left c _

end Gall

end

end SampledNetwork
