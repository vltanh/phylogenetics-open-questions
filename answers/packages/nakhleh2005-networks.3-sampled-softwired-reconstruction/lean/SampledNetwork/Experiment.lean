module

public import SampledNetwork.Family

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


lemma endpoint (flags : Fin g → Bool) (a b : Tax g)
    (d : (net pos bits).Down (sw flags) ((net pos bits).leaf a) ((net pos bits).leaf b)) :
    a = b := by
  rcases d.cases_head with eq|⟨w,e,_⟩
  · exact (net pos bits).leaf.injective eq
  exact (Nat.ne_of_gt (positive_out e.1) ((tree pos bits).core.leaf_out _)).elim

lemma singleton (flags : Fin g → Bool) (a : Tax g) :
    (net pos bits).desc (sw flags) univ ((net pos bits).leaf a) = {a} := by
  ext b
  rw [mem_desc,mem_singleton]
  exact ⟨fun h => (endpoint pos bits _ _ _ h.2).symm,by rintro rfl; exact ⟨mem_univ _,.refl⟩⟩

lemma local_solid (flags : Fin g → Bool) (x : Node) (i : Fin g)
    (z : x = 5 ∨ x = 6) (a b : Tax g) (ne : a ≠ b)
    (d : (net pos bits).Down (sw flags) v ((net pos bits).leaf a))
    (e : (net pos bits).Down (sw flags) v ((net pos bits).leaf b)) :
    v ≠ .inr (i,x) := by
  obtain ⟨l,c⟩ := (show ∀ t y, y = 5 ∨ y = 6 → ∃ l, slot t l = y by
    decide +kernel) (bits i) x z
  have eq : (net pos bits).leaf (i,l) = .inr (i,x) :=
    congrArg (fun y => Sum.inr (i,y)) c
  intro q
  rw [q,← eq] at d e
  exact ne ((endpoint pos bits _ _ _ d).symm.trans (endpoint pos bits _ _ _ e))

lemma fork_not (flags : Fin g → Bool) (i : Fin g) (a b : Tax g) (ne : a ≠ b)
    (d : (net pos bits).Down (sw flags) v ((net pos bits).leaf a))
    (e : (net pos bits).Down (sw flags) v ((net pos bits).leaf b)) :
    v ≠ .inr (i,3) := by
  intro q
  let N := net pos bits
  have child (l : Tax g) (r : N.Down (sw flags) v (N.leaf l)) :
      N.Down (sw flags) (.inr (i,6)) (N.leaf l) := by
    rw [q] at r
    have hyp := (hybrid pos bits i 3).mpr rfl
    rcases r.cases_head with eq|⟨y,g',m⟩
    · exact ((tree pos bits).core.leaf_solid l (eq ▸ hyp)).elim
    have edge : N.arc (.inr (i,3)) (.inr (i,6)) := ⟨rfl,rfl⟩
    rw [one_ch ((tree pos bits).core.retic_out hyp) g'.1 edge] at m
    exact m
  exact local_solid pos bits flags 6 i (.inr rfl) _ _ ne (child a d) (child b e) rfl

lemma same_side (flags : Fin g → Bool) (i : Fin g) (off : flags i = false)
    (n5 : v ≠ .inr (i,5)) (n6 : v ≠ .inr (i,6)) (n3 : v ≠ .inr (i,3))
    (x : Node) (ok : x = 5 ∨ x = 6) :
    (net pos bits).Down (sw flags) v (.inr (i,x)) ↔
      (net pos bits).Down (sw flags) v (.inr (i,2)) := by
  let N := net pos bits
  have e5 : N.switchArcs (sw flags) (.inr (i,2)) (.inr (i,5)) :=
    ⟨⟨rfl,rfl⟩,fun r => ((show (5:Node) ≠ 3 by decide) ((hybrid pos bits _ _).mp r)).elim⟩
  have e3 : N.switchArcs (sw flags) (.inr (i,2)) (.inr (i,3)) :=
    ⟨⟨rfl,rfl⟩,fun _ => by simp [sw,off]⟩
  have e6 : N.switchArcs (sw flags) (.inr (i,3)) (.inr (i,6)) :=
    ⟨⟨rfl,rfl⟩,fun r => ((show (6:Node) ≠ 3 by decide) ((hybrid pos bits _ _).mp r)).elim⟩
  have h := (tree pos bits).core
  rcases ok with rfl|rfl
  · exact ⟨fun r => (h.down_last e5 r).resolve_left n5,fun r => r.tail e5⟩
  exact ⟨fun r => (h.down_last e3 ((h.down_last e6 r).resolve_left n6)).resolve_left n3,
    fun r => (r.tail e3).tail e6⟩

def observed (flags : Fin g → Bool) := (net pos bits).projectedClusters (sw flags) univ

lemma sub (other flags : Fin g → Bool) (match_on : ∀ i, flags i → bits i = other i) :
    observed pos bits flags ⊆ observed pos other flags := by
  intro C hc
  obtain ⟨⟨a,ha⟩,proper,v,eq⟩ := project_iff.mp hc
  refine project_iff.mpr ⟨⟨a,ha⟩,proper,?_⟩
  by_cases all : ∀ b ∈ C, a = b
  · have e : C = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun b m => (all b m).symm⟩
    rw [e]
    exact ⟨_,singleton pos other _ _⟩
  push Not at all
  obtain ⟨b,hb,ab⟩ := all
  have d := (mem_desc.mp (show a ∈ (net pos bits).desc (sw flags) univ v from eq.symm ▸ ha)).2
  have e := (mem_desc.mp (show b ∈ (net pos bits).desc (sw flags) univ v from eq.symm ▸ hb)).2
  refine ⟨v,?_⟩
  rw [← eq]
  ext ⟨i,l⟩
  simp only [mem_desc,mem_univ,true_and]
  let N := net pos bits
  change N.Down (sw flags) v (.inr (i,slot (other i) l)) ↔
    N.Down (sw flags) v (.inr (i,slot (bits i) l))
  by_cases yes : flags i = true
  · rw [match_on i yes]
  have keep := same_side pos bits flags i (Bool.eq_false_iff.mpr yes)
    (local_solid pos bits flags 5 i (.inl rfl) a b ab d e)
    (local_solid pos bits flags 6 i (.inr rfl) a b ab d e)
    (fork_not pos bits flags i a b ab d e)
  rcases (show ∀ r t x, slot r x = slot t x ∨
      ((slot r x = 5 ∨ slot r x = 6) ∧ (slot t x = 5 ∨ slot t x = 6)) by
      decide +kernel) (other i) (bits i) l with same|⟨u,w⟩
  · rw [same]
  exact (keep _ u).trans (keep _ w).symm

def read (row : Fin g → Option Bool) :=
  observed pos (fun i => (row i).getD false) (fun i => (row i).isSome)

lemma encode (flags : Fin g → Bool) :
    read pos (fun i => if flags i then some (bits i) else none) = observed pos bits flags := by
  unfold read
  have eq : (fun i => (if flags i then some (bits i) else none).isSome) = flags := by
    funext i
    cases e : flags i <;> simp
  rw [eq]
  exact Subset.antisymm (sub pos _ _ _ fun i e => by simp [e])
    (sub pos _ _ _ fun i e => by simp [e])

end Gall

end

end SampledNetwork
