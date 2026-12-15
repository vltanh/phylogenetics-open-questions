module
public import WernQuartets.Basic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset

namespace SupportCount

private lemma right_flip {α : Type} {R : Rule α} (co : Coherent R)
    {a b c d : α} (h : Apart a b c d) (r : R a b c d) : R a b d c := by
  unfold Apart at h
  exact co.swap (by unfold Apart; grind) (co.flip (by unfold Apart; grind)
    (co.swap (by unfold Apart; grind) r))

private lemma same_order {n : ℕ} {R : Rule (Fin n)} (co : Coherent R)
    {a b c d x y z w : Fin n} (h : Apart a b c d) (g : Apart x y z w)
    (ab : a < b) (cd : c < d) (ac : a < c) (xy : x < y) (zw : z < w) (xz : x < z)
    (r : R a b c d) (s : R x y z w)
    (eq : ({a,b,c,d} : Finset (Fin n)) = {x,y,z,w}) :
    a = x ∧ b = y ∧ c = z ∧ d = w := by
  have mem (u : Fin n) (hu : u ∈ ({x,y,z,w} : Finset (Fin n))) :
      u = a ∨ u = b ∨ u = c ∨ u = d := by
    simpa only [← eq,mem_insert,mem_singleton] using hu
  have hx := mem x (by simp)
  have ha : a = x ∨ a = y ∨ a = z ∨ a = w := by
    have hp : a ∈ ({x,y,z,w} : Finset (Fin n)) := by rw [← eq]; simp
    simpa only [mem_insert,mem_singleton] using hp
  have hy := mem y (by simp)
  have hz := mem z (by simp)
  have hw := mem w (by simp)
  have first : a = x := by grind
  have no₁ := co.thin h r
  have no₂ : ¬ R a c d b := fun u => no₁ (right_flip co (by unfold Apart at *; grind) u)
  have no₃ : ¬ R a d b c := co.thin (by unfold Apart at *; grind) (right_flip co h r)
  have no₄ : ¬ R a d c b := fun u => no₃ (right_flip co (by unfold Apart at *; grind) u)
  unfold Apart at h g
  grind

private def leaves {n : ℕ} (q : Quartet n) : Finset (Fin n) := {q 0,q 1,q 2,q 3}

private lemma unique {n : ℕ} (T : Profile n) (co : Coherent (resolve T))
    {q r : Quartet n} (hq : canonical q ∧ q ∈ T) (hr : canonical r ∧ r ∈ T)
    (e : leaves q = leaves r) : q = r := by
  obtain ⟨h0,h1,h2,h3⟩ := same_order co (apart_quartet q) (apart_quartet r)
    hq.1.1 hq.1.2.1 hq.1.2.2 hr.1.1 hr.1.2.1 hr.1.2.2
    ((resolve_mem _ _).mpr hq.2) ((resolve_mem _ _).mpr hr.2) e
  apply Function.Embedding.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma normalize {n : ℕ} (P : Rule (Fin n))
    (base : ∀ a b c d, Apart a b c d → a < b → c < d → a < c → P a b c d)
    (fl : ∀ a b c d, Apart a b c d → P b a c d → P a b c d)
    (sw : ∀ a b c d, Apart a b c d → P c d a b → P a b c d)
    (a b c d : Fin n) (h : Apart a b c d) : P a b c d := by
  have ordered (x y z w : Fin n) (g : Apart x y z w) (xy : x < y) (zw : z < w) :
      P x y z w := by
    rcases lt_or_gt_of_ne g.2.1 with lt|lt
    · exact base x y z w g xy zw lt
    · exact sw x y z w g (base z w x y (by unfold Apart at *; grind) zw xy lt)
  have pair (x y z w : Fin n) (g : Apart x y z w) (zw : z < w) : P x y z w := by
    rcases lt_or_gt_of_ne g.1 with lt|lt
    · exact ordered x y z w g lt zw
    · exact fl x y z w g (ordered y x z w (by unfold Apart at *; grind) lt zw)
  rcases lt_or_gt_of_ne h.1 with first|first
  · exact sw a b c d h (pair c d a b (by unfold Apart at *; grind) first)
  · exact fl a b c d h (sw b a c d (by unfold Apart at *; grind)
      (pair c d b a (by unfold Apart at *; grind) first))

private lemma occurrence {n : ℕ} (T : Profile n) (co : Coherent (resolve T))
    (a b c d : Fin n) (h : Apart a b c d) (e : resolve T a b c d) :
    ∃ q, (canonical q ∧ q ∈ T) ∧ leaves q = {a,b,c,d} := by
  let P : Rule (Fin n) := fun x y z w => resolve T x y z w →
    ∃ q, (canonical q ∧ q ∈ T) ∧ leaves q = {x,y,z,w}
  refine normalize P ?_ ?_ ?_ a b c d h e
  · intro x y z w g xy zw xz yes
    exact ⟨quad x y z w g,⟨⟨xy,zw,xz⟩,(resolve_quad _ g).mp yes⟩,rfl⟩
  · intro x y z w g rec yes
    obtain ⟨q,mem,eq⟩ := rec (co.flip g yes)
    exact ⟨q,mem,eq.trans (insert_comm _ _ _)⟩
  · intro x y z w g rec yes
    obtain ⟨q,mem,eq⟩ := rec (co.swap g yes)
    refine ⟨q,mem,eq.trans ?_⟩
    ext i
    simp only [mem_insert,mem_singleton]
    tauto

private lemma total_card {n : ℕ} (T : Profile n) (co : Coherent (resolve T)) :
    Set.ncard {q | canonical q ∧ q ∈ T} = Nat.choose n 4 := by
  let K := powersetCard 4 (univ : Finset (Fin n))
  have count : (K : Set (Finset (Fin n))).ncard = Nat.choose n 4 := by
    simp [K,card_powersetCard]
  refine Eq.trans (Set.ncard_congr (fun q _ => leaves q) ?_ ?_ ?_) count
  · intro q _
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := apart_quartet q
    exact mem_powersetCard.mpr ⟨subset_univ _,card_eq_four.mpr
      ⟨q 0,q 1,q 2,q 3,ab,ac,ad,bc,bd,cd,rfl⟩⟩
  · intro q r hq hr eq
    exact unique T co hq hr eq
  · intro S hS
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp (mem_powersetCard.mp hS).2
    have h : Apart a b c d := ⟨ab,ac,ad,bc,bd,cd⟩
    rcases co.total h with r|r|r
    · obtain ⟨q,mem,eq⟩ := occurrence T co a b c d h r
      exact ⟨q,mem,eq⟩
    · obtain ⟨q,mem,eq⟩ := occurrence T co a c b d (by unfold Apart; grind) r
      exact ⟨q,mem,eq.trans (congrArg (insert a) (insert_comm c b _))⟩
    · obtain ⟨q,mem,eq⟩ := occurrence T co a d b c (by unfold Apart; grind) r
      refine ⟨q,mem,eq.trans ?_⟩
      ext i
      simp only [mem_insert,mem_singleton]
      tauto

end SupportCount

open SupportCount in
lemma support_bound {n : ℕ} (Q T : Profile n) (co : Coherent (resolve T))
    (fl : ∀ {a b c d}, Apart a b c d → resolve Q a b c d → resolve Q b a c d)
    (sw : ∀ {a b c d}, Apart a b c d → resolve Q a b c d → resolve Q c d a b) :
    quartetSupport Q T ≤ Nat.choose n 4 ∧ (quartetSupport Q T = Nat.choose n 4 ↔ T ⊆ Q) := by
  let A : Set (Quartet n) := {q | canonical q ∧ q ∈ Q ∧ q ∈ T}
  let B : Set (Quartet n) := {q | canonical q ∧ q ∈ T}
  have sub : A ⊆ B := fun _ h => ⟨h.1,h.2.2⟩
  have count : B.ncard = Nat.choose n 4 := total_card T co
  change A.ncard ≤ Nat.choose n 4 ∧ (A.ncard = Nat.choose n 4 ↔ T ⊆ Q)
  rw [← count]
  refine ⟨Set.ncard_le_ncard sub,?_,?_⟩
  · intro score
    have back : B ⊆ A := (Set.eq_of_subset_of_ncard_le sub score.ge).symm.subset
    intro q hq
    apply (resolve_mem Q q).mp
    let P : Rule (Fin n) := fun a b c d => resolve T a b c d → resolve Q a b c d
    refine normalize P ?_ ?_ ?_ (q 0) (q 1) (q 2) (q 3) (apart_quartet q)
      ((resolve_mem _ _).mpr hq)
    · intro a b c d h ab cd ac known
      exact (resolve_quad Q h).mpr (back (show quad a b c d h ∈ B from
        ⟨⟨ab,cd,ac⟩,(resolve_quad T h).mp known⟩)).2.1
    · intro a b c d h rec known
      exact fl (by unfold Apart at *; grind) (rec (co.flip h known))
    · intro a b c d h rec known
      exact sw (by unfold Apart at *; grind) (rec (co.swap h known))
  · intro inc
    have eq : A = B := Set.Subset.antisymm sub (fun _ h => ⟨h.1,inc h.2,h.2⟩)
    exact congrArg Set.ncard eq

end WernQuartets
