module

public import JointGall.Model

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

lemma chain_nonneg {X : Type*} [DecidableEq X]
    {f : X → Finset X → ℝ} (h : ∀ a S, 0 ≤ f a S) (l : List X) :
    0 ≤ chainValue f l := by
  induction l with
  | nil => simp [chainValue]
  | cons a l ih => exact mul_nonneg (h a _) ih

theorem arm_optimal_exists {X : Type*} [DecidableEq X]
    (f : X → Finset X → ℝ) :
    ∃ A : Finset X → ℝ, ∀ S, optimal f S (A S) := by
  suffices h : ∀ S, ∃ v, optimal f S v from Classical.axiomOfChoice h
  intro S
  let orders := S.toList.permutations.toFinset
  obtain ⟨l,hl,hmax⟩ := exists_max_image orders (chainValue f)
    ⟨S.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr (.refl _))⟩
  have perm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  refine ⟨_, ⟨l, ⟨S.nodup_toList.perm perm.symm, ?_⟩, rfl⟩, ?_⟩
  · ext a
    simpa using perm.mem_iff (a := a)
  · rintro k ⟨nd, eq⟩
    apply hmax
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply (List.perm_ext_iff_of_nodup nd S.nodup_toList).mpr
    intro a
    simp [← eq]

theorem first_exit_recurrence {X : Type*} [DecidableEq X]
    (factor : X → Finset X → ℝ) (best : Finset X → ℝ)
    (nonnegative : ∀ a S, 0 ≤ factor a S)
    (opt : ∀ S, optimal factor S (best S))
    (S : Finset X) (nonempty : S.Nonempty) :
    (∀ a ∈ S, factor a (S.erase a) * best (S.erase a) ≤ best S) ∧
      ∃ a ∈ S, best S = factor a (S.erase a) * best (S.erase a) := by
  have step : ∀ a ∈ S, factor a (S.erase a) * best (S.erase a) ≤ best S := by
    intro a ha
    obtain ⟨l, ⟨nd, eq⟩, value⟩ := (opt (S.erase a)).1
    have fresh : a ∉ l := fun h => notMem_erase a S (eq ▸ List.mem_toFinset.mpr h)
    have ok : realizes S (a :: l) :=
      ⟨List.nodup_cons.mpr ⟨fresh, nd⟩, by rw [List.toFinset_cons, eq, insert_erase ha]⟩
    simpa only [chainValue, eq, value] using (opt S).2 _ ok
  refine ⟨step, ?_⟩
  obtain ⟨l, ⟨nd, eq⟩, value⟩ := (opt S).1
  cases l with
  | nil =>
    obtain ⟨a,ha⟩ := nonempty
    simp [← eq] at ha
  | cons a l =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at eq
    have ha : a ∈ S := eq ▸ mem_insert_self _ _
    have erase : S.erase a = l.toFinset := by
      rw [← eq, erase_insert (by simpa using fresh)]
    refine ⟨a, ha, le_antisymm ?_ (step a ha)⟩
    rw [← value, chainValue, ← erase]
    exact mul_le_mul_of_nonneg_left ((opt _).2 _ ⟨tail, erase.symm⟩) (nonnegative _ _)

theorem complementary_arm_optimum {X : Type*} [DecidableEq X]
    (f₀ f₁ : X → Finset X → ℝ) (A₀ A₁ cross : Finset X → ℝ)
    (positive₀ : ∀ a S, 0 ≤ f₀ a S) (positive₁ : ∀ a S, 0 ≤ f₁ a S)
    (positiveCross : ∀ S, 0 ≤ cross S)
    (opt₀ : ∀ S, optimal f₀ S (A₀ S)) (opt₁ : ∀ S, optimal f₁ S (A₁ S))
    (all split : Finset X) (_contained : split ⊆ all)
    (optSplit : ∀ S ⊆ all, cross S * A₀ S * A₁ (all \ S) ≤
      cross split * A₀ split * A₁ (all \ split)) :
    ∃ left right : List X, realizes split left ∧ realizes (all \ split) right ∧
      cross split * chainValue f₀ left * chainValue f₁ right =
        cross split * A₀ split * A₁ (all \ split) ∧
      ∀ S ⊆ all, ∀ l r, realizes S l → realizes (all \ S) r →
        cross S * chainValue f₀ l * chainValue f₁ r ≤
          cross split * chainValue f₀ left * chainValue f₁ right := by
  obtain ⟨l,hl,vl⟩ := (opt₀ split).1
  obtain ⟨r,hr,vr⟩ := (opt₁ (all \ split)).1
  refine ⟨l,r,hl,hr, by rw [vl,vr], ?_⟩
  intro S hs x y hx hy
  rw [vl,vr]
  refine le_trans ?_ (optSplit S hs)
  have px := chain_nonneg positive₀ x
  have py := chain_nonneg positive₁ y
  have ux := (opt₀ S).2 x hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left ux (positiveCross S))
    ((opt₁ _).2 _ hy) py (mul_nonneg (positiveCross S) (px.trans ux))

theorem gall_optimum {X : Type*} [DecidableEq X]
    (f₀ f₁ : X → Finset X → ℝ) (cross : Finset X → ℝ)
    (positive₀ : ∀ a S, 0 ≤ f₀ a S) (positive₁ : ∀ a S, 0 ≤ f₁ a S)
    (positiveCross : ∀ S, 0 ≤ cross S) (all : Finset X) :
    ∃ split ⊆ all, ∃ l r, realizes split l ∧ realizes (all \ split) r ∧
      ∀ S ⊆ all, ∀ x y, realizes S x → realizes (all \ S) y →
        cross S * chainValue f₀ x * chainValue f₁ y ≤
          cross split * chainValue f₀ l * chainValue f₁ r := by
  obtain ⟨A₀,h₀⟩ := arm_optimal_exists f₀
  obtain ⟨A₁,h₁⟩ := arm_optimal_exists f₁
  obtain ⟨s,hs,top⟩ := exists_max_image all.powerset
    (fun S => cross S * A₀ S * A₁ (all \ S)) ⟨all, mem_powerset.mpr Subset.rfl⟩
  obtain ⟨l,r,hl,hr,_,best⟩ := complementary_arm_optimum f₀ f₁ A₀ A₁ cross
    positive₀ positive₁ positiveCross h₀ h₁ all s (mem_powerset.mp hs)
    (fun S sub => top S (mem_powerset.mpr sub))
  exact ⟨s,mem_powerset.mp hs,l,r,hl,hr,best⟩

end JointGallProof
