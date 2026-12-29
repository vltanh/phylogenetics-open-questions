module

public import FixedTreeParsimony.Codes

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

def core (b : Bool) : Edge := (joint b,mainTip b)
def guard (b : Bool) : Edge := (joint b,innerTip b)
def outer (b : Bool) : Edge := (start b,outerTip b)
def twig (b : Bool) : Edge := (start b,joint b)
def connector (b : Bool) : Edge := ([false],start b)

theorem row_price (w : Cost) (b : Bool) :
    rowEdges w b = w (connector b) + w (twig b) + w (outer b) + w (core b) + w (guard b) := rfl

theorem one (D : Mask) (σ : Colour) (e : Edge) :
    diff (σ e.1) (σ e.2) ≤ debit D σ e + mass D e := by
  unfold debit mass diff
  cases D e <;> simp
  split <;> decide

variable {n i : ℕ} {D : Mask} {σ : Colour} {b : Bool}

def innerBound (M C : Cost) (b : Bool) : Prop :=
  1 ≤ C (core b) + C (guard b) + M (core b) + M (guard b)
def outerBound (M C : Cost) (b : Bool) : Prop :=
  1 ≤ C (core b) + C (twig b) + C (outer b) + M (core b) + M (twig b) + M (outer b)
def Separated (M C : Cost) : Prop := ∀ b, innerBound M C b ∧ outerBound M C b

theorem force_bounds (D : Mask) (hi : i < n) (h : Match (base n) (force i) σ) :
    Separated (mass D ∘ shift n i) (debit D σ ∘ shift n i) := by
  intro b
  obtain ⟨hx,hg,hh⟩ := sample h hi b
  simp [force] at hx hg hh
  let v := block n i
  have hm := one D σ (shift n i (core b))
  have hl := one D σ (shift n i (guard b))
  have hj := one D σ (shift n i (twig b))
  have hr := one D σ (shift n i (outer b))
  have h1 : 1 ≤ diff (σ (v (joint b))) (σ (v (mainTip b))) +
      diff (σ (v (joint b))) (σ (v (innerTip b))) := by
    simp [diff,v,hx,hg]
    split <;> simp_all
  have h2 : 1 ≤ diff (σ (v (joint b))) (σ (v (mainTip b))) +
      diff (σ (v (start b))) (σ (v (joint b))) +
      diff (σ (v (start b))) (σ (v (outerTip b))) := by
    unfold v
    rw [hx,hh]
    cases σ (block n i (joint b)) <;> cases σ (block n i (start b)) <;> decide
  simp only [innerBound,outerBound,Function.comp_apply,v,core,guard,outer,twig,shift] at *
  omega

theorem must_hit {M C : Cost} (hs : Separated M C) (hc : rowSum C ≤ 1) :
    1 ≤ rowSum M ∧ (rowSum M = 1 → 1 ≤ M (core false) + M (core true)) := by
  obtain ⟨h1,h2⟩ := hs false
  obtain ⟨h3,h4⟩ := hs true
  simp only [innerBound,outerBound,rowSum,row_price] at *
  omega

def Selected (M : Cost) (p : Bool) : Prop :=
  M (stem false) = 0 ∧ M (stem true) = 0 ∧ ∀ b,
    M (connector b) = 0 ∧ M (twig b) = 0 ∧ M (outer b) = 0 ∧
    M (guard b) = 0 ∧ M (core b) = if b = p then 1 else 0

theorem unique_hit {M : Cost} (h : 1 ≤ M (core false) + M (core true)) (hs : rowSum M = 1) :
    ∃ p, Selected M p := by
  simp only [rowSum,row_price] at hs
  by_cases hx : M (core false) = 0
  · refine ⟨true,?_,?_,?_⟩
    · omega
    · omega
    · intro b
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  · refine ⟨false,?_,?_,?_⟩
    · omega
    · omega
    · intro b
      cases b <;> simp only [Bool.true_eq_false,↓reduceIte] <;> omega

theorem tight {w : ℕ → ℕ} {c : ℕ} (h : ∀ i < n, c ≤ w i) (hu : (∑ i ∈ range n, w i) ≤ n*c) :
    ∀ i < n, w i = c := by
  have hle : ∀ i ∈ range n, c ≤ w i := fun _ hi => h _ (mem_range.mp hi)
  have eq := (sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (sum_le_sum hle) (by simpa using hu))
  exact fun _ hi => (eq _ (mem_range.mpr hi)).symm

theorem decode (hm : count (base n) (mass D) ≤ n)
    (h : ∀ i < n, ∃ σ, Match (base n) (force i) σ ∧ count (base n) (debit D σ) ≤ 1) :
    ∃ f : Site, ∀ i < n, Selected (mass D ∘ shift n i) (f i) := by
  have hit (i : ℕ) (hi : i < n) :
      1 ≤ localSum n i (mass D) ∧
      (localSum n i (mass D) = 1 → 1 ≤ (mass D ∘ shift n i) (core false) +
        (mass D ∘ shift n i) (core true)) := by
    obtain ⟨σ,hσ,hc⟩ := h i hi
    exact must_hit (force_bounds D hi hσ) ((local_le _ hi).trans hc)
  have he := tight (w := fun i => localSum n i (mass D)) (fun _ hi => (hit _ hi).1)
    (by simpa [score_total] using hm)
  have pick (i : ℕ) : ∃ p, i < n → Selected (mass D ∘ shift n i) p := by
    by_cases hi : i < n
    · obtain ⟨p,hp⟩ := unique_hit ((hit _ hi).2 (he _ hi)) (he _ hi)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨false,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice pick

end Cut

end
end FixedTreeParsimony
