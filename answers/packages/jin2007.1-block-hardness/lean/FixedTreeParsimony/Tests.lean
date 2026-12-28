module

public import FixedTreeParsimony.Decode

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {n i : ℕ} {D : Mask} {σ : Colour} {f : Site} {b p : Bool} {e : ℕ × ℕ}

theorem no_loss {e : Edge} (σ : Colour) (h : mass D e = 0) :
    debit D σ e = diff (σ e.1) (σ e.2) := by
  unfold debit
  unfold mass at h
  cases hh : D e <;> simp [hh] at h ⊢

theorem diff_zero {x y} : diff x y = 0 ↔ x = y := by simp [diff]

theorem opposites (u v a : Bool) :
    1 ≤ diff u v + diff u a + diff v (!a) := by cases u <;> cases v <;> cases a <;> decide

theorem surcharge (u v : Bool) :
    1 ≤ diff v true + diff v false ∧ (diff u true = 0 → u = true) := by
  cases u <;> cases v <;> decide

theorem guard_cost (hi : i < n) (hm : Selected (mass D ∘ shift n i) (f i))
    (hs : Match (base n) (test e p) σ) (b : Bool) :
    1 ≤ rowEdges (debit D σ ∘ shift n i) b ∧
    (rowEdges (debit D σ ∘ shift n i) b = 1 →
      σ (block n i [false]) = σ (block n i (start b)) ∧
      (designated e p i b = true → b ≠ f i → σ (block n i (start b)) = true)) := by
  obtain ⟨hc,ht,ho,hg,hx⟩ := hm.2.2 b
  obtain ⟨h1,h2,h3⟩ := sample hs hi b
  simp [test] at h1 h2 h3
  have hco := no_loss σ (show mass D (shift n i (connector b)) = 0 from hc)
  have htw := no_loss σ (show mass D (shift n i (twig b)) = 0 from ht)
  have hout := no_loss σ (show mass D (shift n i (outer b)) = 0 from ho)
  have hgu := no_loss σ (show mass D (shift n i (guard b)) = 0 from hg)
  rw [row_price]
  simp only [Function.comp_apply,hco,htw,hout,hgu]
  simp only [connector,twig,outer,guard,shift,h2,h3]
  have hl := opposites (σ (block n i (start b))) (σ (block n i (joint b))) (designated e p i b)
  refine ⟨by omega,?_⟩
  intro h
  refine ⟨diff_zero.mp (by omega),?_⟩
  intro hd hn
  rw [ite_eq_right hn] at hx
  have hma := no_loss σ (show mass D (shift n i (core b)) = 0 from hx)
  simp only [core,shift,h1] at hma h
  rw [hd, Bool.not_true] at h
  have h' := surcharge (σ (block n i (start b))) (σ (block n i (joint b)))
  exact h'.2 (by omega)

theorem row_floor (hi : i < n) (hm : Selected (mass D ∘ shift n i) (f i))
    (hs : Match (base n) (test e p) σ) :
    2 ≤ localSum n i (debit D σ) ∧
    (localSum n i (debit D σ) = 2 →
      σ (block n i []) = σ (block n i [true]) ∧
      ∀ b, designated e p i b = true → b ≠ f i → σ (block n i []) = true) := by
  obtain ⟨h1,h2⟩ := guard_cost hi hm hs false
  obtain ⟨h3,h4⟩ := guard_cost hi hm hs true
  let C := debit D σ ∘ shift n i
  have x (b) : C (stem b) = diff (σ (block n i [])) (σ (block n i [b])) := by
    apply no_loss
    cases b
    · exact hm.1
    · exact hm.2.1
  change 2 ≤ rowSum C ∧ (rowSum C = 2 → _)
  have h1' : 1 ≤ rowEdges C false := h1
  have h3' : 1 ≤ rowEdges C true := h3
  unfold rowSum
  refine ⟨by omega,?_⟩
  intro h
  have hstem (b) : σ (block n i []) = σ (block n i [b]) := by
    rw [←diff_zero,←x b]
    cases b <;> omega
  have hh : rowEdges C false = 1 := by omega
  have ht : rowEdges C true = 1 := by omega
  refine ⟨hstem true,?_⟩
  rintro (_|_) hd hn
  · exact (hstem false).trans ((h2 hh).1.trans ((h2 hh).2 hd hn))
  · exact (hstem false).trans ((h4 ht).1.trans ((h4 ht).2 hd hn))

theorem carry (hi : i < n) :
    block n i [true] = List.replicate (n-i) true := by
  rw [block,show [true] = List.replicate 1 true by rfl,List.replicate_append_replicate]
  congr
  omega

theorem anchor_path (hi : i < n)
    (hm : ∀ j < n, σ (block n j []) = σ (block n j [true]))
    (ha : σ (List.replicate n true) = false) : σ (block n i []) = false := by
  induction i with
  | zero => rw [hm _ hi,carry hi,Nat.sub_zero,ha]
  | succ i ih =>
    rw [hm _ hi,carry hi]
    simpa [block] using ih (by omega)

def accepts (f : Site) (e : ℕ × ℕ) (p : Bool) : Bool :=
  decide (f e.1 = p ∧ f e.2 = !p)
def extra (f : Site) (e : ℕ × ℕ) (p : Bool) := if accepts f e p then 0 else 1

theorem test_floor (h1 : e.1 < n) (h2 : e.2 < n)
    (hm : ∀ i < n, Selected (mass D ∘ shift n i) (f i))
    (hs : Match (base n) (test e p) σ) :
    2*n + extra f e p ≤ count (base n) (debit D σ) := by
  let w := fun i => localSum n i (debit D σ)
  have hh : ∀ i < n, 2 ≤ w i := fun _ hi => (row_floor hi (hm _ hi) hs).1
  rw [score_total]
  have hmin : 2*n ≤ ∑ i ∈ range n, w i := by
    simpa [Nat.mul_comm] using sum_le_sum (s := range n) (f := fun _ => 2) (g := w)
      (fun _ hi => hh _ (mem_range.mp hi))
  change _ ≤ ∑ i ∈ range n, w i
  by_cases hh' : ∑ i ∈ range n, w i ≤ n*2
  · have ht := tight hh hh'
    have hc (i) (hi : i < n) := (row_floor hi (hm i hi) hs).2 (ht i hi)
    have ha : σ (List.replicate n true) = false := by simpa [test] using sample_zero hs
    have ho (i) (hi : i < n) (b) (hd : designated e p i b = true) : f i = b := by
      by_contra he
      have hl := (hc _ hi).2 b hd (Ne.symm he)
      rw [anchor_path hi (fun j hj => (hc j hj).1) ha] at hl
      contradiction
    have h := ho _ h1 p (by simp [designated])
    have h' := ho _ h2 (!p) (by simp [designated])
    simpa [extra,accepts,h,h'] using hmin
  · unfold extra
    split <;> omega

theorem opposing (f : Site) (e : ℕ × ℕ) :
    extra f e false + extra f e true + diff (f e.1) (f e.2) = 2 := by
  unfold extra accepts diff
  cases f e.1 <;> cases f e.2 <;> decide

end Cut

end
end FixedTreeParsimony
