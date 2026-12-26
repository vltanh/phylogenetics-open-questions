module
public import TreeChoice.Choice
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {W L A : Type}

theorem pair_test (d u : W → W → ℝ) (hd : genuine d) (i j : L) (ne : i ≠ j)
    (h : refines (distances (L := L) d) (distances u)) (a b c e : W)
    (same : d a b = d c e) : u a b = u c e := by
  let x := fun k : L => if k = i then a else b
  let y := fun k : L => if k = i then c else e
  have eq : distances d x = distances d y := by
    funext k l
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp only [distances,x,y,hk,hl,↓reduceIte]
    · rw [(hd.2.1 a a).mpr rfl,(hd.2.1 c c).mpr rfl]
    · exact same
    · rw [hd.2.2.1 b a,hd.2.2.1 e c,same]
    · rw [(hd.2.1 b b).mpr rfl,(hd.2.1 e e).mpr rfl]
  simpa [distances,x,y,Ne.symm ne] using congrFun (congrFun (h x y eq) i) j

theorem capacity (base : W → W → ℕ) (k : Sym2 W → ℕ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (d : W → W → ℝ) (hm : genuine d) (i j : L) (ne : i ≠ j)
    (all : ∀ u, genuine u → refines (distances (L := L) d) (distances u))
    (a b c e : W) (ha : a ≠ b) (hc : c ≠ e) (same : d a b = d c e) :
    s(a,b) = s(c,e) := by
  have good := code_metric base k 1 hd zero_lt_one
  exact decode base k 1 inj zero_lt_one le_rfl a b c e ha hc
    (pair_test d _ hm i j ne (all _ good) a b c e same)

theorem universal [Nonempty A] (base : W → W → ℕ) (k : Sym2 W → ℕ)
    (hd : genuine (fun x y => (base x y : ℝ))) (inj : Function.Injective k)
    (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1)
    (d : W → W → ℝ) (hm : genuine d) (r : (L → L → ℝ) → A) :
    ∃ f, f ∘ distances (coded base k δ) = r ∘ distances d := by
  exact emulate _ _ (maximal base k δ hd inj pos small d hm) r

end TreeChoice
