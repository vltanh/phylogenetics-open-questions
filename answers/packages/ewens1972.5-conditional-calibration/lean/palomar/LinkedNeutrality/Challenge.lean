module
public import LinkedNeutrality.Defs
public import LinkedNeutrality.Models
public import LinkedNeutrality.Tilt
public section

namespace LinkedNeutralityChallenge
open LinkedNeutrality Finset Filter Topology
open scoped Classical

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem laws (p : X → ℝ) (D : X → Prop) (nn : ∀ x, 0 ≤ p x)
    (pos : 0 < total (selected p D)) : prob (cond p D) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem conditional_score (p f : X → ℝ) (D : X → Prop) :
    mean (cond p D) f = mean (selected p D) f / total (selected p D) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem sum_push (p : X → ℝ) (s : X → Y) (f : Y → ℝ) :
    mean (push p s) f = mean p (f ∘ s) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem push_law (p : X → ℝ) (s : X → Y) (hp : prob p) : prob (push p s) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
omit [Fintype Y] in
theorem push_select (p : X → ℝ) (s : X → Y) (D : Y → Prop) :
    push (selected p (D ∘ s)) s = selected (push p s) D := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem mix_valid (P : I → X → ℝ) (w : I → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : ∀ i, 0 ≤ w i) (level : valid P f α) :
    mean (combine w P) f ≤ α * total (combine w P) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem remove_common (p : X → ℝ) (c : ℝ) (hc : 0 < c) :
    normalized (fun x => c * p x) = normalized p := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem iid_law (p : X → ℝ) (hp : prob p) (n : ℕ) :
    prob (fun x : Fin n → X => ∏ j, p (x j)) := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem mixture_law (w : I → ℝ) (P : I → X → ℝ) (hw : prob w) (hp : ∀ i, prob (P i)) :
    prob (combine w P) := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem forward (w : I → ℝ) (P : I → X → ℝ) (f : X → ℝ) :
    mean (combine w P) f = mean w (fun i => mean (P i) f) := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem weighted_tail (w : I → ℝ) (P : I → X → ℝ) (D : X → Prop) (f : X → ℝ) :
    mean (cond (combine w P) D) f =
      mean w (fun i => mean (selected (P i) D) f) /
      mean w (fun i => total (selected (P i) D)) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem conservative (p t : X → ℝ) (nn : ∀ x, 0 ≤ p x)
    (α : ℝ) (lo : 0 ≤ α) :
    mean p (indicator (fun x => tail p t x ≤ α)) ≤ α := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem rank_count (t : I → ℝ) (k : ℕ) :
    (univ.filter (fun i => LinkedNeutrality.rank t i ≤ k)).card ≤ k := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem monte_carlo (p : X → ℝ) (hp : prob p) (t : X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ j, mean p (indicator (fun x => LinkedNeutrality.rank (t x) j ≤ k)) =
      mean p (indicator (fun x => LinkedNeutrality.rank (t x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (indicator (fun x => LinkedNeutrality.rank (t x) i ≤ k))
      ≤ k := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem transform (B a : ℝ) (hb : 1 ≤ B) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    oddsMap B a - a ≤ (B-1)/(B+1) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem tight (B : ℝ) (hb : 1 ≤ B) :
    oddsMap B (1/(B+1)) - 1/(B+1) = (B-1)/(B+1) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem invert (B α : ℝ) (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    allowance B α ∈ Set.Icc (0:ℝ) α ∧ oddsMap B (allowance B α) = α := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem odds (p q f : X → ℝ) (B a : ℝ) (hb : 1 ≤ B) (hf : rule f)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (cmp : factorBound p q B)
    (level : mean p f ≤ a * total p) :
    mean q f ≤ oddsMap B a * total q := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype I]
omit [Fintype X] in
theorem rate_paths (c : X → ℝ) (p q : X → I → ℝ) (η δ : ℝ) (he : 0 < η) (hd : 0 ≤ δ)
    (hc : ∀ x, 0 ≤ c x) (lo : ∀ x i, η ≤ p x i ∧ η ≤ q x i)
    (near : ∀ x i, |p x i - q x i| ≤ δ) :
    factorBound (fun x => rateWeight (c x) (p x)) (fun x => rateWeight (c x) (q x))
      ((1+δ/η)^Fintype.card I) := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype I]
theorem factor_push (p q : X → ℝ) (s : X → Y) (B : ℝ) (h : factorBound p q B) :
    factorBound (push p s) (push q s) B := by
  sorry
end

section
variable {X Y I : Type} [Fintype X] [Fintype I]
omit [Fintype X] in
theorem factor_select (p q : X → ℝ) (D : X → Prop) (B : ℝ) (h : factorBound p q B) :
    factorBound (selected p D) (selected q D) B := by
  sorry
end

section
variable {X I J : Type} [Fintype X]
theorem optimum (P : I → X → ℝ) (a : X → ℝ) (α : ℝ) (ha : 0 ≤ α)
    (nn : ∀ i x, 0 ≤ P i x) :
    ∃ f, valid P f α ∧ ∀ g, valid P g α → mean a g ≤ mean a f := by
  sorry
end

section
variable {X I J : Type} [Fintype X]
theorem corrected (P : I → X → ℝ) (G : J → X → ℝ) (B α : ℝ)
    (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (cover : ∀ i, ∃ j, factorBound (G j) (P i) B)
    (f : X → ℝ) (hf : valid G f (allowance B α)) : valid P f α := by
  sorry
end

section
variable {X I J : Type} [Fintype X]
theorem power_guarantee (P : I → X → ℝ) (G : J → X → ℝ) (a : X → ℝ) (B α : ℝ)
    (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (cover : ∀ i, ∃ j, factorBound (G j) (P i) B) (subset : ∀ j, ∃ i, G j = P i)
    (f : X → ℝ) (hf : valid G f (allowance B α))
    (opt : ∀ g, valid G g (allowance B α) → mean a g ≤ mean a f) :
    valid P f α ∧ ∀ g, valid P g α → mean a g / (α+B^2*(1-α)) ≤ mean a f := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]
theorem complete_counts (m : X → I → ℕ) (n : ℕ) (c f : X → ℝ) (α : ℝ) (l h : I → ℝ)
    (inj : Function.Injective m) (degree : ∀ x, ∑ i, m x i = n)
    (hc : ∀ x, 0 < c x) (box : ∀ i, 0 ≤ l i ∧ l i < h i)
    (exactSize : ∀ z : I → ℝ, (∀ i, z i ∈ Set.Ioo (l i) (h i)) →
      mean (countsLaw m c (normalized z)) f = α * total (countsLaw m c (normalized z))) :
    ∀ x, f x = α := by
  sorry
end

section
theorem recombine (s t d r : ℝ) (i j : Bool) :
    (1-r)*cell s t d i j + r*cell s t 0 i j = cell s t ((1-r)*d) i j := by
  sorry
end

section
theorem mutate (s t d r u : ℝ) (i j : Bool) :
    (∑ a : Bool, ∑ b : Bool, cell s t ((1-r)*d) a b * replaceBit u a i * replaceBit u b j)
      = linked s t d u r i j := by
  sorry
end

section
theorem diagonal (f u r : ℝ) :
    linked f f (f*(1-f)) u r true true = sameBits f u r ∧
    linked f f (f*(1-f)) u r true false = offBits f u r ∧
    linked f f (f*(1-f)) u r false true = offBits f u r ∧
    linked f f (f*(1-f)) u r false false = sameBits (1-f) u r := by
  sorry
end

section
theorem recover (p : Bool × Bool → ℝ) (hp : total p = 1) (u r : ℝ) (hu : u < 1/2) (hr : r < 1) :
    let s := p (true,true) + p (true,false)
    let t := p (true,true) + p (false,true)
    let d := p (true,true) - s*t
    ∀ i j, linked ((s-u)/(1-2*u)) ((t-u)/(1-2*u)) (d/((1-r)*(1-2*u)^2)) u r i j
      = p (i,j) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem linked_complete (m : X → Bool × Bool → ℕ) (n : ℕ) (c f : X → ℝ) (α u r : ℝ)
    (hu : u < 1/2) (hr : r < 1) (inj : Function.Injective m)
    (degree : ∀ x, ∑ i, m x i = n) (hc : ∀ x, 0 < c x)
    (exactSize : ∀ s t d : ℝ, (∀ i j, 0 < cell s t d i j) →
      let p := fun i : Bool × Bool => linked s t d u r i.1 i.2
      mean (countsLaw m c p) f = α * total (countsLaw m c p)) :
    ∀ x, f x = α := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem inward (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n i j : ℕ)
    (ij : i ≤ j) (limit : 2*j ≤ n) : tilt p q n j ≤ tilt p q n i := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem center (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ)
    (j : X → ℕ) (bound : ∀ x, 2*j x ≤ n)
    (c f : X → ℝ) (nn : ∀ x, 0 ≤ c x)
    (mono : ∀ x y, j x ≤ j y → f x ≤ f y) :
    mean (fun x => c x * tilt p q n (j x)) f * total c ≤
      mean c f * total (fun x => c x * tilt p q n (j x)) := by
  sorry
end

section
theorem ewens_balance : ((1:ℝ)/4)/(1/3 + 1/4 + 1/3) = 3/11 := by
  sorry
end

section
theorem balance_bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    endPair p q ≤ (3/7) * both p q := by
  sorry
end

section
theorem balance_sharp : endPair (1/2) (1/2) / both (1/2) (1/2) = 3/7 := by
  sorry
end

section
theorem base_value : high 3 (1/8) (1/8) = 765219/2669047 := by
  sorry
end

section
theorem mutation_value : high 3 (1/16) (1/8) = 1308843850275/4750480812791 := by
  sorry
end

section
theorem crossing_value : high 3 (1/8) (1/2) = 180471/607483 := by
  sorry
end

section
theorem size_value : high 2 (1/8) (1/8) = 1474546947/5510434391 := by
  sorry
end

section
theorem dependence :
    high 2 (1/8) (1/8) < 3/11 ∧ 3/11 < high 3 (1/16) (1/8) ∧
    high 3 (1/16) (1/8) < high 3 (1/8) (1/8) ∧
    high 3 (1/8) (1/8) < high 3 (1/8) (1/2) := by
  sorry
end

section
theorem restricted_uniqueness (a b α : ℝ)
    (x : high 3 (1/16) (1/8) * a + (1 - high 3 (1/16) (1/8)) * b = α)
    (y : high 3 (1/8) (1/8) * a + (1 - high 3 (1/8) (1/8)) * b = α) :
    a = α ∧ b = α := by
  sorry
end

section
theorem best_balance (a b α t s : ℝ) (ht : 0 < t) (hb : 0 ≤ b) (hs : t ≤ s)
    (h : t*a + (1-t)*b ≤ α) :
    s*a + (1-s)*b ≤ s*(α/t) := by
  sorry
end

section
theorem rectangle_bound (m : ℕ) (u r : ℝ) (hm : m = 2 ∨ m = 3)
    (hu : u ∈ Set.Icc (1/16:ℝ) (1/8)) (hr : r ∈ Set.Icc (1/8:ℝ) (1/2)) :
    607483 * sampleTwo endPair m u r ≤ 180471 * sampleTwo both m u r := by
  sorry
end

section
theorem positive_event (m : ℕ) (u r : ℝ) (hm : 0 < m)
    (hu : 0 < u) (hu' : u < 1) (hr : 0 ≤ r) (hr' : r < 1) :
    0 < sampleTwo both m u r := by
  sorry
end

section
theorem worst_case (m : ℕ) (u r : ℝ) (hm : m = 2 ∨ m = 3)
    (hu : u ∈ Set.Icc (1/16:ℝ) (1/8)) (hr : r ∈ Set.Icc (1/8:ℝ) (1/2)) :
    high m u r ≤ high 3 (1/8) (1/2) := by
  sorry
end

end LinkedNeutralityChallenge
