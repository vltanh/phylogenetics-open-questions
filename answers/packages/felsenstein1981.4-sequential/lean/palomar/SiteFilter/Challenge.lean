module
public import SiteFilter.Pattern
public section

namespace SiteFilterChallenge
open SiteFilter Finset
open scoped Classical

variable {S A X : Type}

theorem minimum [DecidableEq S] (a b c d : S) :
    (∀ x y, score a b c d ≤ steps a b c d x y) ∧
    ∃ x y, score a b c d = steps a b c d x y := by
  sorry

theorem contrast [DecidableEq S] (a b c d : S) :
    score a b c d + supports a b c d = score a c b d + supports a c b d ∧
    score a b c d + supports a b c d = score a d b c + supports a d b c := by
  sorry

theorem patternMass [Fintype S] [DecidableEq S] (π : S → ℝ) (hs : ∑ i, π i = 1) (c : Cuts) :
    paint π (firstCompatible c) (sameBlock c 0 2) (sameBlock c 1 3) +
    paint π (secondCompatible c) (sameBlock c 0 3) (sameBlock c 1 2) =
    conditionalWrong π c := by
  sorry

theorem bound_le_quarter [Fintype S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : bound π ≤ 1/4 := by
  sorry

theorem singleton_wrong_le_bound [Fintype S] [DecidableEq S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i)
    (hs : ∑ i, π i = 1) : 2 * pairMass π ≤ bound π := by
  sorry

theorem compatible_wrong_pairs {c : Cuts} :
    (firstCompatible c = true → !(sameBlock c 0 2 && sameBlock c 1 3) = true) ∧
    (secondCompatible c = true → !(sameBlock c 0 3 && sameBlock c 1 2) = true) := by
  sorry

theorem cut_classification (c : Cuts) :
    (threeBlockCount c, fourBlockCount c) = (0, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (1, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (0, 2) := by
  sorry

theorem conditional_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (c : Cuts) :
    conditionalWrong π c ≤ bound π := by
  sorry

theorem boundary_wrong_mass {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) :
    conditionalWrong π boundaryCuts = bound π := by
  sorry

theorem site_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong π c) ≤ bound π := by
  sorry

theorem components (c : Cuts) :
    1 ≤ blocks c ∧
    ((threeBlockCount c = 0 ∧ fourBlockCount c = 0) ∨ 3 ≤ blocks c) := by
  sorry

theorem third [Fintype S] [DecidableEq S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) :
    3 * bound π ≤ variableMass π 3 := by
  sorry

theorem rate_le [Fintype S] [DecidableEq S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) : 0 ≤ rate π ∧ rate π ≤ 1/3 := by
  sorry

theorem active [Fintype S] [DecidableEq S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) (c : Cuts) :
    conditionalWrong π c ≤ rate π * variableMass π (blocks c) := by
  sorry

theorem selected [Fintype S] [DecidableEq S] (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (pos : 0 < variableMass π 3) (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c)
    (keep : ℝ) (v : 0 < keep)
    (large : ∑ c, w c * variableMass π (blocks c) ≤ keep) :
    (∑ c, w c * conditionalWrong π c) / keep ≤ rate π := by
  sorry

theorem attain [Fintype S] [DecidableEq S] (π : S → ℝ) :
    conditionalWrong π boundaryCuts / variableMass π (blocks boundaryCuts) = rate π := by
  sorry

theorem uniform : bound dna = 3/16 ∧ rate dna = 1/5 ∧
    bound binary = 1/4 ∧ rate binary = 1/3 := by
  sorry

theorem allDNA (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong dna c) ≤ 3/16 := by
  sorry

theorem varyingDNA (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c)
    (keep : ℝ) (positive : 0 < keep)
    (large : ∑ c, w c * variableMass dna (blocks c) ≤ keep) :
    (∑ c, w c * conditionalWrong dna c) / keep ≤ 1/5 := by
  sorry

theorem dnaBoundary :
    conditionalWrong dna boundaryCuts = 3/16 ∧
    variableMass dna (blocks boundaryCuts) = 15/16 ∧
    conditionalWrong dna boundaryCuts / variableMass dna (blocks boundaryCuts) = 1/5 := by
  sorry

theorem support (t a b h : ℕ) (yes : reject t a b h = true ∨ win t a b h = true) :
    h ≤ a+b := by
  sorry

theorem onlyFirst (a h : ℕ) : (reject 0 a 0 h = true ↔ h ≤ a) ∧
    (win 0 a 0 h = true ↔ h ≤ a) := by
  sorry

theorem rangeCross (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) (k : ℕ) :
    0 ≤ cross b hs k ∧ cross b hs k ≤ 1 := by
  sorry

theorem monotoneCross (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) :
    Monotone (cross b hs) := by
  sorry

theorem safe [Fintype X] (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (p : List X → X → ℝ)
    (law : ∀ s, Law (p s)) (bad : X → Bool)
    (limit : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) ≤ b)
    (alert : List X → ℕ → Bool)
    (necessary : ∀ s h, alert s h = true → h ≤ hits bad s)
    (hs : List ℕ) (past : List X) :
    risk p alert hs past ≤ cross b hs (hits bad past) := by
  sorry

theorem sharp [Fintype X] (b : ℝ) (p : List X → X → ℝ) (law : ∀ s, Law (p s))
    (bad : X → Bool) (full : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) = b)
    (alert : List X → ℕ → Bool) (exactTest : ∀ s h, alert s h = true ↔ h ≤ hits bad s)
    (hs : List ℕ) (past : List X) :
    risk p alert hs past = cross b hs (hits bad past) := by
  sorry

theorem binaryWitness (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) :
    let p := fun (_ : List Bool) (z : Bool) => if z then b else 1-b
    (∀ s, Law (p s)) ∧
      risk p (fun s h => reject 0 (hits id s) 0 h) hs [] = cross b hs 0 ∧
      risk p (fun s h => win 0 (hits id s) 0 h) hs [] = cross b hs 0 := by
  sorry

theorem simultaneous [Fintype X] {I : Type} [Fintype I] (p : X → ℝ) (law : Law p)
    (fail : I → X → Bool) (excluded : X → Bool) (budget : I → ℝ) (α : ℝ)
    (cover : ∀ x, excluded x = true → ∃ i, fail i x = true)
    (per : ∀ i, expect p (fun x => if fail i x then 1 else 0) ≤ budget i)
    (total : ∑ i, budget i ≤ α) :
    expect p (fun x => if excluded x then 1 else 0) ≤ α := by
  sorry

theorem singleLook (b : ℝ) (n N h k : ℕ) (off : k+n < N) :
    cross b (List.replicate n N ++ [h]) k = tail b (n+1) (h-k) := by
  sorry

theorem fiveSites :
    1/20 < tail (3/16) 5 2 ∧ tail (3/16) 5 3 ≤ 1/20 ∧
    1/20 < tail (1/5) 5 3 ∧ tail (1/5) 5 4 ≤ 1/20 := by
  sorry

theorem reweight [Fintype X] [Fintype A] (K : A → X → ℝ) (law : ∀ a, Law (K a))
    (p : A → ℝ) (hp : Law p) (f : X → ℝ) (keep : X → ℝ)
    (positive : 0 < expect p (fun a => expect (K a) keep))
    (nonneg : ∀ x, 0 ≤ keep x) (bound : ℝ)
    (component : ∀ a, 0 < expect (K a) keep →
      expect (K a) (fun x => keep x * f x) ≤ bound * expect (K a) keep) :
    expect p (fun a => expect (K a) (fun x => keep x * f x)) /
      expect p (fun a => expect (K a) keep) ≤ bound := by
  sorry

theorem upperPolicy [Fintype X] [Fintype A] [Nonempty A] (K : A → X → ℝ) (law : ∀ a, Law (K a)) (pay : List X → ℝ)
    (policy : ℕ → List X → A → ℝ) (hp : ∀ n s, Law (policy n s))
    (n : ℕ) (s : List X) :
    play K pay policy n s ≤ value K pay n s := by
  sorry

theorem optimalPolicy [Fintype X] [Fintype A] [Nonempty A] (K : A → X → ℝ) (pay : List X → ℝ) :
    ∃ choice : ℕ → List X → A, ∀ n s,
      play K pay (fun t l a => if a = choice t l then 1 else 0) n s = value K pay n s := by
  sorry

theorem envelope (b u α : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (u1 : 1 ≤ u)
    (hs : List ℕ) (k : ℕ) (a : 0 ≤ α)
    (threshold : ∀ i h, hs[i]? = some h → (1-b+b*u)^(i+1) ≤ α * u^h) :
    cross b hs k ≤ α * u^k := by
  sorry

theorem anytime {X : Type} [Fintype X] (b u α : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (u1 : 1 ≤ u) (a : 0 ≤ α) (p : List X → X → ℝ)
    (law : ∀ s, Law (p s)) (bad : X → Bool)
    (limit : ∀ s, expect (p s) (fun x => if bad x then 1 else 0) ≤ b)
    (alert : List X → ℕ → Bool)
    (necessary : ∀ s h, alert s h = true → h ≤ hits bad s)
    (hs : List ℕ) (threshold : ∀ i h, hs[i]? = some h → (1-b+b*u)^(i+1) ≤ α * u^h) :
    risk p alert hs [] ≤ α := by
  sorry

end SiteFilterChallenge
