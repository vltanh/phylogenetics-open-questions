module
public import SparseSplits.Main
public section

namespace SparseSplitsChallenge
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical SparseSplits

section
open SparseSplits
theorem count_bound {n r g : ℕ} (N : Graph n r) (h : N.Valid g) :
    r < n ∧ (max 3 g - 2) * r ≤ n - 1 ∧ (0 < g → (g - 2) * r ≤ n - 2) :=
  SparseSplits.count_bound N h
end

section
open SparseSplits
theorem search_spec {ι : Type} [Fintype ι] {n m : ℕ}
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) (b : ℕ) :
    N.fits π X b ↔ ∃ s ∈ search N π X univ.toList, s.card ≤ b :=
  SparseSplits.search_spec N π X b
end

section
open SparseSplits
theorem incompatible {n : ℕ} (F : Finset (Finset ℕ))
    (h : linked n F) (sep : separates n F) (B : Finset ℕ) (hb : interior n B) :
    ∃ S ∈ F, crosses S B n :=
  SparseSplits.incompatible F h sep B hb
end

section
open SparseSplits
theorem rigidity {n : ℕ} (hn : 6 ≤ n) (D : Finset ℕ → Prop) (ring : (ℕ → ℕ) → Prop)
    (model : profile n D ring) (allCuts : ∀ S ∈ certificate n, D S) :
    ∃ p, Layout n p ∧ ring p ∧ correct n p :=
  SparseSplits.rigidity hn D ring model allCuts
end

section
open SparseSplits
theorem design {n : ℕ} (hn : 6 ≤ n) (b : ℕ) :
    ∃ F : Fin ((n-2)*(2*b+1)) → Finset ℕ,
      (∀ j, interior n (F j) ∧ stepCut n id (F j)) ∧
      ∀ (D : Finset ℕ → Prop) (ring : (ℕ → ℕ) → Prop), profile n D ring →
        (univ.filter fun j => ¬ D (F j)).card ≤ 2*b →
        ∃ p, Layout n p ∧ ring p ∧ correct n p :=
  SparseSplits.design hn b
end

section
open SparseSplits
theorem lower {n m b : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (h : ∀ j, interior n (F j) → stepCut n id (F j))
    (hr : ∀ p, Layout n p → ¬ correct n p →
      2*b < (univ.filter fun j => interior n (F j) ∧ ¬ stepCut n p (F j)).card) :
    (n-2) * (2*b+1) ≤ m :=
  SparseSplits.lower hn F h hr
end

section
open SparseSplits
theorem pair_positions {n : ℕ} (hn : 6 ≤ n) (p : ℕ → ℕ) (hp : Layout n p)
    (x y : ℕ) (hx : x < n) (hy : y < n) (ne : x ≠ y)
    (h : stepCut n p {x,y}) : endPair n (p x) (p y) :=
  SparseSplits.pair_positions hn p hp x y hx hy ne h
end

section
open SparseSplits
theorem anchor_order {n : ℕ} (hn : 6 ≤ n) (p : ℕ → ℕ) (hp : Layout n p)
    (ha : ∀ S ∈ anchors n, stepCut n p S) :
    p 0 = 0 ∧ ((p 1 = 1 ∧ p 2 = 2 ∧ p (n-1) = n-1 ∧ p (n-2) = n-2) ∨
      (p 1 = n-1 ∧ p 2 = n-2 ∧ p (n-1) = 1 ∧ p (n-2) = 2)) :=
  SparseSplits.anchor_order hn p hp ha
end

section
open SparseSplits
theorem certificateFacts (n : ℕ) (hn : 6 ≤ n) :
    (certificate n).card = n-2 ∧ (∀ S ∈ certificate n, stepCut n id S) ∧
    separates n (certificate n) ∧ linked n (certificate n) :=
  SparseSplits.certificateFacts n hn
end

section
open SparseSplits
theorem substantial {n : ℕ} (hn : 6 ≤ n) (S : Finset ℕ)
    (hs : S ∈ certificate n) : interior n S :=
  SparseSplits.substantial hn S hs
end

section
open SparseSplits
theorem column_spec {n m g : ℕ} (taxa : 2 ≤ n) (N : Candidate n) (h : N.valid g)
    (X : Alignment n m) (b : ℕ) :
    N.fits (columnGroups n m) X b ↔ (misses N X).card ≤ b :=
  SparseSplits.column_spec taxa N h X b
end

section
open SparseSplits
theorem cell_spec {n m g : ℕ} (taxa : 2 ≤ n) (N : Candidate n) (h : N.valid g)
    (X : Alignment n m) (b : ℕ) :
    N.fits (cellGroups n m) X b ↔ ∑ j, minLoss N (X j) ≤ b :=
  SparseSplits.cell_spec taxa N h X b
end

section
open SparseSplits
theorem sparseRecovery {n g : ℕ} (hn : 6 ≤ n) (b : ℕ)
    (ring : Candidate n → (ℕ → ℕ) → Prop)
    (model : ∀ N, N.valid g → profile n (shows N) (ring N)) :
    ∃ F : Fin ((n-2)*(2*b+1)) → Finset ℕ,
      (∀ j, interior n (F j) ∧ stepCut n id (F j)) ∧
      ∀ Z : Alignment n ((n-2)*(2*b+1)),
        (changed (columnGroups n _) (data F) Z).card ≤ b →
        forced g (columnGroups n _) Z b
          (fun N => ∃ p, Layout n p ∧ ring N p ∧ correct n p) :=
  SparseSplits.sparseRecovery hn b ring model
end

section
open SparseSplits
theorem necessaryRecovery {n m b g : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (trueCalls : ∀ j, interior n (F j) → stepCut n id (F j))
    (property : Candidate n → Prop)
    (rivals : ∀ p, Layout n p → ¬ correct n p →
      ∃ N : Candidate n, N.valid g ∧ ¬property N ∧
        ∀ j, (interior n (F j) → stepCut n p (F j)) → shows N (F j))
    (safe : ∀ Z, (changed (columnGroups n m) (data F) Z).card ≤ b →
      forced g (columnGroups n m) Z b property) :
    (n-2)*(2*b+1) ≤ m :=
  SparseSplits.necessaryRecovery hn F trueCalls property rivals safe
end

section
open SparseSplits
theorem needed {n m b : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (h : ∀ j, stepCut n id (F j))
    (hr : ∀ p, Layout n p → ¬ correct n p →
      2*b < (univ.filter fun j => ¬ stepCut n p (F j)).card) :
    (n-2) * (2*b+1) ≤ m :=
  SparseSplits.needed hn F h hr
end

section
open SparseSplits
theorem exists_pick {n r g : ℕ} (N : Graph n r) (h : N.Valid g) : ∃ P, N.pick P :=
  SparseSplits.exists_pick N h
end

section
open SparseSplits
theorem split_iff_mutation {n r g : ℕ} (N : Graph n r) (h : N.Valid g) (s : Split n) :
    N.displays s ↔ N.oneChange s :=
  SparseSplits.split_iff_mutation N h s
end

section
open SparseSplits
theorem shows_pendant {n r g : ℕ} (N : Graph n r) (h : N.Valid g)
    (i j : Fin n) (diff : i ≠ j) :
    N.displays (fun x => decide (x = i)) :=
  SparseSplits.shows_pendant N h i j diff
end

section
open SparseSplits
theorem coverage {n m g b : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (truth : Candidate n) (valid : truth.valid g)
    (X Z : Alignment n m) (clean : truth.clean X)
    (near : (changed π X Z).card ≤ b) :
    truth ∈ feasible g π Z b ∧ (best g π Z b).Nonempty ∧
      ∀ N ∈ best g π Z b, N.1.val ≤ truth.1.val :=
  SparseSplits.coverage π truth valid X Z clean near
end

section
open SparseSplits
theorem robustRecovery {Ω : Type*} [MeasurableSpace Ω] {n m g b : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Call n)
    (meas : ∀ j, Measurable (X j)) (indep : iIndepFun X μ)
    (property : Candidate n → Prop) (γ : ℝ) (taxa : 2 ≤ n) (hm : 0 < m)
    (separation : ∀ N : Candidate n, N.valid g → ¬property N → ∀ j,
      γ ≤ μ.real {ω | ¬∃ s, N.2.displays s ∧ agrees (X j ω) s})
    (room : 2 * (b:ℝ) < (m:ℝ)*γ) :
    μ.real {ω | ∃ Z, (changed (columnGroups n m) (fun j => X j ω) Z).card ≤ b ∧
        ¬forced g (columnGroups n m) Z b property} ≤
      (((networks n g).filter fun N => ¬property N).card:ℝ) *
        Real.exp (-2 * ((m:ℝ)*γ - 2*b)^2 / m) :=
  SparseSplits.robustRecovery μ X meas indep property γ taxa hm separation room
end

section
open SparseSplits
theorem enumerated {n r g : ℕ} (A : Graph n r) (h : A.Valid g) :
    ∃ e : r < n, (⟨⟨r,e⟩,A⟩ : Candidate n) ∈ networks n g :=
  SparseSplits.enumerated A h
end

section
open SparseSplits
theorem mutationPanel {n m g : ℕ} (N : Candidate n) (h : N.valid g) (Y : Panel n m) :
    N.explains Y ↔ ∀ j, N.2.oneChange (Y j) :=
  SparseSplits.mutationPanel N h Y
end

section
open SparseSplits
theorem repairSpec {n m g b : ℕ} {ι : Type} [Fintype ι]
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) :
    N ∈ feasible g π X b ↔
      N.valid g ∧ ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ b ∧ N.clean Z :=
  SparseSplits.repairSpec N π X
end

section
open SparseSplits
theorem bestSpec {n m g b : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (h : (feasible g π X b).Nonempty) :
    (best g π X b).Nonempty ∧ ∀ N ∈ best g π X b, N ∈ feasible g π X b ∧
      ∀ M ∈ feasible g π X b, N.1.val ≤ M.1.val :=
  SparseSplits.bestSpec π X h
end

section
open SparseSplits
theorem reachSpec {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (c b : ℕ) (N : Candidate n) :
    N ∈ feasible g π X (c+b) ↔
      ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ c ∧ N ∈ feasible g π Z b :=
  SparseSplits.reachSpec π X c b N
end

section
open SparseSplits
theorem radiusSpec {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (c b : ℕ) (property : Candidate n → Prop) :
    forced g π X (c+b) property ↔
      ∀ Z, (changed π X Z).card ≤ c → forced g π Z b property :=
  SparseSplits.radiusSpec π X c b property
end

section
open SparseSplits
theorem ambiguity {n m g : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (b : ℕ) (property : Candidate n → Prop)
    (truth : Candidate n) (h : truth.valid g) (clean : truth.clean X) (holds : property truth)
    (fail : ¬forced g π X (2*b) property) :
    ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ b ∧ truth ∈ feasible g π Z b ∧
      ∃ rival ∈ feasible g π Z b, ¬property rival ∧
        ∀ decideFeature : Alignment n m → Prop,
          ¬((decideFeature Z ↔ property truth) ∧ (decideFeature Z ↔ property rival)) :=
  SparseSplits.ambiguity π X b property truth h clean holds fail
end

section
open SparseSplits
theorem sunlet {n : ℕ} (hn : 6 ≤ n) : identifies n (certificate n) :=
  SparseSplits.sunlet hn
end

section
open SparseSplits
theorem witnessTail {Ω : Type*} [MeasurableSpace Ω] {n m b : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Call n)
    (meas : ∀ j, Measurable (X j)) (indep : iIndepFun X μ)
    (rivals : Finset (Candidate n)) (γ : ℝ) (hm : 0 < m)
    (separation : ∀ N ∈ rivals, ∀ j,
      γ ≤ μ.real {ω | ¬∃ s, N.2.displays s ∧ agrees (X j ω) s})
    (room : 2 * (b:ℝ) < (m:ℝ)*γ) :
    μ.real {ω | ∃ N ∈ rivals, (misses N (fun j => X j ω)).card ≤ 2*b} ≤
      (rivals.card:ℝ) * Real.exp (-2 * ((m:ℝ)*γ - 2*b)^2 / m) :=
  SparseSplits.witnessTail μ X meas indep rivals γ hm separation room
end

end SparseSplitsChallenge
