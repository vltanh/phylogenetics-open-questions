module
public import WernQuartets.Main
public section

namespace WernQuartetsChallenge
open Finset Filter WernQuartets
open scoped Classical

section
open WernQuartets
theorem local_maximizers {ell : ℕ} (h : 6 ≤ ell) :
    Function.Injective (placementProfile (ell := ell)) ∧
      Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) ∧
      Set.ncard (fits ell (cycleSupport ell)) = Nat.choose (ell-1) 2 - 1 :=
  WernQuartets.local_maximizers h
end

section
open WernQuartets
theorem global_maximizers {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    Function.Injective (planProfile S) ∧
      Set.range (planProfile S) = maximizers n (networkSupport S) ∧
      (∀ T ∈ maximizers n (networkSupport S), quartetSupport (networkSupport S) T =
        Nat.choose n 4) ∧
      Set.ncard (maximizers n (networkSupport S)) =
        ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) :=
  WernQuartets.global_maximizers hn S
end

section
open WernQuartets
theorem six_cycle_obstruction :
    ∃ p : Placement 6, p.leftGap = 2 ∧ p.rightGap = 2 ∧ p.cherry = true ∧
      placementProfile p ∈ maximizers 6 (cycleSupport 6) ∧
      ∀ cut : Fin 6, placementProfile p ≠ edgeDeletedCycleProfile cut :=
  WernQuartets.six_cycle_obstruction
end

section
open WernQuartets
theorem six_cycle_uniform :
    uniformSuccess (cycleSupport 6) (caterpillar geneticRank) = (1 : ℚ) / 9 :=
  WernQuartets.six_cycle_uniform
end

section
open WernQuartets
theorem genetic_uniform {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    uniformSuccess (networkSupport S) (geneticProfile S) =
    1 / ((∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) : ℕ) : ℚ) :=
  WernQuartets.genetic_uniform hn S
end

section
open WernQuartets
theorem completion_count {n : ℕ} (hn : 6 ≤ n) :
    Set.ncard {p : Placement n | ∃ cut : Fin n, placementProfile p = edgeDeletedCycleProfile cut} =
      if n = 6 then 4 else 3 :=
  WernQuartets.completion_count hn
end

section
open WernQuartets
theorem direct_contacts {n s : ℕ} (S : Scaffold n s) :
    selectedContacts (networkSupport S) = contactBlocks S :=
  WernQuartets.direct_contacts S
end

section
open WernQuartets
theorem joint_consistency {n s : ℕ} (S : Scaffold n s)
    (μ : ℕ → Set (Profile n) → ℝ) (mono : ∀ m, Monotone (μ m))
    (one : ∀ m, μ m Set.univ = 1)
    (exactInput : Tendsto (fun m => μ m {networkSupport S}) atTop (nhds 1)) :
    Tendsto (fun m => μ m {Q | selectProfile Q = geneticProfile S ∧
      selectedContacts Q = contactBlocks S}) atTop (nhds 1) :=
  WernQuartets.joint_consistency S μ mono one exactInput
end

section
open WernQuartets.Masked
theorem failure_limit {Ω : Type} (μ : ℕ → Set Ω → ℝ)
    (nonneg : ∀ m E, 0 ≤ μ m E) (mono : ∀ m, Monotone (μ m))
    (compl : ∀ m E, μ m Eᶜ = 1 - μ m E)
    (Q : ℕ → Ω → Set (ℕ × ℕ)) (A B : ℕ → Ω → ℕ)
    (exactInput : Tendsto (fun m => μ m {w | Q m w = {q | q ∈ input}}) atTop (nhds 1))
    (terminal : ∀ m w, Q m w = {q | q ∈ input} →
      Stationary 11 input (A m w) ∧
      (A m w = 127 ∨ A m w = other 11 127 →
        ∃ d, Stationary 8 (childData d) (B m w)))
    (success : ℕ → Set Ω)
    (compatible : ∀ m w, w ∈ success m → ∃ (r : Fin 8) (e : ℕ), e ∈ edges r ∧
      (A m w = e ∨ A m w = other 11 e) ∧
      (e = 127 → ∃ f ∈ childEdges r, B m w = f ∨ B m w = other 8 f)) :
    Tendsto (fun m => μ m (success m)) atTop (nhds 0) :=
  WernQuartets.Masked.failure_limit μ nonneg mono compl Q A B exactInput terminal success compatible
end

section
open WernQuartets.Masked
theorem input_distinct : input.Nodup :=
  WernQuartets.Masked.input_distinct
end

section
open WernQuartets.Masked
theorem root_improvement (r : Fin 8) (e A : ℕ) (xs : List ℕ) (he : e ∈ edges r)
    (hne : e ≠ 127) (hor : A = e ∨ A = other 11 e) (h : Legal 11 input A 0 xs) :
    ImprovesBy input A xs (if e ∈ [3, 96, 384, 511] then 2 else 1) :=
  WernQuartets.Masked.root_improvement r e A xs he hne hor h
end

section
open WernQuartets.Masked
theorem child_improvement (deduplicate : Bool) (r : Fin 8) (e A : ℕ) (xs : List ℕ)
    (hr : 127 ∈ edges r) (he : e ∈ childEdges r) (hor : A = e ∨ A = other 8 e)
    (h : Legal 8 (childData deduplicate) A 0 xs) :
    ImprovesBy (childData deduplicate) A xs 1 :=
  WernQuartets.Masked.child_improvement deduplicate r e A xs hr he hor h
end

section
open WernQuartets.Masked
theorem unmarked_obstruction (r : Fin 8) (e A : ℕ) (he : e ∈ edges r)
    (hor : A = e ∨ A = other 11 e) (s : Stationary 11 input A) :
    e = 127 ∧ (r = 5 ∨ r = 7) ∧
    ∀ (deduplicate : Bool) (f B : ℕ), f ∈ childEdges r → (B = f ∨ B = other 8 f) →
      ¬ Stationary 8 (childData deduplicate) B :=
  WernQuartets.Masked.unmarked_obstruction r e A he hor s
end

section
open WernQuartets.Masked
theorem input_sizes :
    input.length = 489 ∧ (childData false).length = 290 ∧ (childData true).length = 116 ∧
    (∀ q ∈ childData true, childInput.count q =
      if (q.1 ||| q.2) &&& 128 = 0 then 1 else 4) :=
  WernQuartets.Masked.input_sizes
end

section
open WernQuartets
theorem support_description {ell : ℕ} (h : 6 ≤ ell) (q : Quartet ell) :
    (∀ x i j k : Fin ell, x.val < 2 → 2 ≤ i.val → i < j → j < k →
      SameLeaves q x i j k →
      (q ∈ cycleSupport ell ↔ Split q x i j k ∨ Split q i j k x)) ∧
    (∀ a b i j : Fin ell, a.val = 0 → b.val = 1 → 2 ≤ i.val → i < j →
      SameLeaves q a b i j →
      (q ∈ cycleSupport ell ↔ Split q a i j b ∨ Split q a b i j)) ∧
    (∀ i j k l : Fin ell, 2 ≤ i.val → i < j → j < k → k < l →
      SameLeaves q i j k l → (q ∈ cycleSupport ell ↔ Split q i j k l)) :=
  WernQuartets.support_description h q
end

section
open WernQuartets
theorem select_genetic {n s : ℕ} (_hn : 4 ≤ n) (S : Scaffold n s) :
    ∃! plan : (c : Fin S.count) → Placement (S.size c),
      (∀ c, mostSeparated (plan c)) ∧ planProfile S plan = geneticProfile S :=
  WernQuartets.select_genetic _hn S
end

section
open WernQuartets
theorem interior_cut_excluded {n : ℕ} (hn : 6 ≤ n) (cut : Fin n)
    (hlo : 2 ≤ cut.val) (hhi : cut.val ≤ n - 2) (hne : n ≠ 6 ∨ cut.val ≠ 3) :
    ¬ edgeDeletedCycleProfile cut ⊆ cycleSupport n :=
  WernQuartets.interior_cut_excluded hn cut hlo hhi hne
end

section
open WernQuartets
theorem interior_cherry_obstruction {n : ℕ} (p : Placement n)
    (hc : p.cherry = true) (hl : 2 ≤ p.leftGap) (hr : p.leftGap ≤ n - 4)
    (cut : Fin n) : placementProfile p ≠ edgeDeletedCycleProfile cut :=
  WernQuartets.interior_cherry_obstruction p hc hl hr cut
end

section
open WernQuartets
theorem completable_plan_count {n s : ℕ} (S : Scaffold n s) :
    Set.ncard {plan : (c : Fin S.count) → Placement (S.size c) |
      ∀ i, ∃ cut : Fin (S.size i), placementProfile (plan i) = edgeDeletedCycleProfile cut} =
    ∏ i : Fin S.count, (if S.size i = 6 then 4 else 3) :=
  WernQuartets.completable_plan_count S
end

section
open WernQuartets
theorem completion_ratio {n s : ℕ} (S : Scaffold n s) :
    let count := Set.ncard {plan : (c : Fin S.count) → Placement (S.size c) |
      ∀ i, ∃ cut : Fin (S.size i), placementProfile (plan i) = edgeDeletedCycleProfile cut}
    let total := Nat.card ((c : Fin S.count) → Placement (S.size c))
    (count : ℚ) / total =
      (∏ i : Fin S.count, ((if S.size i = 6 then 4 else 3 : ℕ) : ℚ) /
        (Nat.choose (S.size i-1) 2 - 1 : ℕ)) ∧
    (count : ℚ) / total ≤ (4/9 : ℚ)^S.count :=
  WernQuartets.completion_ratio S
end

section
open WernQuartets
theorem qfm_pass_witness :
    let X : Finset FmTaxon := {0,1,2,3,4,5}
    let Y : Finset FmTaxon := {0,1,2,3,6}
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    validPass X Q {1,2} ∅ [0,3,1,4,2,5] ∧
    improvingPrefix Q {1,2} [0,3,1,4,2,5] 2 ∧
    validPass X Q {0,1,2,3} ∅ [1,0,4,5,2,3] ∧
    stationaryPass Q {0,1,2,3} [1,0,4,5,2,3] ∧
    validPass Y R {0,6} ∅ [1,0,3,6,2] ∧
    improvingPrefix R {0,6} [1,0,3,6,2] 1 ∧
    validPass Y R {0,1,6} ∅ [0,3,1,2,6] ∧
    stationaryPass R {0,1,6} [0,3,1,2,6] ∧
    validPass {0,1,6,7} U {0,1} ∅ [] :=
  WernQuartets.qfm_pass_witness
end

section
open WernQuartets
theorem direct_recovery {n s : ℕ} (S : Scaffold n s) :
    selectProfile (networkSupport S) = geneticProfile S :=
  WernQuartets.direct_recovery S
end

section
open WernQuartets
theorem direct_maximum {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    selectProfile (networkSupport S) ∈ maximizers n (networkSupport S) :=
  WernQuartets.direct_maximum hn S
end

section
open WernQuartets
theorem selection_consistency {n s : ℕ} (S : Scaffold n s)
    (μ : ℕ → Set (Profile n) → ℝ) (mono : ∀ m, Monotone (μ m))
    (one : ∀ m, μ m Set.univ = 1)
    (exactInput : Tendsto (fun m => μ m {networkSupport S}) atTop (nhds 1)) :
    Tendsto (fun m => μ m {Q | selectProfile Q = geneticProfile S}) atTop (nhds 1) :=
  WernQuartets.selection_consistency S μ mono one exactInput
end

section
open WernQuartets
theorem qfm_stationary :
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    scores Q {0,1,2,3} = (1,6) ∧
    scores R {0,1,6} = (0,5) ∧
    scores U {0,1} = (0,4) ∧
    scores Q {4,5} = (1,6) ∧
    scores R {2,3} = (0,5) ∧
    scores U {6,7} = (0,4) ∧
    (∀ A ⊆ ({0,1,2,3,4,5} : Finset FmTaxon), (scores Q A).1 ≤ 1) ∧
    (∀ A ⊆ ({0,1,2,3,6} : Finset FmTaxon), (scores R A).1 ≤ 0) ∧
    (∀ A ⊆ ({0,1,6,7} : Finset FmTaxon), (scores U A).1 ≤ 0) :=
  WernQuartets.qfm_stationary
end

section
open WernQuartets
theorem qfm_seeds :
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    (∀ k, seedFrequency Q k ≤ 1) ∧ (seedsAt Q 1).card = 29 ∧
    seedKey ![2,3,4,5] ∈ seedsAt Q 1 ∧ seedKey ![0,1,4,5] ∈ seedsAt Q 1 ∧
    (∀ k, seedFrequency R k ≤ 2) ∧ (seedsAt R 2).card = 8 ∧
    seedKey ![2,3,0,6] ∈ seedsAt R 2 ∧ seedKey ![2,3,1,6] ∈ seedsAt R 2 ∧
    (∀ k, seedFrequency U k ≤ 4) ∧ (seedsAt U 4).card = 2 ∧
    seedKey ![0,1,6,7] ∈ seedsAt U 4 :=
  WernQuartets.qfm_seeds
end

section
open WernQuartets
theorem six_cycle_limit {Ω : Type} (μ : ℕ → Set Ω → ℝ)
    (mono : ∀ m, Monotone (μ m)) (compl : ∀ m E, μ m Eᶜ = 1 - μ m E)
    (partition : ∀ m E G, μ m G = μ m (E ∩ G) + μ m (Eᶜ ∩ G))
    (E G : ℕ → Set Ω)
    (exactInput : Tendsto (fun m => μ m (E m)) atTop (nhds 1))
    (uniform : ∀ m, μ m (E m ∩ G m) =
      μ m (E m) * (uniformSuccess (cycleSupport 6) (caterpillar geneticRank) : ℝ)) :
    (∀ m, |μ m (G m) - 1 / 9| ≤ 1 - μ m (E m)) ∧
    Tendsto (fun m => μ m (G m)) atTop (nhds (1 / 9)) :=
  WernQuartets.six_cycle_limit μ mono compl partition E G exactInput uniform
end

end WernQuartetsChallenge
