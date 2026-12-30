module

public import RTDMosaic.Scale
public import RTDMosaic.Separator
public import RTDMosaic.Sharp

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace RTDMosaicChallenge
open RTDMosaic Finset

theorem window_train_cons (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) :
    window (train L (a :: as)) p k =
      if p + k ≤ L then List.replicate k Base.C
      else if p < L then
        List.replicate (L-p) Base.C ++ List.replicate (k-(L-p)) Base.A
      else if p + k ≤ L+a then List.replicate k Base.A
      else if p < L+a then
        List.replicate (L+a-p) Base.A ++ List.replicate (k-(L+a-p)) Base.C
      else window (train L as) (p-(L+a)) k := by
  exact RTDMosaic.window_train_cons L a p k as hL ha

theorem histogram_a (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.A) = formulaA L k as := by
  exact RTDMosaic.histogram_a L k as hk hL ha

theorem histogram_c (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.C) = formulaC L k as := by
  exact RTDMosaic.histogram_c L k as hk hL ha

theorem histogram_ca (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.C ++ List.replicate v Base.A) =
      formulaCA L (u+v) as := by
  exact RTDMosaic.histogram_ca L u v as hu hv hL ha

theorem histogram_ac (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.A ++ List.replicate v Base.C) =
      formulaAC L (u+v) as := by
  exact RTDMosaic.histogram_ac L u v as hu hv hL ha

theorem histogram_other (L : ℕ) (as : List ℕ) (w : DNA)
    (hw : w ≠ []) (hL : w.length ≤ L) (ha : ∀ a∈as,w.length ≤ a)
    (hnot : ¬simpleWord w) : returnHistogram (train L as) w = 0 := by
  exact RTDMosaic.histogram_other L as w hw hL ha hnot

theorem same_data_short_equal (K L : ℕ) (as bs : List ℕ)
    (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b)
    (hd : SameRunData as bs) : ShortEqual K (train L as) (train L bs) := by
  exact RTDMosaic.same_data_short_equal K L as bs hL ha hb hd

theorem short_profile_fibre (K L : ℕ) (as bs : List ℕ)
    (hK : 2 ≤ K) (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    ShortEqual K (train L as) (train L bs) ↔ SameRunData as bs := by
  exact RTDMosaic.short_profile_fibre K L as bs hK hL ha hb

theorem interior_permutation_data (first last : ℕ) (xs ys : List ℕ)
    (hp : xs.Perm ys) : SameRunData (first::(xs++[last])) (first::(ys++[last])) := by
  exact RTDMosaic.interior_permutation_data first last xs ys hp

theorem observe_iff (K : ℕ) (s t : DNA) :
    observe K s = observe K t ↔ ShortEqual K s t := by
  exact RTDMosaic.observe_iff K s t

theorem separator_data (L M : ℕ) (as bs : List ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (ha : ∀ a∈as,1 ≤ a) (hb : ∀ b∈bs,1 ≤ b)
    (hc : returnHistogram (train L as) [Base.C] = returnHistogram (train M bs) [Base.C]) :
    L = M ∧ (as : Multiset ℕ) = (bs : Multiset ℕ) := by
  exact RTDMosaic.separator_data L M as bs hL hM ha hb hc

theorem full_fibre (K L M : ℕ) (as bs : List ℕ) (hK : 1 ≤ K)
    (hL : K ≤ L) (hM : K ≤ M) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    observe K (train L as) = observe K (train M bs) ↔
      L = M ∧ (as : Multiset ℕ) = (bs : Multiset ℕ) ∧ (2 ≤ K → SameRunData as bs) := by
  exact RTDMosaic.full_fibre K L M as bs hK hL hM ha hb

theorem arbitrary_bound_mosaic_profiles (K L s t : ℕ)
    (hL : K ≤ L) (hs : K ≤ s) (ht : K ≤ t) :
    ShortEqual K (train L (pRuns s t)) (train L (rRuns s t)) ∧
    ShortEqual K (train L (qRuns s t)) (train L (rRuns s t)) := by
  exact RTDMosaic.arbitrary_bound_mosaic_profiles K L s t hL hs ht

theorem family_lengths (K : ℕ) :
    (familyP K).length=13*K+2 ∧ (familyQ K).length=13*K+2 ∧
    (familyR K).length=13*K+2 ∧ (prefixP K).length=7*K+1 ∧
    (prefixQ K).length=7*K+1 := by
  exact RTDMosaic.family_lengths K

theorem family_single_crossover (K : ℕ) :
    familyR K = (familyP K).take (7*K+1) ++ (familyQ K).drop (7*K+1) := by
  exact RTDMosaic.family_single_crossover K

theorem family_novel (K : ℕ) (hK : 1 ≤ K) :
    familyR K ≠ familyP K ∧ familyR K ≠ familyQ K := by
  exact RTDMosaic.family_novel K hK

theorem family_profiles (K : ℕ) :
    observe K (familyP K) = observe K (familyR K) ∧
    observe K (familyQ K) = observe K (familyR K) := by
  exact RTDMosaic.family_profiles K

theorem no_raw_parent_classifier (K : ℕ)
    (f : DNA → DNA → Observation K → Bool) :
    ¬(f (familyP K) (familyQ K) (observe K (familyP K)) = false ∧
      f (familyP K) (familyQ K) (observe K (familyR K)) = true) := by
  exact RTDMosaic.no_raw_parent_classifier K f

theorem family_randomized_error_sum (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    p (familyP K) (familyQ K) (observe K (familyP K)) +
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) = 1 := by
  exact RTDMosaic.family_randomized_error_sum K p

theorem family_worst_error (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    (1/2 : ℝ) ≤ max (p (familyP K) (familyQ K) (observe K (familyP K)))
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) := by
  exact RTDMosaic.family_worst_error K p

theorem equal_histograms_equal_moments (s t w : DNA)
    (h : returnHistogram s w = returnHistogram t w) :
    moments (literalReturns s w) = moments (literalReturns t w) := by
  exact RTDMosaic.equal_histograms_equal_moments s t w h

theorem greedy_filter_lower (k lower ready : ℕ) (ps : List ℕ) :
    greedyFrom k ready (ps.filter fun p => lower ≤ p) =
      greedyFrom k (max lower ready) ps := by
  exact RTDMosaic.greedy_filter_lower k lower ready ps

theorem suffix_recurrence (k p q : ℕ) (ps tail : List ℕ)
    (hnext : greedyFrom k (p + k) ps = q :: tail) :
    suffixSummary k 0 (p :: ps) =
      addGap (q - (p + k)) (moments (returnGaps k (q :: tail))) := by
  exact RTDMosaic.suffix_recurrence k p q ps tail hnext

theorem suffix_terminal (k p : ℕ) (ps : List ℕ)
    (hnext : greedyFrom k (p + k) ps = []) :
    suffixSummary k 0 (p :: ps) = ⟨0,0,0⟩ := by
  exact RTDMosaic.suffix_terminal k p ps hnext

theorem suffix_boundary_summary (k b : ℕ) (ps : List ℕ) :
    moments (returnGaps k (greedyFrom k 0 (ps.filter fun p => b ≤ p))) =
      suffixSummary k b ps := by
  exact RTDMosaic.suffix_boundary_summary k b ps

theorem prefix_summary_extend (k p q : ℕ) (ps : List ℕ)
    (hq : lastPos (p::ps)+k ≤ q) :
    moments (returnGaps k ((p::ps) ++ [q])) =
      addGap (q-(lastPos (p::ps)+k)) (moments (returnGaps k (p::ps))) := by
  exact RTDMosaic.prefix_summary_extend k p q ps hq

theorem literal_starts_take (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    literalStarts (s.take b) w = (literalStarts s w).filter fun p => p+w.length ≤ b := by
  exact RTDMosaic.literal_starts_take s w hw b

theorem literal_starts_drop (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    offset b (literalStarts (s.drop b) w) = (literalStarts s w).filter fun p => b ≤ p := by
  exact RTDMosaic.literal_starts_drop s w hw b

theorem fragment_boundaries (s w : DNA) (hw : w ≠ []) (b : ℕ) :
    literalReturns (s.take b) w = returnGaps w.length
      ((greedyFrom w.length 0 (literalStarts s w)).filter fun p => p+w.length ≤ b) ∧
    moments (literalReturns (s.drop b) w) = suffixSummary w.length b (literalStarts s w) := by
  exact RTDMosaic.fragment_boundaries s w hw b

theorem bellman_bound {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (n : ℕ) (z : ℕ → A) :
    bellman c τ n (z n) ≤ objective c τ n z := by
  exact RTDMosaic.bellman_bound c τ n z

theorem bellman_attains {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (a : A) :
    ∃ z : ℕ → A, z n = a ∧ objective c τ n z = bellman c τ n a := by
  exact RTDMosaic.bellman_attains c τ hτ n a

theorem optimum {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    (∀ z : ℕ → A, best (bellman c τ n) ≤ objective c τ n z) ∧
    ∃ z : ℕ → A, objective c τ n z = best (bellman c τ n) := by
  exact RTDMosaic.optimum c τ hτ n

theorem gain_nonnegative {A : Type*} [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    0 ≤ gain c τ n := by
  exact RTDMosaic.gain_nonnegative c τ hτ n

theorem margin_sum {A : Type*} [DecidableEq A] (c : ℕ → A → ℝ) (n : ℕ) (z : ℕ → A) (γ B : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A) :
    dataCost c n z + γ * (mismatches n z y).card ≤ dataCost c n y + B := by
  exact RTDMosaic.margin_sum c n z γ B h y

theorem pure_bound {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (a : A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (h : Advantage c n (fun _ => a) γ B) :
    gain c τ n ≤ B := by
  exact RTDMosaic.pure_bound c τ hτ n a γ B hγ h

theorem gain_lower {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (h : Advantage c n z γ B) (m : ℕ)
    (hm : ∀ a, m ≤ (mismatches n z (fun _ => a)).card) :
    γ * m - B - τ * (switches n z).card ≤ gain c τ n := by
  exact RTDMosaic.gain_lower c τ hτ n z γ B hγ h m hm

theorem switches_lipschitz {A : Type*} [DecidableEq A] (n : ℕ) (z y : ℕ → A) :
    (switches n z).card ≤ (switches n y).card + 2 * (mismatches n z y).card := by
  exact RTDMosaic.switches_lipschitz n z y

theorem dense_stability {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A) (γ B ε : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A)
    (hfit : objective c τ n y ≤ best (bellman c τ n) + ε) :
    (γ - 2*τ) * (mismatches n z y).card ≤ B + ε := by
  exact RTDMosaic.dense_stability c τ hτ n z γ B ε h y hfit

theorem dense_exact {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A] (c : ℕ → A → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (n : ℕ) (z : ℕ → A) (γ B ε : ℝ)
    (h : Advantage c n z γ B) (y : ℕ → A)
    (hfit : objective c τ n y ≤ best (bellman c τ n) + ε)
    (hgap : 2*τ < γ) (hbudget : B + ε < γ - 2*τ) :
    ∀ i ≤ n, y i = z i := by
  exact RTDMosaic.dense_exact c τ hτ n z γ B ε h y hfit hgap hbudget

theorem switch_count_bound {A : Type*} [DecidableEq A] (n r : ℕ) (z y : ℕ → A) (hs : Spaced n r z) :
    (switches n z).card * r ≤ (mismatches n z y).card + (switches n y).card * r := by
  exact RTDMosaic.switch_count_bound n r z y hs

theorem locate {A : Type*} [DecidableEq A] (n r : ℕ) (z y : ℕ → A) (hs : LongRuns n r z)
    (h : (mismatches n z y).card < r) (hk : (switches n y).card ≤ (switches n z).card) :
    Aligned n z y (mismatches n z y).card := by
  exact RTDMosaic.locate n r z y hs h hk

theorem gain_spaced {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B) :
    (γ * r - τ) * (switches n z).card - B ≤ gain c τ n := by
  exact RTDMosaic.gain_spaced c τ hτ n r z γ B hγ hs h

theorem stable_fit {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B ε : ℝ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (h₁ : B + ε < γ + τ) (h₂ : B + ε + τ < γ * r)
    (y : ℕ → A) (hfit : objective c τ n y ≤ best (bellman c τ n) + ε) :
    (switches n y).card = (switches n z).card ∧ γ * (mismatches n z y).card ≤ B + ε ∧
    Aligned n z y (mismatches n z y).card := by
  exact RTDMosaic.stable_fit c τ hτ n r z γ B ε hγ hε hs h h₁ h₂ y hfit

theorem regret_bound {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (hcost : τ ≤ γ * r) : regret c τ n z ≤ B := by
  exact RTDMosaic.regret_bound c τ hτ n r z γ B hγ hs h hcost

theorem rank_small {I : Type*} [Fintype I] (s : I → ℝ) (k : ℕ) :
    #(univ.filter fun i => upperRank s i ≤ k) ≤ k := by
  exact RTDMosaic.rank_small s k

theorem rank_exceeds {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℝ) (i : I) :
    upperRank s i = exceeds s i (s i) + 1 := by
  exact RTDMosaic.rank_exceeds s i

theorem cutoff_exists {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℝ) (i : I) (k : ℕ)
    (hk : 0 < k) (hn : k < Fintype.card I) :
    ∃ j ≠ i, ∀ v, k ≤ exceeds s i v ↔ v ≤ s j := by
  exact RTDMosaic.cutoff_exists s i k hk hn

theorem rank_control {I Ω : Type*} [Fintype I] [Fintype Ω] (p : Ω → ℝ) (s : Ω → I → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1) (he : Exchangeable p s) (i : I) (k : ℕ) :
    meanScore p (fun ω => if upperRank (s ω) i ≤ k then 1 else 0) ≤
      (k : ℝ) / Fintype.card I := by
  exact RTDMosaic.rank_control p s hp ht he i k

theorem simultaneous_coverage {I Ω : Type*} [Fintype I] [DecidableEq I]
    {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    [Fintype Ω] (p : Ω → ℝ) (c : Ω → I → ℕ → A → ℝ)
    (z : Ω → I → ℕ → A) (τ : ℝ) (n : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (he : Exchangeable p (fun ω j => regret (c ω j) τ n (z ω j))) (i : I) (k : ℕ) :
    meanScore p (fun ω =>
      if k ≤ exceeds (fun j => regret (c ω j) τ n (z ω j)) i (regret (c ω i) τ n (z ω i))
        then 0 else 1) ≤ (k : ℝ) / Fintype.card I := by
  exact RTDMosaic.simultaneous_coverage p c z τ n hp ht he i k

theorem exact_detection {I : Type*} [Fintype I] [DecidableEq I]
    {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (s : I → ℝ) (i : I)
    (c : ℕ → A → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (n r : ℕ) (z : ℕ → A)
    (γ B b : ℝ) (hγ : 0 ≤ γ) (hs : Spaced n r z) (h : Advantage c n z γ B)
    (hcal : ∀ j, j ≠ i → s j ≤ b) (hi : s i = gain c τ n)
    (hsep : b < (γ * r - τ) * (switches n z).card - B) :
    upperRank s i = 1 := by
  exact RTDMosaic.exact_detection s i c τ hτ n r z γ B b hγ hs h hcal hi hsep

theorem restricted_cost {A : Type*} [DecidableEq A] (c : ℕ → A → ℝ) (τ μ : ℝ) (ok : ℕ → A → Bool) (n : ℕ)
    (y : ℕ → A) :
    objective (restricted c μ ok) τ n y = objective c τ n y +
      ((range (n+1)).filter (fun i => ok i (y i) ≠ true)).card * μ := by
  exact RTDMosaic.restricted_cost c τ μ ok n y

theorem feasible_restrictions {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (c : ℕ → A → ℝ) (τ μ ε : ℝ) (ok : ℕ → A → Bool)
    (n : ℕ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hμ : ε < μ) :
    (∃ y : ℕ → A, regret c τ n y ≤ ε ∧ ∀ i ≤ n, ok i (y i) = true) ↔
      best (bellman (restricted c μ ok) τ n) ≤ best (bellman c τ n) + ε := by
  exact RTDMosaic.feasible_restrictions c τ μ ε ok n hτ hε hμ

theorem region_criterion {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    {I : Type*} [Fintype I] [DecidableEq I] (s : I → ℝ)
    (i : I) (k : ℕ) (hk : 0 < k) (hn : k < Fintype.card I)
    (hcal : ∀ j, j ≠ i → 0 ≤ s j) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ∀ (c : ℕ → A → ℝ) (τ μ : ℝ) (ok : ℕ → A → Bool) (n : ℕ),
      0 ≤ τ → ε < μ →
      ((∃ y : ℕ → A, region s i k c τ n y ∧ ∀ t ≤ n, ok t (y t) = true) ↔
        best (bellman (restricted c μ ok) τ n) ≤ best (bellman c τ n) + ε) := by
  exact RTDMosaic.region_criterion (A := A) s i k hk hn hcal

theorem local_contrast (K : ℕ) (hK : 1 ≤ K) :
    feature (blockU K) [Base.C] = ((K:ℝ),0) ∧ feature (blockV K) [Base.C] = (0,0) := by
  exact RTDMosaic.local_contrast K hK

theorem zero_other (K : ℕ) (w : DNA) (hc : w ≠ [Base.C]) :
    feature (blockU K) w = (0,0) ∧ feature (blockV K) w = (0,0) := by
  exact RTDMosaic.zero_other K w hc

theorem transformed_distance (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) (g : ℝ → ℝ) :
    transformed g panel (blockU K) (blockV K) =
      if [Base.C] ∈ panel then (K:ℝ)^2 else 0 := by
  exact RTDMosaic.transformed_distance K hK panel g

theorem discrepancy_exact (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) :
    discrepancy panel (blockU K) (blockV K) =
      if [Base.C] ∈ panel then (K:ℝ)^2 else 0 := by
  exact RTDMosaic.discrepancy_exact K hK panel

theorem panel_gap (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) (hc : [Base.C] ∈ panel) :
    (K:ℝ)^2 ≤ discrepancy panel (blockU K) (blockV K) := by
  exact RTDMosaic.panel_gap K hK panel hc

theorem family_windows (K : ℕ) (hK : 1 ≤ K) :
    testWindows K (familyP K) 0 = blockU K ∧ testWindows K (familyP K) 1 = blockU K ∧
    testWindows K (familyQ K) 0 = blockV K ∧ testWindows K (familyQ K) 1 = blockV K ∧
    testWindows K (familyR K) 0 = blockU K ∧ testWindows K (familyR K) 1 = blockV K := by
  exact RTDMosaic.family_windows K hK

theorem test_gain_exact (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (hc : [Base.C] ∈ panel) (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ < (K:ℝ)^2) :
    testGain K panel τ (familyP K) = 0 ∧ testGain K panel τ (familyQ K) = 0 ∧
    testGain K panel τ (familyR K) = discrepancy panel (blockU K) (blockV K) - τ ∧
    0 < testGain K panel τ (familyR K) := by
  exact RTDMosaic.test_gain_exact K hK panel hc τ hτ hsmall

theorem tile_expansion (K : ℕ) (hK : 1 ≤ K) (x : List Bool) :
    code K x = front K ++ x.flatMap (tile K) ++ back K := by
  exact RTDMosaic.tile_expansion K hK x

theorem tile_length (K : ℕ) (hK : 1 ≤ K) (b : Bool) :
    (tile K b).length = 4*K + 1 := by
  exact RTDMosaic.tile_length K hK b

theorem code_length (K : ℕ) (hK : 1 ≤ K) (x : List Bool) :
    (code K x).length = 5*K + x.length * (4*K+1) := by
  exact RTDMosaic.code_length K hK x

theorem code_profiles (K : ℕ) (x y : List Bool) (h : x.length = y.length) :
    observe K (code K x) = observe K (code K y) := by
  exact RTDMosaic.code_profiles K x y h

theorem code_windows (K : ℕ) (hK : 1 ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    localWindow K (code K x) i = testRefs K x[i] := by
  exact RTDMosaic.code_windows K hK x i hi

theorem read_code (K : ℕ) (hK : 1 ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    readout K (code K x) i = x[i] := by
  exact RTDMosaic.read_code K hK x i hi

theorem code_injective (K : ℕ) (hK : 1 ≤ K) :
    Function.Injective (code K) := by
  exact RTDMosaic.code_injective K hK

theorem read_encode (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (x : ℕ → Bool) :
    ∀ i ≤ n, readout K (encode K n x) i = x i := by
  exact RTDMosaic.read_encode K hK n x

theorem code_data (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (n : ℕ) (z y : ℕ → Bool) :
    dataCost (sampleLoss K panel (encode K n z)) n y =
      discrepancy panel (blockU K) (blockV K) * (mismatches n z y).card := by
  exact RTDMosaic.code_data K hK panel n z y

theorem encode_recovery (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z y : ℕ → Bool)
    (hfit : objective (sampleLoss K panel (encode K n z)) τ n y =
      best (bellman (sampleLoss K panel (encode K n z)) τ n)) :
    ∀ i ≤ n, y i = z i := by
  exact RTDMosaic.encode_recovery K hK panel τ hτ hgap n z y hfit

theorem code_gain (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z : ℕ → Bool) :
    gain (sampleLoss K panel (encode K n z)) τ n =
      discrepancy panel (blockU K) (blockV K) * minority n z - τ * (switches n z).card := by
  exact RTDMosaic.code_gain K hK panel τ hτ hgap n z

theorem exact_test (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z : ℕ → Bool) :
    0 < gain (sampleLoss K panel (encode K n z)) τ n ↔ (switches n z).Nonempty := by
  exact RTDMosaic.exact_test K hK panel τ hτ hgap n z

theorem penalty_threshold (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : discrepancy panel (blockU K) (blockV K) ≤ 2*τ) :
    let z := fun i : ℕ => decide (i = 1)
    let c := sampleLoss K panel (encode K 2 z)
    ∃ y : ℕ → Bool, objective c τ 2 y = best (bellman c τ 2) ∧ ∃ i ≤ 2, y i ≠ z i := by
  exact RTDMosaic.penalty_threshold K hK panel τ hτ hgap

theorem scale_windows (K k : ℕ) (h : k ≤ K) (n : ℕ) (z : ℕ → Bool) (i : ℕ) (hi : i ≤ n) :
    scaleWindow K k (encode K n z) i = scaleTemplate K k (z i) := by
  exact RTDMosaic.scale_windows K k h n z i hi

theorem scale_contrast (K k : ℕ) (hk : 0 < k) (h : k ≤ K) :
    feature (scaleTemplate K k false) (List.replicate k Base.C) = ((K:ℝ),0) ∧
    feature (scaleTemplate K k true) (List.replicate k Base.C) = (0,0) := by
  exact RTDMosaic.scale_contrast K k hk h

theorem scale_margin (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel) (n : ℕ) (z : ℕ → Bool) :
    Advantage (scaleLoss K k g panel (encode K n z)) n z ((K:ℝ)^2) 0 := by
  exact RTDMosaic.scale_margin K k hk h g panel hc n z

theorem scale_detector (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < (K:ℝ)^2) (n : ℕ) (z : ℕ → Bool) :
    let c := scaleLoss K k g panel (encode K n z)
    (∀ y, objective c τ n y = best (bellman c τ n) → ∀ i ≤ n, y i = z i) ∧
    (0 < gain c τ n ↔ (switches n z).Nonempty) := by
  exact RTDMosaic.scale_detector K k hk h g panel hc τ hτ hgap n z

theorem scale_rank {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < (K:ℝ)^2) (n : ℕ) (z : I → ℕ → Bool)
    (hpure : ∀ j, j ≠ i → ¬(switches n (z j)).Nonempty) (htest : (switches n (z i)).Nonempty) :
    upperRank (fun j => gain (scaleLoss K k g panel (encode K n (z j))) τ n) i = 1 := by
  exact RTDMosaic.scale_rank i K k hk h g panel hc τ hτ hgap n z hpure htest

theorem budget_dp {A : Type*} [DecidableEq A] (x : ℕ → A) (r n e j t : ℕ) (a : A) :
    reach x r n e j t a ↔ ∃ z, z n = a ∧ (mismatches n x z).card ≤ e ∧
      (switches n z).card = j ∧ Runs n r t z := by
  exact RTDMosaic.budget_dp x r n e j t a

theorem possible_match {A : Type*} [DecidableEq A] (n e : ℕ) (x z y : ℕ → A)
    (hz : possible n e x z) (hy : possible n e x y) :
    z 0 = y 0 ∧ (switches n z).card = (switches n y).card ∧ Aligned n z y (2*e) := by
  exact RTDMosaic.possible_match n e x z y hz hy

theorem radius {A : Type*} [DecidableEq A] (n e : ℕ) (x z : ℕ → A) (hz : possible n e x z)
    (b : ℕ) (hb : b ∈ switches n z) :
    estimate n e x (jumpIndex n z b) ≤ b+e ∧ b ≤ estimate n e x (jumpIndex n z b)+e := by
  exact RTDMosaic.radius n e x z hz b hb

theorem count_threshold (K e : ℕ) (hK : 1 ≤ K) (he : 0 < e) :
    let n := 4*e-1
    let s := encode K n (stepAt (3*e))
    let z := stepAt (4*e)
    let y := stepAt (2*e)
    Runs n (2*e) (2*e) z ∧ Runs n (2*e) (2*e) y ∧
      switches n z = ∅ ∧ switches n y = {2*e} ∧
      (mismatches n (readout K s) z).card = e ∧ (mismatches n (readout K s) y).card = e := by
  exact RTDMosaic.count_threshold K e hK he

theorem radius_lower (K e q : ℕ) (hK : 1 ≤ K) (he : 0 < e) (hq : 2*e+1 ≤ q)
    (guess : DNA → ℕ) :
    let n := 2*q+2*e-1
    let s := encode K n (stepAt (q+e))
    ∃ z, possible n e (readout K s) z ∧ Runs n q q z ∧
      ∃ b, switches n z = {b} ∧ (guess s + e ≤ b ∨ b + e ≤ guess s) := by
  exact RTDMosaic.radius_lower K e q hK he hq guess

end RTDMosaicChallenge
