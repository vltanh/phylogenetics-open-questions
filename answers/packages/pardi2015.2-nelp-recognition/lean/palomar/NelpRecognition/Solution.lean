module
public import NelpRecognition.Main
public import NelpRecognition.Defs
import all NelpRecognition.Defs
public import NelpRecognition.Vocabulary
public import NelpRecognition.Forms
@[expose] public section

namespace NelpRecognitionChallenge
open NelpRecognition
open scoped BigOperators

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 2 * n + 3 := by
  exact NelpRecognition.vertex_count n

theorem spine_has_two_children {n : ℕ} (i : Fin (n + 1)) :
    (children (.inl i : Vertex n)).card = 2 := by
  exact NelpRecognition.spine_has_two_children i

theorem leaf_has_no_children {n : ℕ} (i : Fin (n + 2)) :
    children (.inr i : Vertex n) = ∅ := by
  exact NelpRecognition.leaf_has_no_children i

theorem child_rank_increases {n : ℕ} {u v : Vertex n} (h : v ∈ children u) :
    rank u < rank v := by
  exact NelpRecognition.child_rank_increases h

theorem parent_none_iff_root {n : ℕ} (v : Vertex n) :
    parent v = none ↔ v = root n := by
  exact NelpRecognition.parent_none_iff_root v

theorem children_iff_parent {n : ℕ} (u v : Vertex n) :
    v ∈ children u ↔ parent v = some u := by
  exact NelpRecognition.children_iff_parent u v

theorem terminal_path_length {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    pathLength a (terminalPath s) = n + 1 + subsetWeight a s := by
  exact NelpRecognition.terminal_path_length a s

theorem nelp_iff_subsetWeight_injective {n : ℕ} (a : Fin n → ℕ) :
    NELP a ↔ Function.Injective (subsetWeight a) := by
  exact NelpRecognition.nelp_iff_subsetWeight_injective a

theorem not_nelp_iff_subsetCollision {n : ℕ} (a : Fin n → ℕ) :
    ¬NELP a ↔ SubsetCollision a := by
  exact NelpRecognition.not_nelp_iff_subsetCollision a

theorem collision_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : SubsetCollision a ↔ EqualSubsetSum a := by
  exact NelpRecognition.collision_iff_equalSubsetSum a ha

theorem not_nelp_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : ¬NELP a ↔ EqualSubsetSum a := by
  exact NelpRecognition.not_nelp_iff_equalSubsetSum a ha

theorem nelp_total_increment_bound {n : ℕ} (a : Fin n → ℕ) (h : NELP a) :
    2 ^ n ≤ (∑ i, a i) + 1 := by
  exact NelpRecognition.nelp_total_increment_bound a h

theorem root_only_iff {α : Type*} (E : α → α → ℕ → Prop) (r : α)
    (hr : RootReachable E r) : WalkNELP E ↔ RootWalkNELP E r := by
  exact NelpRecognition.root_only_iff E r hr

theorem histogram_recurrence (ins : Incoming) (fuel v d : ℕ) :
    histogram (pathWeights ins (fuel + 1) v) d = baseCount v d +
      contributions (fun u t => histogram (pathWeights ins fuel u) t) (ins v) d := by
  exact NelpRecognition.histogram_recurrence ins fuel v d

theorem cappedCount_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = cap (histogram (pathWeights ins fuel v) d) := by
  exact NelpRecognition.cappedCount_correct ins fuel v d

theorem collision_test_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = 2 ↔ 2 ≤ histogram (pathWeights ins fuel v) d := by
  exact NelpRecognition.collision_test_correct ins fuel v d

theorem pathWeights_complete (ins : Incoming) (h : Ordered ins) (fuel v : ℕ)
    (hv : v ≤ fuel) : pathWeights ins fuel v = pathWeights ins v v := by
  exact NelpRecognition.pathWeights_complete ins h fuel v hv

theorem pathWeights_length_bound (ins : Incoming) (W : ℕ)
    (hw : ∀ v e, e ∈ ins v → e.2 ≤ W) (fuel v d : ℕ)
    (hd : d ∈ pathWeights ins fuel v) : d ≤ fuel * W := by
  exact NelpRecognition.pathWeights_length_bound ins W hw fuel v d hd

open Function
open NelpRecognition.Metric (Network FullTreeCode FunnelFree follows Step Vert Displays arc)
open scoped Classical

variable {A T I J : Type} {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {v : Vert n} {p q : Metric.WeightedPath n}

theorem displayed_code {p : Fin m → Metric.WeightedPath n} (hp : pathsMap N p) :
    Displays N (labelsCode p) := by
  exact NelpRecognition.displayed_code hp

theorem exposes (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root v p) (hq : follows N.graph v (N.labels x) q)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b) :
    Metric.pathLength p ∈ forksAt S x := by
  exact NelpRecognition.exposes hf hs hp hq branch

theorem prefix_observed (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root v p) (hq : follows N.graph v (N.labels x) q) :
    Metric.pathLength p ∈ catalogueDepths S := by
  exact NelpRecognition.prefix_observed hf hs hp hq

theorem option_difference (U : Finset ℝ) (w : ℝ) (d : ℝ)
    (left : d ∈ U) (right : d+w ∈ U) (pos : 0 < w) :
    w ∈ ((U ×ˢ U).image (fun z => z.2-z.1)).filter (fun x => 0 < x) := by
  exact NelpRecognition.option_difference U w d left right pos

theorem option_observed (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root (N.labels x) p) (e : Step n) (he : e ∈ p) :
    e.2.1 ∈ alphabet S := by
  exact NelpRecognition.option_observed hf hs hp e he

theorem path_limit (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root (N.labels x) p) :
    p.length ≤ (forksAt S x).card + 1 ∧ (forksAt S x).card ≤ S.card * (m - 1) := by
  exact NelpRecognition.path_limit hf hs hp

theorem support_limit (hf : FunnelFree N) (hs : isSignature N S)
    (R : Finset (FullTreeCode m))
    (P : FullTreeCode m → Fin m → Metric.WeightedPath n)
    (chosen : ∀ t ∈ R, pathsMap N (P t)) :
    (R.biUnion fun t => footprint (P t)).card ≤ R.card * (m * (S.card * (m - 1) + 1)) ∧
    ∀ e ∈ R.biUnion (fun t => footprint (P t)), e.2.1 ∈ alphabet S := by
  exact NelpRecognition.support_limit hf hs R P chosen

theorem trim_image [DecidableEq A] (W : Patterns A T) (S R : Finset T) (s : A → Bool)
    (hs : exactImage W S s) (p : T → Finset A)
    (hp : ∀ t ∈ R, (p t,t) ∈ W ∧ ∀ a ∈ p t, s a = true) :
    ∃ F : Finset T, R ⊆ F ∧ F ⊆ S ∧
      exactImage W F (fun a => decide (a ∈ R.biUnion p)) := by
  exact NelpRecognition.trim_image W S R s hs p hp

theorem bounded_witness (hf : FunnelFree N) (hs : isSignature N S)
    (R : Finset (FullTreeCode m)) (sub : R ⊆ S) :
    ∃ E : Finset (Step n), E.card ≤ R.card * (m * (S.card * (m - 1) + 1)) ∧
      (∀ e ∈ E, e.2.1 ∈ alphabet S) ∧
      ∃ F : Finset (FullTreeCode m), R ⊆ F ∧ F ⊆ S ∧
        ∀ D, restrictedImage N (fun e => decide (e ∈ E)) D ↔ D ∈ F := by
  exact NelpRecognition.bounded_witness hf hs R sub

theorem requirements_iff (W : Patterns A T) (S : Finset T) (s : A → Bool) :
    holds (requirements W S) s ↔ exactImage W S s := by
  exact NelpRecognition.requirements_iff W S s

theorem embedding_table (N : Network n m) (s : Step n → Bool) (D : FullTreeCode m) :
    produces (templates N) s D ↔ restrictedImage N s D := by
  exact NelpRecognition.embedding_table N s D

theorem forget_iff (a : A) (F : Formula A) (s : A → Bool) :
    holds (forget a F) s ↔ ∃ b : Bool, holds F (update s a b) := by
  exact NelpRecognition.forget_iff a F s

theorem project_iff (xs : List A) (F : Formula A) (s : A → Bool) :
    holds (project xs F) s ↔ ∃ t, outside xs s t ∧ holds F t := by
  exact NelpRecognition.project_iff xs F s

theorem realizable (W : Patterns A T) (S : Finset T) (xs : List A) (all : ∀ a, a ∈ xs) :
    holds (project xs (requirements W S)) (fun _ => false) ↔ ∃ s, exactImage W S s := by
  exact NelpRecognition.realizable W S xs all

theorem host_test (N : Network n m) (S : Finset (FullTreeCode m)) (xs : List (Step n)) :
    holds (project xs (requirements (templates N) S)) (fun _ => false) ↔
    ∃ s : Step n → Bool, outside xs (fun _ => false) s ∧
      ∀ D, restrictedImage N s D ↔ D ∈ S := by
  exact NelpRecognition.host_test N S xs

theorem recover_correct (F : Formula A) (xs : List A) (unique : xs.Nodup) (s : A → Bool)
    (h : holds (project xs F) s) :
    outside xs s (recover F xs s) ∧ holds F (recover F xs s) ∧
      ∀ t, outside xs s t → holds F t → before (recover F xs s) t xs := by
  exact NelpRecognition.recover_correct F xs unique s h

theorem chosen (W : Patterns A T) (S : Finset T) (xs : List A)
    (unique : xs.Nodup) (all : ∀ a, a ∈ xs)
    (h : holds (project xs (requirements W S)) (fun _ => false)) :
    exactImage W S (representative W S xs) ∧
    ∀ t, exactImage W S t → before (representative W S xs) t xs := by
  exact NelpRecognition.chosen W S xs unique all h

theorem unique_code (s t : A → Bool) (xs : List A) (all : ∀ a, a ∈ xs)
    (left : before s t xs) (right : before t s xs) : s = t := by
  exact NelpRecognition.unique_code s t xs all left right

theorem essential (W : Patterns A T) (S : Finset T) (xs : List A)
    (unique : xs.Nodup) (all : ∀ a, a ∈ xs)
    (h : holds (project xs (requirements W S)) (fun _ => false))
    (p : T → Finset A)
    (w : ∀ t ∈ S, (p t,t) ∈ W)
    (used : ∀ t ∈ S, ∀ a ∈ p t, representative W S xs a = true) :
    ∀ a, representative W S xs a = true ↔ ∃ t ∈ S, a ∈ p t := by
  exact NelpRecognition.essential W S xs unique all h p w used

theorem host_choice (N : Network n m) (S : Finset (FullTreeCode m)) (xs : List (Step n))
    (unique : xs.Nodup)
    (h : holds (project xs (requirements (templates N) S)) (fun _ => false)) :
    let r := representative (templates N) S xs
    outside xs (fun _ => false) r ∧ (∀ D, restrictedImage N r D ↔ D ∈ S) ∧
    ∀ t : Step n → Bool, outside xs (fun _ => false) t →
      (∀ D, restrictedImage N t D ↔ D ∈ S) → before r t xs := by
  exact NelpRecognition.host_choice N S xs unique h

theorem straddling (C : Finset A) (x : ℝ) (f g : A → ℝ)
    (low : ∃ i ∈ C, f i ≤ x) (high : ∃ i ∈ C, x ≤ f i)
    (ord : ∀ i ∈ C, ∀ j ∈ C, f i ≤ f j ↔ g i ≤ g j) :
    ∃ a ∈ C, ∃ b ∈ C, ∀ i ∈ C, signMatch (x - f i) ((g a + g b) / 2 - g i) := by
  exact NelpRecognition.straddling C x f g low high ord

theorem rational_sample (M : ℚ) (P : Finset (Form n)) (x : Fin n → ℝ) (h : inRange M x) :
    ∃ y ∈ samples M n P, ∀ u ∈ P, signMatch (value u x) (value u (liftRat y)) := by
  exact NelpRecognition.rational_sample M P x h

theorem rational_replacement (M : ℚ) (obs : Finset ℚ) (x : Fin n → ℝ)
    (h : inRange M x) (pos : ∀ i, 0 < x i) :
    ∃ y : Fin n → ℚ, (∀ i, 0 < y i) ∧
      (∀ s : Finset (Fin n), ∑ i ∈ s, y i ∈ dictionary n obs M) ∧
      (∀ s t : Finset (Fin n), (∑ i ∈ s, x i) = ∑ i ∈ t, x i ↔
        (∑ i ∈ s, y i) = ∑ i ∈ t, y i) ∧
      ∀ s : Finset (Fin n), ∀ d ∈ obs,
        (∑ i ∈ s, x i) = (d : ℝ) ↔ (∑ i ∈ s, y i) = d := by
  exact NelpRecognition.rational_replacement M obs x h pos

theorem preserve_score (M : ℚ) (obs : Finset ℚ) (x : Fin n → ℝ)
    (h : inRange M x) (pos : ∀ i, 0 < x i)
    (Y : Finset (J → ℝ)) (known : ∀ t ∈ Y, ∀ j, ∃ d ∈ obs, t j = (d : ℝ))
    (P : Finset I) (paths : I → J → Finset (Fin n)) :
    ∃ y : Fin n → ℚ, (∀ i, 0 < y i) ∧
      (∀ u ∈ allCodes P paths (liftRat y), ∀ j,
        ∃ d ∈ dictionary n obs M, u j = (d : ℝ)) ∧
      (∀ i j, x i = x j ↔ y i = y j) ∧
      Y ∩ allCodes P paths x = Y ∩ allCodes P paths (liftRat y) ∧
      loss Y (allCodes P paths x) = loss Y (allCodes P paths (liftRat y)) := by
  exact NelpRecognition.preserve_score M obs x h pos Y known P paths

theorem score_budget (Y S : Finset T) (h : loss Y S < Y.card) :
    (Y ∩ S).Nonempty ∧ S.card < 2 * Y.card := by
  exact NelpRecognition.score_budget Y S h

theorem trimming (Y S F : Finset T) (keep : Y ∩ S ⊆ F) (sub : F ⊆ S) :
    loss Y F ≤ loss Y S := by
  exact NelpRecognition.trimming Y S F keep sub

theorem fitting_budget (hf : FunnelFree N) (hs : isSignature N S)
    (Y : Finset (FullTreeCode m)) (better : loss Y S < Y.card) :
    ∃ E : Finset (Step n),
      E.card ≤ Y.card * (m * ((2 * Y.card - 1) * (m - 1) + 1)) ∧
      ∃ F : Finset (FullTreeCode m), F.Nonempty ∧ F ⊆ S ∧ loss Y F ≤ loss Y S ∧
        ∀ D, restrictedImage N (fun e => decide (e ∈ E)) D ↔ D ∈ F := by
  exact NelpRecognition.fitting_budget hf hs Y better

theorem finite_optimum {T : Type} (Y : Finset T) (ok : Finset T → Prop)
    (pool : Finset (Finset T)) (valid : ∀ s ∈ pool, ok s)
    (initial : ∃ s, ok s ∧ loss Y s < Y.card)
    (cover : ∀ s, ok s → loss Y s < Y.card → ∃ t ∈ pool, loss Y t ≤ loss Y s) :
    ∃ t ∈ pool, ok t ∧ ∀ s, ok s → loss Y t ≤ loss Y s := by
  exact NelpRecognition.finite_optimum Y ok pool valid initial cover

end NelpRecognitionChallenge
