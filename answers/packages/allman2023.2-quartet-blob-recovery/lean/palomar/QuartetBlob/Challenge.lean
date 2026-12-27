module

public import QuartetBlob.DualDefs
public import QuartetBlob.ExperimentDefs

@[expose] public section

open QuartetBlob

namespace QuartetBlobDraft

section

variable {n : ℕ}

theorem anchor_same_arc_comparison (a b x y : Gap n)
    (hd : ({a,b,x,y} : Finset (Gap n)).card = 4)
    (hs : openArc a b x ↔ openArc a b y) :
    crossing a y b x ↔
      ((openArc a b x ∧ beforeFrom a x y) ∨
       (¬ openArc a b x ∧ beforeFrom a y x)) := by
  sorry

end

section

variable {n : ℕ}

theorem circular_split_boundary (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (e : Key n) (hne : nontrivial e) :
    boundaryOracle (displayed s) e ↔ e ∈ s := by
  sorry

end

section

variable {n : ℕ}

theorem read_split_fingerprint (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) :
    fingerprintRead (displayed s) = s := by
  sorry

end

section

variable {n : ℕ}

theorem theta_switch_union (b : Theta n) :
    displayedThetaSplits b = thetaFingerprint b := by
  sorry

end

section

variable {n : ℕ}

theorem different_center_overlap (g h a b c d : Gap n) (hne : g ≠ h) :
    star g a b ∩ star h c d ⊆ {key g h} := by
  sorry

end

section

variable {n : ℕ}

theorem same_endpoint_overlap (u v : Gap n) (hlt : u < v) (g : Gap n)
    (hg : g = u ∨ g = v) :
    star g u v ∩ star g v u ⊆ {key u v} := by
  sorry

end

section

variable {n : ℕ}

theorem fingerprint_cardinality_check (chosen target : Finset (Key n)) :
    chosen.card = target.card ∧ (chosen ∩ target).card = target.card ↔ chosen = target := by
  sorry

end

section

variable {n : ℕ}

theorem exact_quartet_fingerprint_equivalence (s t : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (ht : ∀ e ∈ t, nontrivial e) :
    (∀ a b c d, displayed s a b c d ↔ displayed t a b c d) ↔ s = t := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem dual_is_tree (p : Polygon n P k) :
    (∀ v, ¬linked P v v) ∧ (∀ x y, linked P x y → linked P y x) ∧
    (∀ v, Relation.ReflTransGen (linked P) none v) ∧
    (∀ e x y, afterCut P e x y ↔ linked P x y ∧ ¬edgeOf P e x y) ∧
    ∀ e, ¬Relation.ReflTransGen (afterCut P e) (some e) (parentOf P e) := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem binary_dual (h : Polygon n P k) (v : Vertex P) :
    (∃ u, ∀ x, linked P v x ↔ x = u) ∨
    (∃ u w z, u ≠ w ∧ w ≠ z ∧ u ≠ z ∧
      ∀ x, linked P v x ↔ x = u ∨ x = w ∨ x = z) := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem distinct_labels (p : Polygon n P k) (w : Switch) :
    Function.Injective (fun x : Gap n => leafAt P w x) := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem leaf_labels (h : Polygon n P k) (w : Switch) (x : Gap n) :
    ∃ u, ∀ y, linked P (leafAt P w x) y ↔ y = u := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem dual_cut (p : Polygon n P k) (e : Side P) (w : Switch) (x : Gap n) :
    rootSide P e (leafAt P w x) ↔ ¬coversCopy w e.val x := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b k : ℕ} {P : Drawing}

theorem quartet_by_cuts (p : Polygon n P k) (w : Switch) (x y z t : Gap n) :
    treeQuartet P w x y z t ↔ copyQuartet P w x y z t := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b c i k j : ℕ} {L R P : Drawing}

theorem hybrid_count {P : Drawing} {k : ℕ} (p : Polygon n P k) :
    n + (hybrids P).card = k + 1 := by
  sorry

end

section

variable {n : ℕ}
variable {t i j : ℕ}
variable [NeZero n]

theorem copy_projection {P : Drawing} {k : ℕ} (hP : Polygon n P k) (w : Switch)
    {a b c d : Gap n} (p : Spaced a b c d) :
    copyQuartet P w a b c d ↔ displayed (imageAt n w P) a b c d := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b c j k : ℕ} {P L R : Drawing}
variable [NeZero n]

theorem projection_support (P : Drawing) (a b c d : Gap n) :
    fromChoices P a b c d ↔ displayed (imageSet n P) a b c d := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n]

theorem switching_resolves {P : Drawing} {k : ℕ} (hP : Polygon n P k)
    (w : Switch) {a b c d : Gap n} (p : Turn a b c d) :
    ∃ e ∈ imageAt n w P, separates e a b c d ∨ separates e a d c b := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n]

theorem avoid_one_split {P : Drawing} {k : ℕ} (hP : Polygon n P k) (e : Key n) :
    ∃ w : Switch, e ∉ imageAt n w P := by
  sorry

end

section

variable {n : ℕ}
variable {s : Support n} {a b c d : Gap n}
variable [NeZero n]

theorem polygon_robust {P : Drawing} {k : ℕ} (hP : Polygon n P k) :
    Robust (imageSet n P) := by
  sorry

end

section

variable {n : ℕ}
variable {s : Support n} {a b c d : Gap n}

theorem circular_neighbors (s : Support n) (rob : Robust s) (a c : Gap n) :
    neighbors (displayed s) a c ↔ Near a c := by
  sorry

end

section

variable {n : ℕ}
variable {s : Support n} {a b c d : Gap n}
variable [NeZero n]

theorem polygon_order {P : Drawing} {k : ℕ} (hP : Polygon n P k) (a c : Gap n) :
    neighbors (fromChoices P) a c ↔ Near a c := by
  sorry

end

section

variable {n : ℕ}
variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

theorem labeled_order (h : Layout q index P) : Compatible q index := by
  sorry

end

section

variable {n : ℕ}
variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

theorem tree_order (p : TreeLayout q index P) : Compatible q index := by
  sorry

end

section

variable {n : ℕ}
variable {a b c cap : ℕ} [NeZero n] {L R : Entry}

theorem score_recurrence (bn : b < 2*n) (l : Region cap a c L.1 L.2)
    (r : Region cap c b R.1 R.2) :
    (imageSet n (merge a b L R).1).card + (mask n a c L).card + (mask n c b R).card =
    (imageSet n L.1).card + (imageSet n R.1).card + (shared n a c b L R).card := by
  sorry

end

section

variable {n : ℕ}
variable {a b c cap : ℕ} [NeZero n] {L R : Entry}

theorem mask_recurrence (bn : b < 2*n) (l : Region cap a c L.1 L.2)
    (r : Region cap c b R.1 R.2) :
    mask n a b (merge a b L R) = shared n a c b L R ∩ wall n a b := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n] {a b c : ℕ} {B : Finset Entry} {P Q R : Entry}

theorem bounded_states (ha : a < 2*n) (hb : b < 2*n) (B : Finset Entry) :
    (keep n a b B).card ≤ 16 := by
  sorry

end

section

variable {n : ℕ}
variable {cap a b c fuel : ℕ} {P L R : Entry} {C : Chart}
variable [NeZero n] {T : Support n}

theorem chart_dominates (bn : b < 2*n) (len : b ≤ a + fuel)
    (h : Accept cap a b T P) :
    ∃ Q ∈ chart cap T fuel a b, Replaces n a b Q P := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n] {q : Oracle (Gap n)} {P : Entry}

theorem input_readout (h : Realizes q P) : fingerprintRead q = imageSet n P.1 := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n] {q : Oracle (Gap n)} {P : Entry}

theorem recovery_sound (hn : 4 ≤ n) (h : recover q = some P) :
    Realizes q P ∧ ∀ R, Realizes q R → P.2 ≤ R.2 := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n] {q : Oracle (Gap n)} {P : Entry}

theorem recovery_complete (hn : 4 ≤ n) (q : Oracle (Gap n)) :
    (∃ P, recover q = some P) ↔ ∃ P, Realizes q P := by
  sorry

end

section

variable {n : ℕ}
variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

theorem labeled_recovery (hn : 4 ≤ n) (q : Oracle X) (index : Gap n ≃ X) :
    (∃ P, recover (Numbered q index) = some P) ↔ ∃ P, Layout q index P := by
  sorry

end

section

variable {n : ℕ}
variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

theorem minimum_hybrids (hn : 4 ≤ n) (h : recover (Numbered q index) = some P) :
    Layout q index P ∧ ∀ R, Layout q index R → (hybrids P.1).card ≤ (hybrids R.1).card := by
  sorry

end

section

variable {n : ℕ}
variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

theorem tree_reconstruction (hn : 4 ≤ n) (q : Oracle X) (index : Gap n ≃ X) :
    ((∃ P, recover (Numbered q index) = some P) ↔ ∃ P, TreeLayout q index P) ∧
    (∀ P, recover (Numbered q index) = some P →
      TreeLayout q index P ∧ Compatible q index ∧
      ∀ R, TreeLayout q index R → (hybrids P.1).card ≤ (hybrids R.1).card) := by
  sorry

end

section

variable {n : ℕ}
variable [NeZero n]

theorem every_hybrid_set (hn : 4 ≤ n) (H : Finset ℕ) (root : 0 ∈ H) (inside : ∀ i ∈ H, i < n) :
    ∃ P k, Polygon n P k ∧ hybrids P = H ∧
      ∀ w, imageAt n w P = cycleSplits (pos n (lift w 1)) := by
  sorry

end

section

variable {m : ℕ}

theorem threshold_support {t : ℝ} {p S : Triple} (sep : Margin p m t)
    (stable : Stable p S m t) (j : Fin 3) :
    Inferred t S j ↔ AboveMin p j := by
  sorry

end

section

variable {m : ℕ}
variable {I Ω : Type} [Fintype Ω] {D : Sample I Ω m} {w : Ω → ℝ} {p : I → Triple}
variable [Fintype I]

theorem finite_support_bound {t : ℝ} (law : LocusLaw w D p) (ht : 0 ≤ t)
    (sep : ∀ i, Margin (p i) m t) :
    3 * t^2 * errorMass w D p t ≤ 4 * (m:ℝ) * Fintype.card I := by
  sorry

end

section

variable {m : ℕ}

theorem trial_normalized (m : ℕ) (t : ℝ) :
    (∑ sample : Fin m → Bool, trialMass t sample) = 1 := by
  sorry

end

section

variable {m : ℕ}
variable {n : ℕ} [NeZero n]

theorem no_uniform_recovery (hn : 5 ≤ n) (est : Estimator n m) (t : ℝ)
    (ht : 0 < t) (htu : t < 1) : ∃ which, (1-t)^m ≤ supportRisk est which t := by
  sorry

end

section

variable {n k a b cap : ℕ} [NeZero n] {P : Drawing}

theorem linear_keys (hn : 4 ≤ n) (h : Polygon n P k) :
    (imageSet n P).card + 12 ≤ 4 * (n + (hybrids P).card) ∧
    (imageSet n P).card + 12 ≤ 8*n := by
  sorry

end

section

variable {n k a b cap : ℕ} [NeZero n] {P : Drawing}
variable {Ω : Type} [Fintype Ω] {m : ℕ}

theorem support_upper (hn : 4 ≤ n) (h : Polygon n P k)
    (m : ℕ) (wt : Ω → ℝ) (pos : ∀ x, 0 ≤ wt x) (total : ∑ x, wt x = 1)
    (D : Ω → Support n) (ok : ∀ x, D x ⊆ imageSet n P)
    (t : ℝ) (hi : t ≤ 1)
    (prob : ∀ e ∈ imageSet n P, t ≤ ∑ x, if e ∈ D x then wt x else 0) :
    (∑ sample : Fin m → Ω, if Finset.univ.biUnion (fun j => D (sample j)) = imageSet n P then
       0 else ∏ j, wt (sample j)) ≤ 8 * (n:ℝ) * (1-t)^m := by
  sorry

end

section

variable {q i n m cap k : ℕ} {P : Drawing} {b : ℕ → Bool}
variable [NeZero n]

theorem flip_family (q n : ℕ) [NeZero n] (p : 0 < q) (h : 2*q+3 ≤ n ∧ n ≤ 2*q+4) :
    ∃ F : (ℕ → Bool) → Drawing,
      (∀ b, Polygon n (F b) (q+n) ∧ hybrids (F b) = ears q) ∧
      (∀ b i, i < q → ∀ w, privateKey n i ∈ imageAt n w (F b) ↔
           b i = true ∧ w (handle i) = true) ∧
      (∀ b c w, (∀ i < q, w (handle i) = true → b i = c i) →
          imageAt n w (F b) = imageAt n w (F c)) ∧
      (∀ b, ∀ e ∈ imageSet n (F b),
        (∃ i < q, ∀ z : Switch, z (handle i) = true → e ∈ imageAt n z (F b)) ∨
        (∃ i < q, ∃ o : Bool, ∀ z : Switch, z 1 = o → z (handle i) = false →
          e ∈ imageAt n z (F b))) := by
  sorry

end

section

variable {q m : ℕ}

theorem revelation_bound (q m : ℕ) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (g : (Fin q → Fin m → Bool) → (Fin q → Bool) → (Fin q → Bool) → ℝ)
    (pos : ∀ w a b, 0 ≤ g w a b) (cap : ∀ w a, ∑ b, g w a b ≤ 1) :
    (∑ w : Fin q → Fin m → Bool, historyMass t w) = 1 ∧
    ∃ b, ∑ w, historyMass t w * g w (answers w b) b ≤ (1 - (1-t)^m/2)^q := by
  sorry

end

section

variable {q m n : ℕ} [NeZero n]

theorem sample_lower (p : 0 < q) (size : 2*q+3 ≤ n ∧ n ≤ 2*q+4)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (Ω : Type) [Fintype Ω] (wt : Ω → ℝ)
    (pos : ∀ x, 0 ≤ wt x) (total : ∑ x, wt x = 1)
    (choices : Ω → (Fin q → Fin m → Bool) → Fin m → Switch)
    (localLaw : ∀ x w j (i : Fin q), choices x w j (handle i.val) = w i j)
    (guess : (Fin m → Support n) → Support n → ℝ)
    (nonneg : ∀ row s, 0 ≤ guess row s) (sub : ∀ row, ∑ s, guess row s ≤ 1) :
    ∃ P, Polygon n P (q+n) ∧ hybrids P = ears q ∧
      (∀ e ∈ imageSet n P,
        (∃ i < q, ∀ z : Switch, z (handle i) = true → e ∈ imageAt n z P) ∨
        (∃ i < q, ∃ o : Bool, ∀ z : Switch, z 1 = o → z (handle i) = false →
          e ∈ imageAt n z P)) ∧
      ∑ w, historyMass t w * ∑ x, wt x *
        guess (fun j => imageAt n (choices x w j) P) (imageSet n P) ≤
          (1 - (1-t)^m/2)^q := by
  sorry

end

end QuartetBlobDraft
