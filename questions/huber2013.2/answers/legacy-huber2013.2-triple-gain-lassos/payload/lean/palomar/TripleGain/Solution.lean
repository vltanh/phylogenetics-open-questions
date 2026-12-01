import TripleGain.Main
import TripleGain.LiteralTrees

namespace TripleGainChallenge

open TripleGain

variable {V E : Type*} {S : System V E}
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem kernel_iff (F : Forest S) (z : V → ℝ) :
    S.Kernel z ↔
      (∀ v, z v = F.scale v * z (F.root v)) ∧ F.RootAdmissible z := by
  exact TripleGain.kernel_iff F z

theorem injective_iff_anchored (F : Forest S) :
    Function.Injective S.eval ↔ F.Anchored := by
  exact TripleGain.injective_iff_anchored F

theorem equal_observations_iff (F : Forest S) (h h₀ : V → ℝ) :
    S.eval h = S.eval h₀ ↔
      ∃ t : V → ℝ, F.RootAdmissible t ∧
        ∀ v, h v = h₀ v + F.scale v * t (F.root v) := by
  exact TripleGain.equal_observations_iff F h h₀

theorem literal_base_injective :
    Function.Injective (fun h : Fin 4 → ℝ =>
      fun i : Fin 4 => cutValue (baseCuts h) (observedTriple i)) := by
  exact TripleGain.literal_base_injective

theorem literal_counterexample :
    BinaryHierarchy baseHierarchy ∧ BinaryHierarchy alternateHierarchy ∧
    baseHierarchy ≠ alternateHierarchy ∧
    (∀ e ∈ baseCuts baseHeights, 0 < e.2) ∧
    (∀ e ∈ alternateCuts alternateHeights, 0 < e.2) ∧
    (∀ i : Fin 4, cutValue (baseCuts baseHeights) (observedTriple i) =
      cutValue (alternateCuts alternateHeights) (observedTriple i)) := by
  exact TripleGain.literal_counterexample

theorem anchor_padding [Fintype X] (es : Cuts X) (fs : Cuts Y)
    (S : Finset X) (B : Finset Y) (hS : S.Nonempty) (hB : B.Nonempty)
    (H r : ℝ) :
    cutValue (liftLeft es ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-r)]) (selected S B) =
      rootedValue es S + rootedValue fs B + H-r := by
  exact TripleGain.anchor_padding es fs S B hS hB H r

theorem padded_counterexample (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (H : ℝ) (i : Fin 4) :
    cutValue (liftLeft (baseCuts baseHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-baseHeights 3)])
      (selected (observedTriple i) B) =
    cutValue (liftLeft (alternateCuts alternateHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-alternateHeights 3)])
      (selected (observedTriple i) B) := by
  exact TripleGain.padded_counterexample fs B hB H i

theorem padded_calibrated_injective {C D : Type*} (calibrate : C → D)
    (hcal : Function.Injective calibrate) (rootHeight : C → ℝ)
    (anchorCuts : C → Cuts Y) (B : Finset Y) (hB : B.Nonempty) :
    Function.Injective (fun x : C × (Fin 4 → ℝ) =>
      (calibrate x.1, fun i : Fin 4 =>
        cutValue (liftLeft (baseCuts x.2) ++ liftRight (anchorCuts x.1) ++
          [(Finset.univ.image Sum.inl, rootHeight x.1-x.2 3)])
          (selected (observedTriple i) B))) := by
  exact TripleGain.padded_calibrated_injective calibrate hcal rootHeight anchorCuts B hB

end TripleGainChallenge
