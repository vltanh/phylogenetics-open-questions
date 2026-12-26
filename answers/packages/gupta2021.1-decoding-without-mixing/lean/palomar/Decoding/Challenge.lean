module
public import Decoding.Model
public import Decoding.Given
public import Decoding.DiagnosticsDef
public section

namespace DecodingChallenge
open Decoding
open scoped BigOperators

section
open Decoding
theorem majorityDecoder {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (B : Alignment X)
    (good : ∀ s ∈ samples, WellFormed rows s) (feas : SupportedPath rows samples B)
    (major : ∀ x, 1/2 < frequency samples (columnAt B x)) :
    IsDecoder rows samples B ∧ ∀ A, IsDecoder rows samples A → mismatch A B = 0 := by
  sorry
end

section
open Decoding
theorem modalCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ} {rows : Rows X n}
    {samples : List (Alignment X)} {A B : Alignment X}
    (good : ∀ s ∈ samples, WellFormed rows s)
    (ha : WellFormed rows A) (hb : WellFormed rows B) (γ : ℝ) (positive : 0 < γ) :
    (mismatch A B : ℝ) ≤ (unsupported samples B γ : ℝ) + modalGap samples A / (2*γ) := by
  sorry
end

section
open Decoding
theorem pairIncidences {X : Type} [DecidableEq X] [Fintype X] {n : ℕ} {rows : Rows X n}
    (A : Alignment X) {B : Alignment X} (hb : WellFormed rows B) :
    missingPairs A B ≤
      (↑(∑ x ∈ Finset.univ.filter (fun x => columnAt A x ≠ columnAt B x),
        ((columnAt B x).card - 1)) : ℝ) / 2 ∧
    missingPairs A B ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 := by
  sorry
end

section
open Decoding
theorem missingSharp :
    ∃ (rows : Rows (Fin 2) 2) (samples : List (Alignment (Fin 2))) (A B : Alignment (Fin 2)),
      samples ≠ [] ∧ (∀ s ∈ samples, WellFormed rows s) ∧ WellFormed rows B ∧
      ¬ SupportedPath rows samples B ∧ IsDecoder rows samples A ∧
      mismatch A B = 2 ∧ risk samples B = 1 := by
  sorry
end

section
open Decoding
theorem bareSharp :
    ∃ (rows : Rows (Fin 6) 6) (bank : List (Alignment (Fin 6))) (a b : Alignment (Fin 6)),
      bank ≠ [] ∧ (∀ s ∈ bank, WellFormed rows s) ∧ WellFormed rows b ∧
      (∀ t, SupportedPath rows bank t → 0 < mismatch t b) ∧ IsDecoder rows bank a ∧
      mismatch a b = 6 ∧ risk bank b = 3 := by
  sorry
end

section
open Decoding
theorem matchedPath {b : ℕ} (blocks : 1 ≤ b) (bits : List (Fin b → Bool))
    (h : ∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) :
    let trace := bits.map asAlignment
    let B := asAlignment (fun _ : Fin b => true)
    IsDecoder (blockRows b) trace B ∧
    ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0 := by
  sorry
end

section
open Decoding
theorem stationaryScalarESS (m : ℕ) (δ : ℝ) (positive : 0 < δ) (small : δ < 1/2) :
    act δ = (1-δ)/δ ∧ ess m δ = (m : ℝ)*δ/(1-δ) := by
  sorry
end

section
open Decoding
theorem conditionalSuccess (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    1 - (b : ℝ) * (4801/4900 : ℝ)^zs.length ≤ mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem alignmentTVStrong (b m : ℕ) (δ : ℝ) (small : δ ≤ 1/2) :
    (1-2*δ)^m/2 * (1 - (187/200 : ℝ)^b) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  sorry
end

section
open Decoding
theorem alignmentTV (b m : ℕ) (δ : ℝ) (blocks : 1 ≤ b)
    (positive : 0 < δ) (small : δ < 1/2) :
    (1-2*δ)^m/2 * (1 - 2 * Real.exp (-9*(b : ℝ)/200)) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  sorry
end

section
open Decoding
theorem scoreCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (candidate : WellFormed rows A) :
    (mismatch A B : ℝ) ≤ 2 * (risk samples B +
      ((samples.map (score samples)).sum / samples.length) - score samples A) := by
  sorry
end

section
open Decoding
theorem sharpTrace {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (decoded : IsDecoder rows samples A) :
    (mismatch A B : ℝ) ≤ 2 * risk samples B := by
  sorry
end

section
open Decoding
theorem traceCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (decoded : IsDecoder rows samples A)
    (γ : ℝ) (positive : 0 < γ) (small : γ ≤ 1/2) :
    (mismatch A B : ℝ) ≤
      min (3 * risk samples B) ((unsupported samples B γ : ℝ) + modalGap samples A / (2*γ)) ∧
    (SupportedPath rows samples B → (mismatch A B : ℝ) ≤ 2 * risk samples B) ∧
    missingPairs A B ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 ∧
    missingPairs B A ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 := by
  sorry
end

section
open Decoding
theorem decoderGeometric (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * (49/50 : ℝ)^m ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem decoderSuccess (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem pulseLag (s j : ℕ) (hj : j ≤ 4*s) :
    pulseCorrelation s j = (20*(s : ℝ) - 5*j) / (20*s-j) := by
  sorry
end

section
open Decoding
theorem pulseThreshold (s j : ℕ) (hj : j < 4*s) :
    (1 : ℝ)/(100*(20*s)) < (20*(s : ℝ)-5*j)/(20*s-j) := by
  sorry
end

section
open Decoding
theorem pulseZero (s : ℕ) : (20*(s : ℝ)-5*(4*s))/(20*s-4*s) = 0 := by
  sorry
end

section
open Decoding
theorem pulseBounds (s : ℕ) (pos : 1 ≤ s) :
    4*(s : ℝ) < pulseTime s ∧ pulseTime s < 5*s - 1/4 := by
  sorry
end

section
open Decoding
theorem pulseESS (s : ℕ) (pos : 1 ≤ s) :
    4 < 20*(s : ℝ)/pulseTime s ∧ 20*(s : ℝ)/pulseTime s < 5 := by
  sorry
end

section
open Decoding
theorem exactDecoderIff {b : ℕ} (blocks : 1 ≤ b) (bits : List (Fin b → Bool)) :
    (let trace := bits.map asAlignment
     let B := asAlignment (fun _ : Fin b => true)
     IsDecoder (blockRows b) trace B ∧
       ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) ↔
      ∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length := by
  sorry
end

section
open Decoding
theorem exactSuccess (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) =
      (blockWin zs)^b := by
  sorry
end

section
open Decoding
theorem blockWinTail (zs : List Bool) :
    blockWin zs = blockTail zs (zs.length / 2 + 1) := by
  sorry
end

section
open Decoding
theorem blockTailBase (k : ℕ) : blockTail [] k = if k = 0 then 1 else 0 := by
  sorry
end

section
open Decoding
theorem blockTailStep (z : Bool) (zs : List Bool) (k : ℕ) :
    blockTail (z :: zs) k = matchProb z * blockTail zs (k-1) +
      (1-matchProb z) * blockTail zs k := by
  sorry
end

section
open Decoding
theorem worstHistory (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    (blockWin (List.replicate zs.length true))^b ≤ mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem historyTilt (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) (r : ℝ) (hr : 1 ≤ r) :
    1 - (b:ℝ) * (zs.map (fun z => matchProb z/r + (1-matchProb z)*r)).prod ≤
      mass (fixedTrace b zs) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin b => true)
        IsDecoder (blockRows b) trace B ∧
        ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem traceMixture (b m : ℕ) (δ : ℝ) (start : Bool) (f : List (Fin b → Bool) → ℝ) :
    mean (traceLaw b δ m start) f =
      mean (modeHistory δ m start) (fun zs => mean (fixedTrace b zs) f) := by
  sorry
end

section
open Decoding
theorem markovExact (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) :
    mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) =
      mean (modeHistory δ m start) (fun zs => blockWin zs ^ b) := by
  sorry
end

section
open Decoding
theorem markovUniform (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    1 - (b : ℝ) * (4801/4900 : ℝ)^m ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem detailedBalance (b : ℕ) (δ : ℝ) (z y : Bool) (x u : Fin b → Bool) :
    (1/2) * mass (blockLaw b z) (· = x) * mass (step δ z) (· = y) *
      mass (blockLaw b y) (· = u) =
    (1/2) * mass (blockLaw b y) (· = u) * mass (step δ y) (· = z) *
      mass (blockLaw b z) (· = x) := by
  sorry
end

section
open Decoding
theorem pulseModesIndex (s : ℕ) : (pulseModes s).length = 20*s ∧
    ∀ i (h : i < (pulseModes s).length), (pulseModes s)[i] = pulse s i := by
  sorry
end

section
open Decoding
theorem pulseProbability (s : ℕ) (δ : ℝ) (hs : 1 ≤ s) :
    mass (modeHistory δ (20*s) false) (· = pulseModes s) = δ^2 * (1-δ)^(20*s-2) := by
  sorry
end

section
open Decoding
theorem pulseSuccess (b s : ℕ) (blocks : 1 ≤ b) :
    1 - (b:ℝ) * (143/200 : ℝ)^(10*s) ≤
      mass (fixedTrace b (pulseModes s)) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin b => true)
        IsDecoder (blockRows b) trace B ∧
        ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry
end

section
open Decoding
theorem finitePulseSuccess :
    (99999/100000 : ℝ) <
      mass (fixedTrace 900 (pulseModes 6)) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin 900 => true)
        IsDecoder (blockRows 900) trace B ∧
        ∀ A, IsDecoder (blockRows 900) trace A → mismatch A B = 0) := by
  sorry
end

end DecodingChallenge
