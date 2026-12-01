import NNISearch.Main

namespace NNISearchChallenge
open NNISearch
open scoped BigOperators

theorem witness_incompatibility :
    ∀ i : Fin 8, ∀ b : Bool, b ∈ destroyed i →
      ¬ Compatible (marker b) (witness i) := by
  exact NNISearch.witness_incompatibility

theorem compatible_image_iff (f : ℕ → ℕ) (hf : Function.Injective f)
    (a b : Finset ℕ) :
    Compatible (a.image f) (b.image f) ↔ Compatible a b := by
  exact NNISearch.compatible_image_iff f hf a b

theorem witnessed_marker_absent (f : ℕ → ℕ) (hf : Function.Injective f)
    (family : Finset (Finset ℕ)) (hfamily : CompatibleFamily family)
    (i : Fin 8) (hw : (witness i).image f ∈ family)
    (b : Bool) (hb : b ∈ destroyed i) : (marker b).image f ∉ family := by
  exact NNISearch.witnessed_marker_absent f hf family hfamily i hw b hb

theorem missing_one_step {α : Type*} [DecidableEq α]
    (m a b : Finset α) (h : OneReplace a b) : missing m b ≤ missing m a + 1 := by
  exact NNISearch.missing_one_step m a b h

theorem missing_path_bound {α : Type*} [DecidableEq α]
    {k : ℕ} {a b : Finset α} (h : EditPath k a b) (m : Finset α) :
    missing m b ≤ missing m a + k := by
  exact NNISearch.missing_path_bound h m

theorem marker_path_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (mark : ι → α) (hinj : Function.Injective mark) (lost : Finset ι)
    {k : ℕ} {a b : Finset α} (hp : EditPath k a b)
    (hin : ∀ i ∈ lost, mark i ∈ a) (hout : ∀ i ∈ lost, mark i ∉ b) :
    lost.card ≤ k := by
  exact NNISearch.marker_path_bound mark hinj lost hp hin hout

theorem block_valid {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (block x y).Valid := by
  exact NNISearch.block_valid hx hy

theorem block_first_event_identity (x y : ℝ) :
    (block x y).one = 4 * (x ^ 2 * (1 - y) ^ 2 / 18) ∧
    (block x y).two = 4 * (x ^ 2 * (1 - y ^ 2) / 6) := by
  exact NNISearch.block_first_event_identity x y

theorem distribution_pgf (bs : List Block) (z : ℝ) :
    pgf (distribution bs) z = productFactor bs z := by
  exact NNISearch.distribution_pgf bs z

theorem coefficient_correct (bs : List Block) (k : ℕ) :
    coefficient bs k = massAt (distribution bs) k := by
  exact NNISearch.coefficient_correct bs k

theorem cdf_coefficients (bs : List Block) (k : ℕ) :
    cdf (distribution bs) k = ∑ j ∈ Finset.range (k + 1), coefficient bs j := by
  exact NNISearch.cdf_coefficients bs k

theorem distribution_nonnegative (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : Nonnegative (distribution bs) := by
  exact NNISearch.distribution_nonnegative bs h

theorem distribution_normalized (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : pgf (distribution bs) 1 = 1 := by
  exact NNISearch.distribution_normalized bs h

theorem cdf_pgf_bound (p : Law) (hp : Nonnegative p) (k : ℕ)
    {z : ℝ} (hz : 0 < z ∧ z ≤ 1) : z ^ k * cdf p k ≤ pgf p z := by
  exact NNISearch.cdf_pgf_bound p hp k hz

theorem half_tail_bound (bs : List Block) (h : ∀ b ∈ bs, b.Valid) (k : ℕ) :
    cdf (distribution bs) k ≤ 2 ^ k * productFactor bs (1 / 2) := by
  exact NNISearch.half_tail_bound bs h k

theorem explicit_constants :
    factor explicitBlock (1 / 2) = 780665332223 / 2000000000000 ∧
    beta = 475767400508642888542421866752173567 /
      500000000000000000000000000000000000 ∧ 0 < beta ∧ beta < 1 := by
  exact NNISearch.explicit_constants

theorem linear_radius_bound (r : ℕ) :
    cdf (distribution (List.replicate (3 * r) explicitBlock)) (4 * r) ≤ beta ^ r := by
  exact NNISearch.linear_radius_bound r

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (event : ι → Ω → Prop)
    [DecidablePred (fun a => ∃ i, event i a)] [∀ i, DecidablePred (event i)]
    (c : ℝ) (hc : ∀ i, (∑ a, if event i a then w a else 0) ≤ c) :
    (∑ a, if ∃ i, event i a then w a else 0) ≤ Fintype.card ι * c := by
  exact NNISearch.finite_union_bound w hw event c hc

theorem lower_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (lower distance : Ω → ℕ)
    (h : ∀ a, lower a ≤ distance a) (k : ℕ) :
    (∑ a, if distance a ≤ k then w a else 0) ≤
      ∑ a, if lower a ≤ k then w a else 0 := by
  exact NNISearch.lower_score_bound w hw lower distance h k

theorem mode_persists (p q g ε : ℝ)
    (hgap : g ≤ p - q) (hε : 0 ≤ ε) (hsmall : 4 * ε ≤ g)
    (p' q' : ℝ) (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) :
    g / 2 ≤ p' - q' := by
  exact NNISearch.mode_persists p q g ε hgap hε hsmall p' q' hp hq

end NNISearchChallenge
