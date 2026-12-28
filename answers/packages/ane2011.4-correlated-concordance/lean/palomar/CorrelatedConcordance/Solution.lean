import CorrelatedConcordance.Cost

set_option autoImplicit false

namespace CorrelatedConcordanceChallenge

open CorrelatedConcordance

theorem histories_permutation {ι : Type*} [DecidableEq ι]
    {fs gs : List (TaggedFactor ι)} (hp : fs.Perm gs) (h : (ι → ℕ) → ℝ) :
    histories fs h = histories gs h := by
  exact CorrelatedConcordance.histories_permutation hp h

theorem terminal_product (bs : List Block) (f : ℕ → ℝ) (c : ℕ → ℕ) :
    terminal bs f c = numerator bs c * f (totalCount bs.length c) := by
  exact CorrelatedConcordance.terminal_product bs f c

theorem grouped_histories_bridge (bs : List Block) (f : ℕ → ℝ) :
    histories (groupedTagged bs) (terminal bs f) (fun _ => 0) =
      blockHistories bs f := by
  exact CorrelatedConcordance.grouped_histories_bridge bs f

theorem chronological_compression (fs : List (TaggedFactor ℕ)) (bs : List Block)
    (hgroup : fs.Perm (groupedTagged bs)) (A : ℝ) :
    histories fs (fun c => numerator bs c / rising A (totalCount bs.length c))
        (fun _ => 0) = weight (compiled bs) (fun n => 1 / rising A n) := by
  exact CorrelatedConcordance.chronological_compression fs bs hgroup A

theorem choices_compression (fs : List Factor) (f : ℕ → ℝ) :
    choices fs f = weight (choicePoly fs) f := by
  exact CorrelatedConcordance.choices_compression fs f

theorem block_histories_compression (bs : List Block) (f : ℕ → ℝ) :
    blockHistories bs f = weight (compiled bs) f := by
  exact CorrelatedConcordance.block_histories_compression bs f

theorem evidence_compression (bs : List Block) (A : ℝ) :
    evidence bs A = weight (compiled bs) (fun n => 1 / rising A n) := by
  exact CorrelatedConcordance.evidence_compression bs A

theorem joint_compression (cs ds : List Block) (h : ℕ → ℕ → ℝ) :
    jointHistories cs ds h =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b => h a b)) := by
  exact CorrelatedConcordance.joint_compression cs ds h

theorem clade_moment_compression (cs ds : List Block) (ac ad : ℝ) (p q : ℕ) :
    cladeMoment cs ds ac ad p q =
      weight (compiled cs) (fun a => weight (compiled ds) (fun b =>
        betaMoment (ac + a) (ad + b) p q / rising (ac + ad) (a + b))) := by
  exact CorrelatedConcordance.clade_moment_compression cs ds ac ad p q

theorem rising_add (a : ℝ) (n m : ℕ) :
    rising a (n + m) = rising a n * rising (a + n) m := by
  exact CorrelatedConcordance.rising_add a n m

theorem clade_zero_moment (cs ds : List Block) (ac ad : ℝ) :
    cladeMoment cs ds ac ad 0 0 =
      jointHistories cs ds (fun a b => 1 / rising (ac + ad) (a + b)) := by
  exact CorrelatedConcordance.clade_zero_moment cs ds ac ad

theorem compiled_nonnegative (bs : List Block) (h : ∀ b ∈ bs, ValidBlock b) :
    NonnegativeCoeffs (compiled bs) := by
  exact CorrelatedConcordance.compiled_nonnegative bs h

theorem clade_weight_nonnegative (cs ds : List Block)
    (hc : ∀ b ∈ cs, ValidBlock b) (hd : ∀ b ∈ ds, ValidBlock b)
    (A Z : ℝ) (hA : 0 < A) (hZ : 0 < Z) (a b : ℕ) :
    0 ≤ cladeWeight cs ds A Z a b := by
  exact CorrelatedConcordance.clade_weight_nonnegative cs ds hc hd A Z hA hZ a b

theorem clade_weights_sum (cs ds : List Block) (A : ℝ)
    (hZ : jointHistories cs ds (fun a b => 1 / rising A (a + b)) ≠ 0) :
    let Z := jointHistories cs ds (fun a b => 1 / rising A (a + b))
    ∑ a ∈ Finset.range (compiled cs).length,
      ∑ b ∈ Finset.range (compiled ds).length, cladeWeight cs ds A Z a b = 1 := by
  exact CorrelatedConcordance.clade_weights_sum cs ds A hZ

theorem independent_evidence (ns : List (ℝ × ℕ)) (A : ℝ) :
    evidence (ns.map (fun b => forcedBlock b.1 b.2)) A =
      (ns.map (fun b => rising b.1 b.2)).prod /
        rising A ((ns.map Prod.snd).sum) := by
  exact CorrelatedConcordance.independent_evidence ns A

theorem refresh_semigroup {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r s : ℝ) (f : ι → ℝ) :
    refreshAction π r (refreshAction π s f) = refreshAction π (r * s) f := by
  exact CorrelatedConcordance.refresh_semigroup π hπ r s f

theorem average_refresh {ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hπ : ∑ i, π i = 1) (r : ℝ) (f : ι → ℝ) :
    average π (refreshAction π r f) = average π f := by
  exact CorrelatedConcordance.average_refresh π hπ r f

theorem refresh_clade_covariance (q r : ℝ) :
    q * (r + (1 - r) * q) - q ^ 2 = r * q * (1 - q) := by
  exact CorrelatedConcordance.refresh_clade_covariance q r

theorem integrated_clade_covariance (q A r : ℝ) (hA : A + 1 ≠ 0) :
    r * q + (1 - r) * (q ^ 2 + q * (1 - q) / (A + 1)) - q ^ 2 =
      q * (1 - q) * (1 + A * r) / (A + 1) := by
  exact CorrelatedConcordance.integrated_clade_covariance q A r hA

theorem choicePoly_length (fs : List Factor) :
    (choicePoly fs).length = fs.length + 1 := by
  exact CorrelatedConcordance.choicePoly_length fs

theorem compiled_length (bs : List Block) :
    (compiled bs).length = (degrees bs).sum + 1 := by
  exact CorrelatedConcordance.compiled_length bs

theorem pmul_ops_bound (p q : List ℝ) : pmulOps p q ≤ 2 * p.length * q.length := by
  exact CorrelatedConcordance.pmul_ops_bound p q

theorem compiled_ops_bound (bs : List Block) :
    compiledOps bs ≤ 8 * (((degrees bs).map (· + 1)).sum)^2 := by
  exact CorrelatedConcordance.compiled_ops_bound bs

theorem compiled_ops_quadratic (bs : List Block)
    (h : ∀ b ∈ bs, 1 ≤ b.factors.length) :
    compiledOps bs ≤ 32 * (degrees bs).sum^2 := by
  exact CorrelatedConcordance.compiled_ops_quadratic bs h

end CorrelatedConcordanceChallenge
