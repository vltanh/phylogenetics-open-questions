module
public import AlignmentScores.Limits
public import AlignmentScores.Transfer

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

open Filter
section
variable {n : ℕ}

private lemma same_source (hn : 4 ≤ n) (c b : ℝ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (sum : c+b ≤ 1) (m : ℕ) :
    (mixture hn c b m).original = List.replicate (m+n) (constCol 2) := by
  have eq (p : Shift n) (j) :
      (blank p j).original = List.replicate (blank p j).size (constCol 2) := by
    rw [Block.original_list]
    exact List.ofFn_const (p.lag+j) (constCol 2 : Column n 4)
  rw [← (mixture_properties hn c b hc hb sum m).1]
  simp only [mixture,padding,Block.original_join,Block.size_join,eq,List.replicate_add]

private lemma coefficient (hn : 4 ≤ n) (c r : ℝ) (hcr : c ≤ r)
    (hr : r ≤ c + (1-c) * ((n:ℝ) - 2) / n) :
    ∃ b : ℝ, 0 ≤ b ∧ c+b ≤ 1 ∧ c + b*(((n:ℝ)-2)/n) = r := by
  have nge : (4:ℝ) ≤ n := by exact_mod_cast hn
  let κ := ((n:ℝ)-2)/n
  have hκ : 0 < κ := div_pos (by linarith) (by linarith)
  refine ⟨(r-c)/κ,div_nonneg (by linarith) hκ.le,?_,?_⟩
  · have a : (r-c)/κ ≤ 1-c := by
      apply (div_le_iff₀ hκ).mpr
      change _ ≤ (1-c)*(((n:ℝ)-2)/n)
      rw [← mul_div_assoc]
      linarith
    linarith
  · change c + (r-c)/κ*κ = r
    rw [div_mul_cancel₀ _ hκ.ne']
    ring
end

/-- A common gapless reference family serves every requested score point and candidate topology. -/
theorem simultaneous_construction {n : ℕ} (t₀ : Tree n) (h₀ : t₀.valid) (hn : 4 ≤ n) :
    ∃ G : ℕ → List (Column n 4), ∀ c r ε : ℝ, 0 ≤ c → c ≤ r →
      r ≤ c + (1-c) * ((n:ℝ)-2) / n → 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ t₁ : Tree n, t₁.valid →
        ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
          gaplessColumns data = G m ∧ Function.Injective data ∧ m ≤ d ∧
          0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
          |pairPrecision a - r| < ε ∧
          UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
          UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  refine ⟨fun m => List.replicate (m+n) (constCol 2) ++ (signals t₀ t₀ h₀ h₀).original,?_⟩
  intro c r ε hc hcr hr he
  obtain ⟨b,hb,sum,eq⟩ := coefficient hn c r hcr hr
  apply (finite_valid (n:=n)).eventually_all.mpr
  intro t₁ h₁
  let B := signals t₀ t₁ h₀ h₁
  let P := mixture hn c b
  have opts := signal_optima t₀ t₁ h₀ h₁ (by omega)
  have t := padding_transfer t₀ h₀ B.original n opts.1
  have u := padding_transfer t₁ h₁ B.output (2*n) opts.2
  obtain ⟨hc',hr',hp'⟩ := mixture_limits hn c b hc hb sum B
  rw [eq] at hr' hp'
  filter_upwards [t,u,Metric.tendsto_nhds.mp hc' ε he,Metric.tendsto_nhds.mp hr' ε he,
    Metric.tendsto_nhds.mp hp' ε he] with m base target cols pairs prec
  let A := (P m).join B
  obtain ⟨size,_,g,o⟩ := mixture_properties hn c b hc hb sum m
  have len : m ≤ A.size ∧ 0 < A.size := by
    change m ≤ (P m).size + B.size ∧ 0 < (P m).size + B.size
    unfold P
    rw [size]
    omega
  refine ⟨A.size,A.data,A.align,?_,source_injective (by omega) t₀ t₁ h₀ h₁ (P m),
    len.1,len.2,by rwa [Real.dist_eq] at cols,by rwa [Real.dist_eq] at pairs,
    by rwa [Real.dist_eq] at prec,?_⟩
  · change A.original = _
    unfold A P B
    rw [Block.original_join,same_source hn c b hc hb sum m,shared_source t₀ t₁ t₀ h₀ h₁ h₀]
  · have e : gaplessColumns A.data = (P m).original ++ B.original := Block.original_join _ _
    have f : placedColumns A.data A.align = (P m).output ++ B.output := Block.output_join _ _
    rw [e,f]
    exact ⟨(base _ g).1,(target _ o).1,(base _ g).2,(target _ o).2⟩

theorem score_topology_construction {n : ℕ}
    (t₀ t₁ : Tree n) (h₀ : t₀.valid) (h₁ : t₁.valid) (hn : 4 ≤ n)
    (c r ε : ℝ) (hc : 0 ≤ c) (hcr : c ≤ r)
    (hr : r ≤ c + (1 - c) * ((n : ℝ) - 2) / n) (he : 0 < ε) :
    ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
      0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
      |pairPrecision a - r| < ε ∧
      UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
      UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  obtain ⟨G,all⟩ := simultaneous_construction t₀ h₀ hn
  obtain ⟨m,hm⟩ := (all c r ε hc hcr hr he).exists
  obtain ⟨d,data,a,_,_,_,h⟩ := hm t₁ h₁
  exact ⟨d,data,a,h⟩

/-- At any positive precision, one reference suffices for the entire triangle. -/
theorem uniform_construction {n : ℕ} (t₀ : Tree n) (h₀ : t₀.valid) (hn : 4 ≤ n) :
    ∃ G : ℕ → List (Column n 4), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ c r : ℝ, 0 ≤ c → c ≤ r →
      r ≤ c + (1-c) * ((n:ℝ)-2) / n → ∀ t₁ : Tree n, t₁.valid →
        ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
          gaplessColumns data = G m ∧ Function.Injective data ∧ m ≤ d ∧
          0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
          |pairPrecision a - r| < ε ∧
          UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
          UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
          UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  obtain ⟨G,all⟩ := simultaneous_construction t₀ h₀ hn
  refine ⟨G,?_⟩
  intro ε he
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 + (1-p.1)*((n:ℝ)-2)/n}
  have bounded : S ⊆ Set.Icc ((0:ℝ), (0:ℝ)) (1,1) := by
    rintro ⟨c,r⟩ ⟨hc,hcr,hr⟩
    change 0 ≤ c at hc
    change c ≤ r at hcr
    change r ≤ c + (1-c)*((n:ℝ)-2)/n at hr
    have h : (4:ℝ) ≤ n := by exact_mod_cast hn
    have up := (le_div_iff₀ (by linarith : (0:ℝ) < n)).mp
      (show r - c ≤ (1-c)*((n:ℝ)-2)/n by linarith)
    have hc' : c ≤ 1 := by nlinarith
    exact ⟨⟨hc,hc.trans hcr⟩,⟨hc',by change r ≤ 1; nlinarith⟩⟩
  have half := half_pos he
  obtain ⟨t,ht,fin,cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc.totallyBounded.subset bounded) (ε/2) half
  have targets := fin.eventually_all.mpr (fun p hp =>
    all p.1 p.2 (ε/2) (ht hp).1 (ht hp).2.1 (ht hp).2.2 half)
  filter_upwards [targets] with m hits
  intro c r hc hcr hr t₁ h₁
  obtain ⟨p,mem,ball⟩ := Set.mem_iUnion₂.mp (cover (show (c,r) ∈ S from ⟨hc,hcr,hr⟩))
  obtain ⟨d,data,a,same,distinct,len,pos,hc',hr',hp',opt⟩ := hits p mem t₁ h₁
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at ball
  have close (x y z : ℝ) (hxy : |x-y| < ε/2) (hzy : |z-y| < ε/2) : |x-z| < ε := by
    rw [abs_lt] at hxy hzy ⊢
    constructor <;> linarith
  exact ⟨d,data,a,same,distinct,len,pos,close _ _ _ hc' ball.1,close _ _ _ hr' ball.2,
    close _ _ _ hp' ball.2,opt⟩

end AlignmentScoresProof
