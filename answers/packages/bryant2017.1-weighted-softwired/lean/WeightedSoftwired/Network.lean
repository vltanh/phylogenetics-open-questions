module

public import WeightedSoftwired.Attainment
public import WeightedSoftwired.Profile

@[expose] public section

namespace WeightedSoftwired

variable {A E B : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]

theorem network_factors (S : Finset B) (trees : B → Set (Display A E)) (p : B → ℕ)
    (hr : represents S trees p) (w : B → ℝ) (hw : ∀ b ∈ S, 0 ≤ w b)
    (b : B) (hb : b ∈ S) :
    (∀ T ∈ trees b, ∀ θ, validRates θ →
      w b * probability T θ ≤ atom (alphabet A) (w b) (p b)) ∧
    ∃ T ∈ trees b, ∃ θ, validRates θ ∧
      w b * probability T θ = atom (alphabet A) (w b) (p b) := by
  obtain ⟨hne,hs⟩ := hr b hb
  constructor
  · intro T hT θ hθ
    obtain ⟨_,ho,hp⟩ := hs T hT
    simpa only [atom,mul_one_div] using
      mul_le_mul_of_nonneg_left (profile_upper T ho (p b) hp θ hθ) (hw b hb)
  · obtain ⟨T,hT⟩ := hne
    obtain ⟨he,ho,hp⟩ := hs T hT
    obtain ⟨θ,hθ,h⟩ := (tree_profile T he ho (p b) hp).2
    exact ⟨T,hT,θ,hθ,by rw [h,atom,mul_one_div]⟩

theorem network_best_iff (S : Finset B) (trees : B → Set (Display A E)) (p : B → ℕ)
    (hr : represents S trees p) (w : B → ℝ) (hw : ∀ b ∈ S, 0 ≤ w b)
    (hwpos : 0 < ∑ b ∈ S, w b) (a : B) :
    LeastCost (support S w) (fun b => cost (alphabet A) (w b) (p b)) a ↔
    a ∈ S ∧ ∃ T ∈ trees a, ∃ θ, validRates θ ∧
      ∀ b ∈ S, ∀ U ∈ trees b, ∀ η, validRates η →
        w b * probability U η ≤ w a * probability T θ := by
  rw [← weighted_best_iff S w p (alphabet_large A) hw hwpos]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨T,hT,θ,hθ,h⟩ := (network_factors S trees p hr w hw a ha).2
    refine ⟨ha,T,hT,θ,hθ,fun b hbs U hU η hη => ?_⟩
    rw [h]
    exact ((network_factors S trees p hr w hw b hbs).1 U hU η hη).trans (hb b hbs)
  · rintro ⟨ha,T,hT,θ,hθ,h⟩
    refine ⟨ha, fun b hb => ?_⟩
    obtain ⟨U,hU,η,hη,hb'⟩ := (network_factors S trees p hr w hw b hb).2
    dsimp only
    rw [← hb']
    exact (h b hb U hU η hη).trans ((network_factors S trees p hr w hw a ha).1 T hT θ hθ)

theorem alignment_profile {ι : Type*} [Fintype ι]
    (S : Finset B) (trees : ι → B → Set (Display A E)) (p : ι → B → ℕ)
    (hr : ∀ i, represents S (trees i) (p i))
    (w : ι → B → ℝ) (hw : ∀ i b, b ∈ S → 0 ≤ w i b)
    (hwpos : ∀ i, 0 < ∑ b ∈ S, w i b) (a : ι → B)
    (ha : ∀ i, LeastCost (support S (w i))
      (fun b => cost (alphabet A) (w i b) (p i b)) (a i)) :
    ∃ (T : ι → Display A E) (θ : ι → E → ℝ),
      (∀ i, a i ∈ S ∧ T i ∈ trees i (a i) ∧ validRates (θ i)) ∧
      (∏ i, w i (a i) * probability (T i) (θ i)) =
        Real.exp (-((sequenceCost Finset.univ (alphabet A) (fun i => w i (a i))
          (fun i => p i (a i)) + Fintype.card ι) * Real.log (alphabet A))) ∧
      ∀ (b : ι → B) (U : ι → Display A E) (η : ι → E → ℝ),
        (∀ i, b i ∈ S ∧ U i ∈ trees i (b i) ∧ validRates (η i)) →
        (∏ i, w i (b i) * probability (U i) (η i)) ≤
          ∏ i, w i (a i) * probability (T i) (θ i) := by
  have hb (i : ι) := (weighted_best_iff S (w i) (p i) (alphabet_large A)
    (hw i) (hwpos i) (a i)).mpr (ha i)
  have att (i : ι) := (network_factors S (trees i) (p i) (hr i) (w i) (hw i)
    (a i) (hb i).1).2
  choose T hT θ hθ hval using att
  refine ⟨T,θ,fun i => ⟨(hb i).1,hT i,hθ i⟩,?_,?_⟩
  · simp only [hval]
    have hpos (i : ι) (_ : i ∈ Finset.univ) : 0 < w i (a i) :=
      (Finset.mem_filter.mp (ha i).1).2
    simpa only [sequenceLikelihood,Finset.card_univ] using
      sequence_identity Finset.univ (alphabet_large A)
        (fun i => w i (a i)) (fun i => p i (a i)) hpos
  · intro b U η hu
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (hw i _ (hu i).1)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => conditional_nonneg (hu i).2.2 _ _)
          (unit_nonneg A))
    · intro i _
      rw [hval]
      exact ((network_factors S (trees i) (p i) (hr i) (w i) (hw i) (b i)
        (hu i).1).1 _ (hu i).2.1 _ (hu i).2.2).trans ((hb i).2 _ (hu i).1)

end WeightedSoftwired
