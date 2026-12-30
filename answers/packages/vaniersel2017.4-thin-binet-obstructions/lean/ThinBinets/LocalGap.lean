module

public import ThinBinets.Blocks
public import ThinBinets.Cousins

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {M X J : Type} [Fintype M] {k : ℕ}

theorem compare_hit {t : Plan M} {f g : M → ℕ} (h : Represents t f g)
    (k : ℕ) (c : Fin 3) (x y : M) :
    hit (t.call x y) c ≤ hit (flat k f g x y) c + collision k f x y + collision k g x y := by
  by_cases e : x = y
  · subst y
    simp [flat,comparePair,self_call,collision]
  by_cases a : block k f x = block k f y
  · simp [collision,e,a,hit]
    split_ifs <;> norm_num
  by_cases b : block k g x = block k g y
  · simp [collision,e,a,b,hit]
    split_ifs <;> norm_num
  simp [collision,a,b,flat_ok h a b]

theorem compare_query {t : Plan M} {f g : M → ℕ} (h : Represents t f g)
    (k : ℕ) (x y z : M) :
    query t.call x y z ≤ query (flat k f g) x y z +
      (collision k f x y + collision k f x z + collision k f y z) / 3 +
      (collision k g x y + collision k g x z + collision k g y z) / 3 := by
  unfold query
  linarith [compare_hit h k 0 x y,compare_hit h k 1 x z,compare_hit h k 1 y z]

/-- `lem:local` On any mixing probe the weighted score is bounded by one third, the mixing error and the two tie masses. -/
theorem probe_bound {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    {t : Plan X} {f g : X → ℕ} (h : Represents t f g) {a : M → X} (hi : Injective a) :
    p.test a t ≤ 1 / 3 + 1 / (k:ℝ) + p.ties k (f ∘ a) + p.ties k (g ∘ a) := by
  let r := f ∘ a
  let s := g ∘ a
  let l (x : M) : Board k := (⟨block k r x,block_lt hk r x⟩,⟨block k s x,block_lt hk s x⟩)
  have e : Represents (t.pull a) r s :=
    ⟨h.1.comp hi,h.2.1.comp hi,fun x y => (plan_pull t a x y).trans (h.2.2 _ _)⟩
  have m := mix (query classify) (query_range _) (1 / 3) (fun d => (iid_third k d).le) l
  refine le_trans ?_ (add_le_add_left (add_le_add_left m _) _)
  unfold Probe.test Probe.ties Probe.avg
  rw [← mean_add,← mean_add]
  apply mean_mono
  rintro ⟨x,y,z⟩ _
  have point := compare_query e k x y z
  simp only [query,plan_pull] at point
  exact point

variable [Fintype J]

theorem half_ties (B : Batch M X J) (p : Probe M) (k : ℕ)
    {f : X → ℕ} {t : Tree3 X} (h : B.payoff p k f t ≤ 3 / (k:ℝ)) :
    B.law.mean (fun j => p.ties k (f ∘ B.tuple j)) ≤ 6 / (k:ℝ) := by
  have b : B.law.mean (fun j => p.ties k (f ∘ B.tuple j) / 2) ≤ B.payoff p k f t := by
    apply mean_mono
    intro j _
    split
    · linarith [ties_bound p k (f ∘ B.tuple j)]
    exact le_rfl
  rw [mean_div] at b
  rw [show 6 / (k:ℝ) = 2 * (3 / (k:ℝ)) by ring]
  linarith

/-- `thm:sound` Low ternary payoff for every ordering forces low weighted binet agreement. -/
theorem soundness [Fintype X] {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    (B : Batch M X J)
    (no : ∀ f : X → ℕ, Injective f → ∃ t, B.payoff p k f t ≤ 3 / (k:ℝ))
    (t : Plan X) : B.value p t ≤ 1/3 + 13/(k:ℝ) := by
  obtain ⟨f,g,h⟩ := orders t
  obtain ⟨_,h₁⟩ := no f h.1
  obtain ⟨_,h₂⟩ := no g h.2.1
  have b : B.value p t ≤ B.law.mean fun j =>
      1 / 3 + 1 / (k:ℝ) + p.ties k (f ∘ B.tuple j) + p.ties k (g ∘ B.tuple j) :=
    mean_mono B.law fun j _ => probe_bound mix hk h (B.inj j)
  rw [mean_add,mean_add,mean_const] at b
  rw [show 13 / (k:ℝ) = 1/(k:ℝ) + 6/(k:ℝ) + 6/(k:ℝ) by ring]
  linarith [half_ties B p k h₁,half_ties B p k h₂]

end
end ThinBinets
