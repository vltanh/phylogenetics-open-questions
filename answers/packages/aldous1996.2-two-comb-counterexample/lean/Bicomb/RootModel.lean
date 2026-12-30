module

public import Bicomb.Graft
public import Bicomb.RootRigidity
public import Bicomb.Singleton
public import Bicomb.PdaDefs

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

def productWeight (i j : ℕ) : ℝ :=
  8*((i:ℝ)+1)*((j:ℝ)+1)/(2^(i+j+2) * (i+j+2).factorial)

def uniformWeight (i j : ℕ) : ℝ := 1 / oddProd (i+j+1)

/-- Construct a law from the probabilities on labelled root splits. -/
def tableLaw (r : RootArray) (x : Labels) (h : Hierarchy) : ℝ :=
  if Binary x h then
    if x.card = 1 then 1 else
    (∑ a ∈ h, if x \ a ∈ h then r.w (a.card-1) ((x \ a).card-1) else 0) / 2
  else 0

variable {x y : Labels} {t u : Hierarchy} {p : Law} {w : ℕ → ℕ → ℝ}

theorem positive_size (ht : Binary x t) : 0 < x.card :=
  Finset.card_pos.mpr (Shape.tips ht)

theorem root_card (ht : Binary x t) (hu : Binary y u) (hd : Disjoint x y) :
    (x ∪ y).card = (x.card-1)+(y.card-1)+2 := by
  rw [Finset.card_union_of_disjoint hd]
  have := positive_size ht
  have := positive_size hu
  omega

theorem product_weights : RootWeights productLaw productWeight := by
  intro a b t u ht hu hd
  have hn : (a ∪ b).card ≠ 1 := by rw [root_card ht hu hd]; omega
  rw [productLaw,ite_eq_left (Binary.node ht hu hd),ite_eq_right hn,
    rootProduct_fork ht hu hd,root_card ht hu hd,productWeight,
    Nat.cast_sub (positive_size ht),Nat.cast_sub (positive_size hu)]
  push_cast
  ring

theorem uniform_weights : RootWeights pdaLaw uniformWeight := by
  intro a b t u ht hu hd
  rw [pda_value (Binary.node ht hu hd),root_card ht hu hd,uniformWeight]
  rfl

theorem table_weights (r : RootArray) : RootWeights (tableLaw r) r.w := by
  intro a b t u ht hu hd
  have hn : (a ∪ b).card ≠ 1 := by rw [root_card ht hu hd]; omega
  have hne : a ≠ b := by
    intro e
    obtain ⟨i,hi⟩ := Shape.tips ht
    exact Finset.disjoint_left.mp hd hi (e ▸ hi)
  rw [tableLaw,ite_eq_left (Binary.node ht hu hd),ite_eq_right hn,← Finset.sum_filter,
    complementary_fork ht hu hd,Finset.sum_pair hne,Finset.union_sdiff_left,
    Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hd,
    Finset.sdiff_eq_self_of_disjoint hd.symm,r.symm (b.card-1) (a.card-1)]
  ring

theorem product_full : FullSupport productLaw := by
  intro x h hb
  rw [productLaw,ite_eq_left hb]
  split
  · exact one_pos
  · have h := positive_size hb
    have := rootProduct_pos hb (by omega)
    positivity

theorem table_full {r : RootArray} (hr : ∀ i j, 0 < r.w i j) : FullSupport (tableLaw r) := by
  intro x h hb
  cases hb with
  | leaf i => simp [tableLaw, Binary.leaf]
  | node ht hu hd => rw [table_weights r ht hu hd]; apply hr

theorem leaf_mass (hp : ProbabilityLaw p) (i : ℕ) : p {i} {{i}} = 1 := by
  rw [← hp.mass_at (Finset.singleton_nonempty i)]
  refine (hp.mass_congr_binary (Finset.singleton_nonempty i) ?_).trans (hp _ (by simp)).2.2
  intro h hb
  rw [← restrict_binary_self hb, Shape.restrict_tip hb (Finset.mem_singleton_self _)]
  simp

theorem RootWeights.ext {q : Law} {v : ℕ → ℕ → ℝ} (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (hw : RootWeights p w) (hv : RootWeights q v)
    (n : ℕ) (he : ∀ i j, i+j+2 ≤ n → w i j = v i j) :
    SameThrough p q n := by
  intro x hx hn h
  by_cases hb : Binary x h
  · cases hb with
    | leaf i => rw [leaf_mass hp,leaf_mass hq]
    | node ht hu hd =>
      rw [hw ht hu hd,hv ht hu hd,he _ _ (by rwa [root_card ht hu hd] at hn)]
  · rw [(hp _ hx).2.1 _ hb,(hq _ hx).2.1 _ hb]

end Bicomb
