module

public import MdcKernel.Budget

@[expose] public section

namespace MdcKernel

/-- Finite rooted multifurcating tree shapes. Arity is part of the constructor.
`Full` rules out empty or unary internal nodes. -/
inductive Shape where
  | tip : Shape
  | fork (d : ℕ) (child : Fin d → Shape) : Shape

namespace Shape

def leafCount : Shape → ℕ
  | .tip => 1
  | .fork _ f => ∑ i, leafCount (f i)

def internalCount : Shape → ℕ
  | .tip => 0
  | .fork _ f => 1 + ∑ i, internalCount (f i)

def refinementDeficit : Shape → ℕ
  | .tip => 0
  | .fork d f => (d - 2) + ∑ i, refinementDeficit (f i)

def factorTaxa : Shape → ℕ
  | .tip => 0
  | .fork d f => (if 3 ≤ d then d else 0) + ∑ i, factorTaxa (f i)

def factorCount : Shape → ℕ
  | .tip => 0
  | .fork d f => (if 3 ≤ d then 1 else 0) + ∑ i, factorCount (f i)

def Full : Shape → Prop
  | .tip => True
  | .fork d f => 2 ≤ d ∧ ∀ i, Full (f i)

 theorem count_identity (t : Shape) (ht : Full t) :
    leafCount t = internalCount t + 1 + refinementDeficit t := by
  induction t with
  | tip => simp [leafCount, internalCount, refinementDeficit]
  | fork d f ih =>
      obtain ⟨hd, hf⟩ := ht
      have he : (∑ i, leafCount (f i)) =
          (∑ i, internalCount (f i)) + d + (∑ i, refinementDeficit (f i)) := by
        calc
          (∑ i, leafCount (f i)) =
              ∑ i, (internalCount (f i) + 1 + refinementDeficit (f i)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact ih i (hf i)
          _ = _ := by simp [Finset.sum_add_distrib]
      simp only [leafCount, internalCount, refinementDeficit]
      omega

 theorem cluster_deficit_identity (t : Shape) (ht : Full t) :
    (2 * leafCount t - 1) - (leafCount t + internalCount t) =
      refinementDeficit t := by
  have he := count_identity t ht
  omega

 theorem factor_taxa_bound (t : Shape) :
    factorTaxa t ≤ 3 * refinementDeficit t := by
  induction t with
  | tip => simp [factorTaxa, refinementDeficit]
  | fork d f ih =>
      have he : (if 3 ≤ d then d else 0) ≤ 3 * (d - 2) := by
        split_ifs <;> omega
      have hs : (∑ i, factorTaxa (f i)) ≤ 3 * ∑ i, refinementDeficit (f i) := by
        calc
          (∑ i, factorTaxa (f i)) ≤ ∑ i, 3 * refinementDeficit (f i) := by
            exact Finset.sum_le_sum (fun i _ => ih i)
          _ = _ := by rw [Finset.mul_sum]
      simp only [factorTaxa, refinementDeficit]
      omega

 theorem factor_count_bound (t : Shape) :
    factorCount t ≤ refinementDeficit t := by
  induction t with
  | tip => simp [factorCount, refinementDeficit]
  | fork d f ih =>
      have he : (if 3 ≤ d then 1 else 0) ≤ d - 2 := by
        split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin d) _ => ih i)
      simp only [factorCount, refinementDeficit]
      omega

end Shape

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The incidence counts of an actual strict consensus shape. The old
Pareto/decomposition theorem is not hidden in this correspondence. -/
def ConsensusShape (g : ι → Tree α) (i₀ : ι) (h : Shape) : Prop :=
  Shape.Full h ∧ Shape.leafCount h = (leaves (g i₀)).card ∧
    Shape.leafCount h + Shape.internalCount h = (common g i₀).card

 theorem consensus_shape_deficit (g : ι → Tree α) (i₀ : ι) (h : Shape)
    (hg : Valid (g i₀)) (hh : ConsensusShape g i₀ h) :
    Shape.refinementDeficit h = deficit g i₀ := by
  obtain ⟨hfull, hleaf, hnode⟩ := hh
  have ht := clades_card (g i₀) hg
  have he := Shape.cluster_deficit_identity h hfull
  unfold deficit
  omega

 theorem consensus_kernel_size (g : ι → Tree α) (i₀ : ι) (h : Shape)
    (s : Tree α) (k : ℕ) (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hh : ConsensusShape g i₀ h) (hb : total g s ≤ k) :
    Shape.factorTaxa h ≤ 3 * k ∧ Shape.factorCount h ≤ k := by
  have hd := (deficit_le_total g i₀ s hg hs hleaves).trans hb
  have he := consensus_shape_deficit g i₀ h (hg i₀) hh
  have ht := Shape.factor_taxa_bound h
  have hc := Shape.factor_count_bound h
  omega

end MdcKernel
