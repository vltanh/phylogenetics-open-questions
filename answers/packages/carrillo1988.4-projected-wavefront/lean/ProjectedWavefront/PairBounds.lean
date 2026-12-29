module
public import ProjectedWavefront.AlnBasic
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma reserve_sum [DecidableEq ι] (s : Finset ι) (a b : ι → Nat) (i : ι)
    (hi : i ∈ s) (h : ∀ j ∈ s, a j ≤ b j) (t : Nat) (ht : t ≤ b i) :
    t + ∑ j ∈ s, a j ≤ (∑ j ∈ s, b j) + a i := by
  have hs : (∑ j ∈ s.erase i, a j) ≤ ∑ j ∈ s.erase i, b j :=
    Finset.sum_le_sum fun j hj => h j (Finset.mem_of_mem_erase hj)
  have ha := Finset.sum_erase_add s a hi
  have hb := Finset.sum_erase_add s b hi
  omega

def orderedPairs (k : Nat) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun z => z.1 < z.2)
lemma sum_orderedPairs (f : Fin k → Fin k → Nat) :
    (∑ z ∈ orderedPairs k, f z.1 z.2) = ∑ i, ∑ j, if i < j then f i j else 0 := by
  simp only [orderedPairs,Finset.sum_filter]
  rw [Fintype.sum_prod_type]

lemma prefix_region (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (A B : Aln α k) (x : Pos k) (hbound : bounded w x)
    (ha : valid A («prefix» w x)) (hb : valid B (suffix w x)) (U : Nat)
    (budget : cost d A + cost d B ≤ U) : region d w U x := by
  refine ⟨hbound,?_⟩
  intro i j hij
  let a : Fin k × Fin k → Nat := fun z => pairOpt (d z.1 z.2) (w z.1) (w z.2)
  let b : Fin k × Fin k → Nat := fun z => pairSum (d z.1 z.2) A z.1 z.2 +
    pairSum (d z.1 z.2) B z.1 z.2
  have hdiag (i j : Fin k) (hij : i < j) : zeroDiag (d i j) :=
    fun z => ((hd i j hij).2 z z).2 rfl
  have hall : ∀ z ∈ orderedPairs k, a z ≤ b z := by
    intro z hz
    have hz' : z.1 < z.2 := (Finset.mem_filter.mp hz).2
    have hp := pairOpt_from_aln (d z.1 z.2) (hdiag _ _ hz') (hd _ _ hz').1 (A++B) z.1 z.2
    simpa [a,b,spell_append,ha.2,hb.2,«prefix»,suffix,List.take_append_drop,pairSum_append] using hp
  have hsel : pairOpt (d i j) («prefix» w x i) («prefix» w x j) +
      pairOpt (d i j) (suffix w x i) (suffix w x j) ≤ b (i,j) := by
    have hp := pairOpt_from_aln (d i j) (hdiag i j hij) (hd i j hij).1 A i j
    have hq := pairOpt_from_aln (d i j) (hdiag i j hij) (hd i j hij).1 B i j
    simpa [b,ha.2,hb.2] using Nat.add_le_add hp hq
  have hp := reserve_sum (orderedPairs k) a b (i,j) (by simp [orderedPairs,hij]) hall _ hsel
  have hsumA := cost_eq_pairs d A
  have hsumB := cost_eq_pairs d B
  have hsa : (∑ z ∈ orderedPairs k, a z) = lower d w := by
    simpa [a,lower] using sum_orderedPairs (fun i j => pairOpt (d i j) (w i) (w j))
  have hsb : (∑ z ∈ orderedPairs k, b z) = cost d A + cost d B := by
    rw [show b = fun z => pairSum (d z.1 z.2) A z.1 z.2 + pairSum (d z.1 z.2) B z.1 z.2 from rfl,
      Finset.sum_add_distrib,
      sum_orderedPairs (fun i j => pairSum (d i j) A i j),
      sum_orderedPairs (fun i j => pairSum (d i j) B i j),← hsumA,← hsumB]
  rw [hsa,hsb] at hp
  exact hp.trans (Nat.add_le_add_right budget _)

end ProjectedWavefront
