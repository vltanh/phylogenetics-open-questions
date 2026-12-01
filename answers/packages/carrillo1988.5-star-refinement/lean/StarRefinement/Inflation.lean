module
public import StarRefinement.GroupingMatrix
public import StarRefinement.RowOperations
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem weighted_fiber_total (g : Fin k → Option (Fin h)) (F : Option (Fin h) → Option (Fin h) → ℝ) :
    (∑ i,∑ j,F (g i) (g j)) =
      ∑ a,∑ b,(multiplicity g a:ℝ)*multiplicity g b*F a b := by
  classical
  rw [← fiber_matrix_total g (fun i j => F (g i) (g j))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ _i : rowFiber g a,∑ _j : rowFiber g b,F a b := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change F (g i.val) (g j.val) = F a b
      rw [i.property,j.property]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fiber_card];ring

theorem weighted_ordered_column (d : Price α) (hd : good d) (b : Fin k → Nat) (q : Col α k) :
    2*priceColumn d b q = ∑ i,∑ j,(b i:ℝ)*b j*d (q i) (q j) := by
  have eq := ordered_pair_sum (fun i j => (b i:ℝ)*b j*d (q i) (q j))
    (fun i j => by rw [hd.2.1 (q i) (q j)];ring) (fun i => by simp [hd.2.2])
  exact eq.symm

theorem inflated_column (d : Price α) (hd : good d) (g : Fin k → Option (Fin h)) (q : Col α h) :
    priceColumn d (fun _ => 1) (fun i => (g i).elim none q) =
      (multiplicity g none:ℝ)*(∑ a,(multiplicity g (some a):ℝ)*d (q a) none)+
      priceColumn d (fun a => multiplicity g (some a)) q := by
  classical
  have full := weighted_fiber_total g (fun a b => d (a.elim none q) (b.elim none q))
  have first : (∑ a : Fin h,(multiplicity g none:ℝ)*multiplicity g (some a)*d none (q a)) =
      (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*d (q a) none := by
    simp_rw [hd.2.1 none]
    simp only [mul_assoc,← Finset.mul_sum]
  have second : (∑ a : Fin h,(multiplicity g (some a):ℝ)*multiplicity g none*d (q a) none) =
      (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*d (q a) none := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,hd.2.2 none,mul_zero,
    zero_add,Finset.sum_add_distrib,first,second] at full
  have wide := weighted_ordered_column d hd (fun _ : Fin k => 1) (fun i => (g i).elim none q)
  simp only [Nat.cast_one,one_mul,mul_one] at wide
  have narrow := weighted_ordered_column d hd (fun a => multiplicity g (some a)) q
  linarith

def inflateRows (g : Fin k → Option (Fin h)) (A : Aln α h) : Aln α k :=
  A.map (fun q i => (g i).elim none q)

theorem inflate_legal (g : Fin k → Option (Fin h)) (A : Aln α h) (v : Fin h → List α)
    (legal : aligns A v) : aligns (compact (inflateRows g A)) (grouped g v) := by
  refine ⟨compact_clean _,?_⟩
  intro i
  rw [compact_word]
  cases eq : g i with
  | none => simp [inflateRows,word,grouped,eq,List.filterMap_map,Function.comp_def]
  | some a => simpa [inflateRows,word,grouped,eq,List.filterMap_map,Function.comp_def] using legal.2 a

theorem inflate_cost_raw (d : Price α) (hd : good d) (g : Fin k → Option (Fin h)) (A : Aln α h) :
    cost d (fun _ => 1) (inflateRows g A) =
      (multiplicity g none:ℝ)*(∑ a,(multiplicity g (some a):ℝ)*(A.map (fun q => d (q a) none)).sum)+
      cost d (fun a => multiplicity g (some a)) A := by
  induction A with
  | nil => simp [inflateRows,cost]
  | cons q A ih =>
    change priceColumn d (fun _ => 1) (fun i => (g i).elim none q)+
      cost d (fun _ => 1) (inflateRows g A) = _
    rw [inflated_column d hd,ih]
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,cost]
    ring

theorem inflate_cost (d : Price α) (hd : good d) (g : Fin k → Option (Fin h))
    (A : Aln α h) (v : Fin h → List α) (legal : aligns A v) :
    cost d (fun _ => 1) (compact (inflateRows g A)) =
      emptyOffset d g v+cost d (fun a => multiplicity g (some a)) A := by
  rw [compact_cost d hd,inflate_cost_raw d hd]
  have gaps (a : Fin h) : (A.map (fun q => d (q a) none)).sum = ((v a).map (fun x => d (some x) none)).sum := by
    rw [word_gap_sum d hd,legal.2 a]
  simp only [gaps,emptyOffset]

end StarRefinement
