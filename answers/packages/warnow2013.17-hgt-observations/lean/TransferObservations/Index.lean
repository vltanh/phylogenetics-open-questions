module
public import TransferObservations.Model

@[expose] public noncomputable section
namespace TransferObservations
open Finset

variable {α : Type*} [DecidableEq α] {a : α}

def apart (B : Split α) (x z y w : α) : Prop :=
  (x ∈ B ∧ z ∈ B ∧ y ∉ B ∧ w ∉ B) ∨ (x ∉ B ∧ z ∉ B ∧ y ∈ B ∧ w ∈ B)

instance (B : Split α) (x z y w : α) : Decidable (apart B x z y w) := by
  unfold apart; infer_instance

def pathWeight (T : SplitTree a) (x z y w : α) : ℝ :=
  ∑ B ∈ T.edges, if apart B x z y w then T.weight B else 0

lemma conflict {B C : Split α} {x z y w : α}
    (h : apart B x z y w) (k : apart C x y z w) : Crosses B C := by
  unfold Crosses
  rcases h with ⟨bx,bz,by',bw'⟩|⟨bx',bz',by',bw'⟩ <;>
    rcases k with ⟨cx,cy,cz,cw⟩|⟨cx,cy,cz,cw⟩
  · exact ⟨⟨x,mem_inter.mpr ⟨bx,cx⟩⟩,⟨z,mem_sdiff.mpr ⟨bz,cz⟩⟩,⟨y,mem_sdiff.mpr ⟨cy,by'⟩⟩⟩
  · exact ⟨⟨z,mem_inter.mpr ⟨bz,cz⟩⟩,⟨x,mem_sdiff.mpr ⟨bx,cx⟩⟩,⟨w,mem_sdiff.mpr ⟨cw,bw'⟩⟩⟩
  · exact ⟨⟨y,mem_inter.mpr ⟨by',cy⟩⟩,⟨w,mem_sdiff.mpr ⟨bw',cw⟩⟩,⟨x,mem_sdiff.mpr ⟨cx,bx'⟩⟩⟩
  · exact ⟨⟨w,mem_inter.mpr ⟨bw',cw⟩⟩,⟨y,mem_sdiff.mpr ⟨by',cy⟩⟩,⟨z,mem_sdiff.mpr ⟨cz,bz'⟩⟩⟩

lemma path_nonneg (T : SplitTree a) (x z y w : α) : 0 ≤ pathWeight T x z y w := by
  apply sum_nonneg
  intro B hB
  split
  · exact (T.positive _ hB).le
  exact le_rfl

lemma gap (T : SplitTree a) (x z y w : α) :
    treeDistance T x y + treeDistance T z w - (treeDistance T x z + treeDistance T y w) =
    2 * (pathWeight T x z y w - pathWeight T x y z w) := by
  unfold treeDistance pathWeight
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro B _
  unfold apart
  by_cases hx : x ∈ B <;> by_cases hz : z ∈ B <;> by_cases hy : y ∈ B <;>
    by_cases hw : w ∈ B <;> simp [hx,hz,hy,hw] <;> ring

lemma contrast_path (T : SplitTree a) (x z y w : α) :
    contrast (treeDistance T) ((x,z),(y,w)) = pathWeight T x z y w := by
  have zero : pathWeight T x y z w = 0 ∨ pathWeight T x w z y = 0 := by
    by_cases ex : ∃ B ∈ T.edges, apart B x y w z
    · obtain ⟨B,hB,k⟩ := ex
      right
      apply sum_eq_zero
      intro C hC
      rw [ite_eq_right]
      intro s
      exact T.compatible B hB C hC (conflict k (by unfold apart at s ⊢; tauto))
    left
    apply sum_eq_zero
    intro C hC
    rw [ite_eq_right]
    exact fun h => ex ⟨C,hC,by unfold apart at *; tauto⟩
  have g := gap T x z w y
  have swap : pathWeight T x z w y = pathWeight T x z y w := by
    apply sum_congr rfl
    intro B _
    have : apart B x z w y ↔ apart B x z y w := by unfold apart; tauto
    simp only [this]
  have symm : treeDistance T w y = treeDistance T y w := by
    unfold treeDistance
    simp only [iff_comm (a := w ∈ _)]
  rw [swap,symm] at g
  simp only [contrast,← max_sub_sub_right,gap T x z y w,g]
  rcases zero with h|h
  · rw [max_eq_left (by linarith [path_nonneg T x w z y])]
    linarith
  rw [max_eq_right (by linarith [path_nonneg T x y z w])]
  linarith


lemma comparable {B C : Split α} (T : SplitTree a) (hB : B ∈ T.edges) (hC : C ∈ T.edges)
    {x : α} (hx : x ∈ B) (hx' : x ∈ C) : B ⊆ C ∨ C ⊆ B := by
  by_contra! bad
  obtain ⟨b,hb,kb⟩ := not_subset.mp bad.1
  obtain ⟨c,hc,kc⟩ := not_subset.mp bad.2
  exact T.compatible B hB C hC ⟨⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩,
    ⟨b,mem_sdiff.mpr ⟨hb,kb⟩⟩,⟨c,mem_sdiff.mpr ⟨hc,kc⟩⟩⟩

lemma lower_pair (T : SplitTree a) (A : Split α) (size : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ ∀ C ∈ T.edges, x ∈ C → z ∈ C → ¬ C ⊂ A := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  let U := T.edges.filter (fun B => x ∈ B ∧ B ⊂ A)
  by_cases h : U.Nonempty
  · obtain ⟨B,hB,best⟩ := exists_max_image U card h
    obtain ⟨edge,bx,sub⟩ := mem_filter.mp hB
    obtain ⟨z,hz,bz⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card sub)
    refine ⟨x,hx,z,hz,fun e => bz (e ▸ bx),?_⟩
    intro C hC cx cz ca
    rcases comparable T edge hC bx cx with k|k
    · exact (not_lt_of_ge (best C (mem_filter.mpr ⟨hC,cx,ca⟩)))
        (card_lt_card (ssubset_iff_of_subset k |>.mpr ⟨z,cz,bz⟩))
    exact bz (k cz)
  exact ⟨x,hx,y,hy,ne,fun C hC cx _ ca => h ⟨C,mem_filter.mpr ⟨hC,cx,ca⟩⟩⟩

variable [Fintype α]

lemma upper_pair (T : SplitTree a) (A : Split α) (size : 2 ≤ (univ \ A).card) (v : Valid a A) :
    ∃ w, w ∉ A ∧ a ≠ w ∧ ∀ C ∈ T.edges, A ⊂ C → w ∈ C := by
  let U := T.edges.filter (fun B => A ⊂ B)
  by_cases h : U.Nonempty
  · obtain ⟨B,hB,best⟩ := exists_min_image U card h
    obtain ⟨edge,sub⟩ := mem_filter.mp hB
    obtain ⟨w,hw,aw⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card sub)
    refine ⟨w,aw,fun e => (T.valid B edge).2 (e.symm ▸ hw),?_⟩
    intro C hC ac
    obtain ⟨x,hx⟩ := v.1
    rcases comparable T edge hC (sub.1 hx) (ac.1 hx) with k|k
    · exact k hw
    by_contra cw
    exact (not_lt_of_ge (best C (mem_filter.mpr ⟨hC,ac⟩)))
      (card_lt_card (ssubset_iff_of_subset k |>.mpr ⟨w,hw,cw⟩))
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have ex : ∃ w, w ∉ A ∧ a ≠ w := by
    by_cases e : a = x
    · exact ⟨y,(mem_sdiff.mp hy).2,e.symm ▸ ne⟩
    exact ⟨x,(mem_sdiff.mp hx).2,e⟩
  obtain ⟨w,hw,ne⟩ := ex
  exact ⟨w,hw,ne,fun C hC ac => (h ⟨C,mem_filter.mpr ⟨hC,ac⟩⟩).elim⟩

lemma across_mem {x z y w : α} {A : Split α} :
    ((x,z),(y,w)) ∈ Across A ↔ x ∈ A ∧ z ∈ A ∧ y ∉ A ∧ w ∉ A ∧ x ≠ z ∧ y ≠ w := by
  simp [Across,and_assoc]

lemma index_min (D : Distance α) (A : Split α) (proper : Internal A) :
    ∃ q ∈ Across A, index D A = contrast D q ∧ ∀ r ∈ Across A, index D A ≤ contrast D r := by
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp proper.1
  obtain ⟨y,hy,w,hw,yw⟩ := one_lt_card.mp proper.2
  have ne : (Across A).Nonempty := ⟨((x,z),(y,w)),across_mem.mpr
    ⟨hx,hz,(mem_sdiff.mp hy).2,(mem_sdiff.mp hw).2,xz,yw⟩⟩
  obtain ⟨q,hq,best⟩ := exists_min_image (Across A) (contrast D) ne
  have m : IsLeast (contrast D '' (↑(Across A) : Set _)) (contrast D q) := by
    refine ⟨⟨q,hq,rfl⟩,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact best _ hr
  exact ⟨q,hq,m.csInf_eq,fun r hr => m.csInf_eq.trans_le (best r hr)⟩

/-- Lemma 1, exact internal split length or zero outside the tree. -/
theorem indexExact {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T : SplitTree a) (A : Split α)
    (valid : Valid a A) (proper : Internal A) :
    index (treeDistance T) A = if A ∈ T.edges then T.weight A else 0 := by
  obtain ⟨⟨⟨x,z⟩,y,w⟩,mem,minimal,lower⟩ := index_min (treeDistance T) A proper
  rw [contrast_path] at minimal
  obtain ⟨hx,hz,hy,hw,_,_⟩ := across_mem.mp mem
  split
  · rename_i edge
    apply le_antisymm
    · obtain ⟨u,hu,v,hv,uv,inside⟩ := lower_pair T A proper.1
      obtain ⟨d,hd,ad,outside⟩ := upper_pair T A proper.2 valid
      refine (lower ((u,v),(a,d)) (across_mem.mpr ⟨hu,hv,valid.2,hd,uv,ad⟩)).trans ?_
      rw [contrast_path,pathWeight,sum_eq_single_of_mem A edge]
      · exact le_of_eq (ite_eq_left (Or.inl ⟨hu,hv,valid.2,hd⟩))
      intro C hC ca
      apply ite_eq_right
      rintro (⟨cu,cv,_,cd⟩|⟨_,_,aa,_⟩)
      · rcases comparable T edge hC hu cu with k|k
        · exact cd (outside C hC (ssubset_of_subset_of_ne k ca.symm))
        exact inside C hC cu cv (ssubset_of_subset_of_ne k ca)
      exact (T.valid C hC).2 aa
    rw [minimal]
    have h : apart A x z y w := Or.inl ⟨hx,hz,hy,hw⟩
    exact (ite_eq_left (α:=ℝ) (t:=T.weight A) (e:=0) h).symm.trans_le
      (single_le_sum (f:=fun C => if apart C x z y w then T.weight C else 0)
        (fun C hC => by split; exact (T.positive C hC).le; exact le_rfl) edge)
  rename_i miss
  apply le_antisymm
  · have ex : ∃ B ∈ T.edges, Crosses A B := by
      by_contra! no
      exact miss (T.maximal A valid no)
    obtain ⟨B,hB,⟨u,h₁⟩,⟨v,h₂⟩,d,h₃⟩ := ex
    obtain ⟨au,bu⟩ := mem_inter.mp h₁
    obtain ⟨av,bv⟩ := mem_sdiff.mp h₂
    obtain ⟨bd,ad⟩ := mem_sdiff.mp h₃
    have ba := (T.valid B hB).2
    have uv : u ≠ v := by rintro rfl; contradiction
    have da : d ≠ a := by rintro rfl; contradiction
    refine (lower ((u,v),(d,a)) (across_mem.mpr ⟨au,av,ad,valid.2,uv,da⟩)).trans ?_
    rw [contrast_path,pathWeight]
    apply le_of_eq
    apply sum_eq_zero
    intro C hC
    apply ite_eq_right
    intro k
    exact T.compatible C hC B hB (conflict k (Or.inl ⟨bu,bd,bv,ba⟩))
  rw [minimal]
  exact path_nonneg _ _ _ _ _

omit [Fintype α] [DecidableEq α] in
lemma contrast_bound (D d : Distance α) (ξ : ℝ)
    (close : ∀ x y, |D x y - d x y| < ξ) (q : (α × α) × (α × α)) :
    contrast D q < contrast d q + 2*ξ := by
  rcases q with ⟨⟨x,z⟩,y,w⟩
  simp only [contrast]
  have h₁ := (abs_lt.mp (close x y)).2
  have h₂ := (abs_lt.mp (close z w)).2
  have h₃ := (abs_lt.mp (close x w)).2
  have h₄ := (abs_lt.mp (close z y)).2
  have h₅ := (abs_lt.mp (close x z)).1
  have h₆ := (abs_lt.mp (close y w)).1
  have h : max (D x y+D z w) (D x w+D z y) <
      max (d x y+d z w) (d x w+d z y) + 2*ξ := by
    apply max_lt
    · linarith [le_max_left (d x y+d z w) (d x w+d z y)]
    linarith [le_max_right (d x y+d z w) (d x w+d z y)]
  linarith


/-- Lemma 1, uniform perturbation bound for the signed index. -/
theorem indexPerturbation {α : Type*} [DecidableEq α] [Fintype α]
    (D d : Distance α) (A : Split α) (ξ : ℝ) (proper : Internal A)
    (close : ∀ x y, |D x y - d x y| < ξ) :
    |index D A - index d A| < 2 * ξ := by
  obtain ⟨q,hq,heq,low⟩ := index_min D A proper
  obtain ⟨r,hr,her,lower⟩ := index_min d A proper
  have rev (x y) : |d x y - D x y| < ξ := by rw [abs_sub_comm]; exact close x y
  rw [abs_lt]
  constructor
  · linarith [lower q hq, contrast_bound d D ξ rev q]
  linarith [low r hr,contrast_bound D d ξ close r]


/-- Theorem 2, a certified contraction with an edge-radius candidate tree. -/
theorem retainLong {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T R : SplitTree a) (D : Distance α) (ξ : ℝ) (_positive : 0 < ξ)
    (close : ∀ x y, |D x y - treeDistance T x y| < ξ)
    (edgeRadius : ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ R.edges) :
    retain D ξ R.edges ⊆ T.edges ∧
      ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ retain D ξ R.edges := by
  classical
  unfold retain
  constructor
  · intro A mem
    obtain ⟨edge,proper,large⟩ := mem_filter.mp mem
    have bound := indexPerturbation D (treeDistance T) A ξ proper close
    by_contra miss
    rw [indexExact a T A (R.valid _ edge) proper,ite_eq_right miss] at bound
    linarith [(abs_lt.mp bound).2]
  intro A hA proper large
  refine mem_filter.mpr ⟨edgeRadius A hA proper large,proper,?_⟩
  have bound := indexPerturbation D (treeDistance T) A ξ proper close
  rw [indexExact a T A (T.valid _ hA) proper,ite_eq_left hA] at bound
  linarith [(abs_lt.mp bound).1]

end TransferObservations
