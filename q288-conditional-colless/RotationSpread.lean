import HierarchyMoments

namespace ConditionalColless
open Finset

/-- Orient an unordered join by the least taxon, as required by Valid. -/
def joinByMin (l r : Binary) :=
  if (labels l).min ≤ (labels r).min then Binary.fork l r else Binary.fork r l

private theorem join_left {A B : Finset ℕ} {l r : Binary} (hl : Valid ∅ A l) (hr : Valid ∅ B r)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B) (ord : A.min≤B.min) :
    Valid ∅ (A∪B) (.fork l r) := by
  have rest := union_sdiff_cancel_left dis
  refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,na,?_,?_,by simp⟩,hl,by rwa [rest]⟩
  · simpa only [rest] using nb
  · rw [min_union,inf_eq_left.mpr ord]

theorem valid_join {A B : Finset ℕ} {l r : Binary} (hl : Valid ∅ A l) (hr : Valid ∅ B r)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B) :
    Valid ∅ (A∪B) (joinByMin l r) := by
  simp only [joinByMin,valid_labels hl,valid_labels hr]
  split
  · exact join_left hl hr na nb dis (by assumption)
  · rw [union_comm]; exact join_left hr hl nb na dis.symm (by order)

theorem join_score (w : ℕ → ℕ) (l r : Binary) :
    colless w (joinByMin l r) = colless w l+colless w r+|weight w (labels l)-weight w (labels r)| := by
  unfold joinByMin; split
  · rfl
  · simp only [colless]; rw [abs_sub_comm,add_comm (colless w r)]

theorem join_labels (l r : Binary) : labels (joinByMin l r)=labels l∪labels r := by
  unfold joinByMin; split
  · rfl
  · exact union_comm _ _

private theorem weight_add {A B : Finset ℕ} (w : ℕ→ℕ) (dis : Disjoint A B) :
    weight w (A∪B) = weight w A+weight w B := Finset.sum_union dis

/-- An explicit rotation with a large remaining child changes the score by
its weight plus the smaller detached weight, independently of all inner shapes. -/
theorem rotation_gap {A B C : Finset ℕ} {l m r : Binary} (w : ℕ→ℕ)
    (hl : Valid ∅ A l) (hm : Valid ∅ B m) (hr : Valid ∅ C r)
    (ab : Disjoint A B) (bc : Disjoint B C)
    (ord : weight w A≤weight w B) (large : weight w A+weight w B≤weight w C) :
    colless w (joinByMin l (joinByMin m r)) - colless w (joinByMin (joinByMin l m) r) =
      weight w C+weight w A := by
  have apos : 0≤weight w A := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  simp only [join_score,join_labels,valid_labels hl,valid_labels hm,valid_labels hr,
    weight_add w ab,weight_add w bc]
  rw [abs_of_nonpos (by linarith : weight w B-weight w C≤0),
    abs_of_nonpos (by linarith : weight w A-(weight w B+weight w C)≤0),
    abs_of_nonpos (by linarith : weight w A-weight w B≤0),
    abs_of_nonpos (by linarith : weight w A+weight w B-weight w C≤0)]
  ring

private theorem realization (S : Finset ℕ) (ne : S.Nonempty) :
    ∃ t, Valid ∅ S t := by
  let b : Subsets.Block := ⟨S,fun _ => 1,card_pos.mpr ne⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty b.Atom)
  exact ⟨t.val,t.property.1⟩

/-- Witnesses at every unresolved degree at least four, including arbitrary
positive child weights. The deficit is precisely the total weight excluding
the second lightest child. -/
theorem rotation_family (D : Finset ℕ) (w : ℕ→ℕ) (four : 4≤D.card) (pos : ∀ x∈D,0<w x) :
    ∃ a∈D, ∃ b∈D.erase a,
      (∀ x∈D, w a≤w x) ∧ (∀ x∈D.erase a, w b≤w x) ∧ 0 < weight w D-w b ∧
      ∀ r, Valid ∅ ((D.erase a).erase b) r →
        let t := joinByMin (.tip a) (joinByMin (.tip b) r)
        let u := joinByMin (joinByMin (.tip a) (.tip b)) r
        Valid ∅ D t ∧ Valid ∅ D u ∧ colless w t - colless w u = weight w D-w b := by
  have nd : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,smallest⟩ := D.exists_min_image w nd
  have sizeA := card_erase_add_one ha
  obtain ⟨b,hb,second⟩ := (D.erase a).exists_min_image w (card_pos.mp (by omega))
  let C := (D.erase a).erase b
  have sizeB := card_erase_add_one hb
  have count : 2≤C.card := by dsimp [C]; omega
  have nc : C.Nonempty := card_pos.mp (by omega)
  have distinct := (mem_erase.mp hb).1
  have hbin := (mem_erase.mp hb).2
  have aw : (w a:ℚ)≤w b := by exact_mod_cast smallest b hbin
  have bw : (w b:ℚ)>0 := by exact_mod_cast pos b hbin
  have ab : Disjoint ({a} : Finset ℕ) {b} := by simp [distinct,Ne.symm distinct]
  have bc : Disjoint ({b} : Finset ℕ) C := by simp [C]
  have ac : Disjoint ({a} : Finset ℕ) C := by simp [C]
  have cover : ({a} : Finset ℕ) ∪ ({b} ∪ C)=D := by
    simp only [←Finset.insert_eq,C,insert_erase hb,insert_erase ha]
  have mass : weight w {a}+weight w {b}≤weight w C := by
    have lower : (∑ _i ∈ C,(w b:ℚ)) ≤ weight w C :=
      Finset.sum_le_sum (fun x hx => by
        exact_mod_cast second x (mem_erase.mp hx).2)
    simp only [sum_const,nsmul_eq_mul] at lower
    have n : (2:ℚ) ≤ C.card := by exact_mod_cast count
    simp only [weight,sum_singleton]
    change (w a:ℚ)+w b≤weight w C
    nlinarith only [aw,mul_le_mul_of_nonneg_right n bw.le,lower]
  refine ⟨a,ha,b,hb,smallest,second,?_,?_⟩
  · rw [←cover,weight_add w (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),weight_add w bc]
    have apositive : 0 < (w a:ℚ) := by exact_mod_cast pos a ha
    have cpositive : 0≤weight w C := sum_nonneg (fun _ _=>Nat.cast_nonneg _)
    simp only [weight,sum_singleton] at *; linarith
  intro r hr
  let l := Binary.tip a
  let m := Binary.tip b
  have hl : Valid ∅ {a} l := rfl
  have hm : Valid ∅ {b} m := rfl
  have nA := singleton_nonempty a
  have nB := singleton_nonempty b
  have t := valid_join hl (valid_join hm hr nB nc bc) nA (nB.mono subset_union_left) (Finset.disjoint_union_right.mpr ⟨ab,ac⟩)
  have u := valid_join (valid_join hl hm nA nB ab) hr (nA.mono subset_union_left) nc (Finset.disjoint_union_left.mpr ⟨ac,bc⟩)
  rw [cover] at t
  rw [union_assoc,cover] at u
  refine ⟨t,u,?_⟩
  change colless w (joinByMin l (joinByMin m r))-colless w (joinByMin (joinByMin l m) r)=_
  rw [rotation_gap w hl hm hr ab bc (by simpa only [weight,sum_singleton] using aw) mass]
  conv_rhs => rw [←cover,weight_add w (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),weight_add w bc]
  simp [weight]; ring

theorem large_block_spread (D : Finset ℕ) (w : ℕ→ℕ) (four : 4≤D.card) (pos : ∀ x∈D,0<w x) :
    ∃ a∈D, ∃ b∈D.erase a,
      (∀ x∈D, w a≤w x) ∧ (∀ x∈D.erase a, w b≤w x) ∧
      ∃ t u, Valid ∅ D t ∧ Valid ∅ D u ∧
        colless w t - colless w u = weight w D - w b ∧ 0 < weight w D-w b := by
  obtain ⟨a,ha,b,hb,small,second,posGap,family⟩ := rotation_family D w four pos
  have ca := card_erase_add_one ha
  have cb := card_erase_add_one hb
  obtain ⟨r,hr⟩ := realization ((D.erase a).erase b) (card_pos.mp (by omega))
  obtain ⟨ht,hu,gap⟩ := family r hr
  exact ⟨a,ha,b,hb,small,second,_,_,ht,hu,gap,posGap⟩

/-- A pair of distinct scores bounds the uniform variance from below. -/
theorem pair_variance (g : Model) (x y : Outcome g) (different : score g x ≠ score g y) :
    (score g x-score g y)^2 ≤ 2*mass g*variance g := by
  classical
  have ne : x≠y := fun eq => different (congrArg _ eq)
  letI : Nonempty (Outcome g) := ⟨x⟩
  have hm : 0<mass g := by unfold mass; positivity
  have bound := sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({x,y} : Finset (Outcome g)))
    (f:= fun z => (centered g z)^2) (fun z _ _ => sq_nonneg _)
  simp only [Finset.sum_pair ne] at bound
  have cancel : 2*mass g*variance g=2*∑ z,(centered g z)^2 := by
    unfold variance; field_simp; ring
  rw [cancel]
  have split : (score g x-score g y)^2 ≤ 2*((centered g x)^2+(centered g y)^2) := by
    have h := sq_nonneg (centered g x+centered g y)
    unfold centered at *; nlinarith only [h]
  linarith

/-- Quantitative strict positivity for every unresolved polytomy of degree at least four. -/
theorem large_block_variance (D : Finset ℕ) (w : ℕ→ℕ) (four : 4≤D.card) (pos : ∀ x∈D,0<w x) :
    ∃ a∈D, ∃ b∈D.erase a,
      (∀ x∈D,w a≤w x) ∧ (∀ x∈D.erase a,w b≤w x) ∧
      0 < (weight w D-w b)^2 ∧
      (weight w D-w b)^2 ≤ 2*Subsets.N D.card*variance (Subsets.state w D) := by
  obtain ⟨a,ha,b,hb,small,second,t,u,vt,vu,gap,positive⟩ := large_block_spread D w four pos
  obtain ⟨x,hx⟩ := complete ∅ w D.card D (by omega) t vt
  obtain ⟨y,hy⟩ := complete ∅ w D.card D (by omega) u vu
  have es := (realizes ∅ w D.card D (by omega) (by omega) x).2
  have fs := (realizes ∅ w D.card D (by omega) (by omega) y).2
  rw [hx] at es
  rw [hy] at fs
  have scoregap : score (Subsets.state w D) x-score (Subsets.state w D) y = weight w D - w b := by unfold Subsets.state; rw [es,fs,gap]
  have ne : score (Subsets.state w D) x ≠ score (Subsets.state w D) y := by linarith
  have bound := pair_variance (Subsets.state w D) x y ne
  rw [scoregap,Subsets.mass_state w D (by omega)] at bound
  exact ⟨a,ha,b,hb,small,second,sq_pos_of_pos positive,bound⟩

end ConditionalColless
