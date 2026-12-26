import RotationSpread

namespace ConditionalColless
open Finset Subsets

private theorem unordered_join {l r l' r' : Binary} (h : joinByMin l r=joinByMin l' r') :
    (l=l' ∧ r=r') ∨ (l=r' ∧ r=l') := by
  unfold joinByMin at h
  split at h <;> split at h <;> simp only [Binary.fork.injEq] at h <;> tauto

private theorem join_cancel (l : Binary) {x y : Binary} (h : joinByMin l x=joinByMin l y) : x=y := by
  rcases unordered_join h with e|e
  · exact e.2
  · exact e.2.trans e.1

private theorem not_tip_join (a : ℕ) (s t : Binary) : Binary.tip a≠joinByMin s t := by
  unfold joinByMin; split <;> simp

private theorem paired_variance {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : β→ℚ) (L R : α→β) (left : Function.Injective L) (right : Function.Injective R)
    (dis : ∀ x y,L x≠R y) (d : ℚ) (gap : ∀ x,f (L x)-f (R x)=d) :
    (Fintype.card α:ℚ)*d^2 ≤ 2*(Fintype.card β:ℚ)*var f := by
  classical
  let g (p : Bool×α) := if p.1 then R p.2 else L p.2
  have inj : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    cases i <;> cases j
    · exact Prod.ext rfl (left e)
    · exact False.elim (dis x y e)
    · exact False.elim (dis y x e.symm)
    · exact Prod.ext rfl (right e)
  let v (z:β) := (f z-average f)^2
  have upper := sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (univ.image g))
    (f:=v) (fun z _ _ => sq_nonneg _)
  rw [sum_image (fun _ _ _ _ h=>inj h)] at upper
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,g,Bool.false_eq_true,↓reduceIte] at upper
  have lower (x : α) : d^2 ≤ 2*(v (L x)+v (R x)) := by
    rw [←gap x]
    dsimp [v]
    nlinarith only [sq_nonneg ((f (L x)-average f)+(f (R x)-average f))]
  have add := sum_le_sum (s:=@univ α _) (fun x _=>lower x)
  simp only [sum_const, card_univ, nsmul_eq_mul, ←mul_sum,sum_add_distrib] at add
  have pos : (Fintype.card β:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have clear : 2*(Fintype.card β:ℚ)*var f=2*∑ z,v z := by
    change 2*(Fintype.card β:ℚ)*((∑ z,v z)/(Fintype.card β:ℚ)) = _
    field_simp; ring
  rw [clear]
  linarith

/-- All resolutions of the remaining d−2 children yield disjoint pairs with
the same gap. The ratio N_d/N_(d−2) is only quadratic in d. -/
theorem paired_rotation_bound (D : Finset ℕ) (w : ℕ→ℕ) (four : 4≤D.card)
    (pos : ∀ x∈D,0<w x) :
    ∃ a∈D, ∃ b∈D.erase a,
      (∀ x∈D,w a≤w x) ∧ (∀ x∈D.erase a,w b≤w x) ∧
      (weight w D-w b)^2 ≤ 2*(2*(D.card:ℚ)-3)*(2*(D.card:ℚ)-5)*variance (state w D) := by
  obtain ⟨a,ha,b,hb,small,second,_,family⟩ := rotation_family D w four pos
  let C := (D.erase a).erase b
  have ca := card_erase_add_one ha
  have cb := card_erase_add_one hb
  have size : D.card=C.card+2 := by dsimp [C]; omega
  have few : 2≤C.card := by omega
  let inner : Block := ⟨C,w,by omega⟩
  let outer : Block := ⟨D,w,by omega⟩
  let L (z:inner.Atom) : outer.Atom := ⟨_,(family z.val z.property.1).1,by simp⟩
  let R (z:inner.Atom) : outer.Atom := ⟨_,(family z.val z.property.1).2.1,by simp⟩
  have left : Function.Injective L := by
    intro x y h
    exact Subtype.ext (join_cancel _ (join_cancel _ (congrArg Subtype.val h)))
  have right : Function.Injective R := by
    intro x y h
    exact Subtype.ext (join_cancel _ (congrArg Subtype.val h))
  have dis (x y : inner.Atom) : L x ≠ R y := by
    intro eq
    have h := congrArg Subtype.val eq
    rcases unordered_join h with h|h
    · exact not_tip_join a _ _ h.1
    · have e := congrArg labels h.1
      rw [show labels y.val=C from valid_labels y.property.1] at e
      have haC : a∈C := e ▸ mem_singleton_self a
      exact (mem_erase.mp (mem_erase.mp haC).2).1 rfl
  have bound := paired_variance (fun t:outer.Atom => colless w t.val) L R left right dis
    (weight w D-w b) (fun x => (family x.val x.property.1).2.2)
  rw [count_block inner,count_block outer,variance_block outer] at bound
  change N C.card*(weight w D-w b)^2 ≤ 2*N D.card*(grouped D D (localNoise w)/N D.card) at bound
  rw [←state_variance D w (by omega)] at bound
  have ratio : N D.card = (2*(D.card:ℚ)-3)*(2*(D.card:ℚ)-5)*N C.card := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1≤C.card by omega)
    have e : C.card=k+1 := by omega
    rw [size,e]; simp only [N,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]; ring
  rw [ratio] at bound
  have pc := N_pos (show 0<C.card by omega)
  refine ⟨a,ha,b,hb,small,second,?_⟩
  apply le_of_mul_le_mul_left (a:=N C.card) _ pc
  convert bound using 1; ring

end ConditionalColless
