module

public import BiconvexInput.Necessity

@[expose] public section
namespace BiconvexInput

private lemma pack_order {m v w : ℕ} {x y : Fin m}
    (e : v*m + x.val ≤ w*m + y.val) : v ≤ w := by
  by_contra! h
  have := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at this
  omega

theorem endpoint_injective {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (a b : Fin m) :
    Function.Injective (endpointRank n l r a b) := by
  intro x y h
  unfold endpointRank at h
  have e := le_antisymm (pack_order h.le) (pack_order h.ge)
  rw [e] at h
  exact Fin.ext (by omega)

private lemma low_chain {m : ℕ} {l r : Fin m → ℕ} {a b : Fin m}
    {x y : Fin m} (hx : outer l r a b x) (hy : outer l r a b y)
    (nx : ¬ earlier l r a b x) (ny : ¬ earlier l r a b y) :
    (l x ≤ l y ∧ r y ≤ r x) ∨ (l y ≤ l x ∧ r x ≤ r y) := by
  have h : ¬ rises l r x y := fun e => ny ⟨x,hx,e⟩
  have k : ¬ rises l r y x := fun e => nx ⟨y,hy,e⟩
  unfold rises at h k
  omega

private lemma high_chain {m : ℕ} {l r : Fin m → ℕ} {a b : Fin m}
    (ok : noTriple l r a b) {x y : Fin m} (hx : outer l r a b x) (hy : outer l r a b y)
    (px : earlier l r a b x) (py : earlier l r a b y) :
    (l x ≤ l y ∧ r y ≤ r x) ∨ (l y ≤ l x ∧ r x ≤ r y) := by
  obtain ⟨u,hu,ux⟩ := px
  obtain ⟨v,hv,vy⟩ := py
  have h : ¬ rises l r x y := ok u x y hu hx hy ux
  have k : ¬ rises l r y x := ok v y x hv hy hx vy
  unfold rises at h k
  omega

theorem endpoint_blocks {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b)
    (x y : Fin m) (e : endpointRank n l r a b x ≤ endpointRank n l r a b y) :
    ((outer l r a b y ∧ ¬ earlier l r a b y) → l y ≤ l x) ∧
    (¬ (outer l r a b x ∧ ¬ earlier l r a b x) → l x ≤ l y) ∧
    ((outer l r a b x ∧ earlier l r a b x) → r y ≤ r x) ∧
    (¬ (outer l r a b y ∧ earlier l r a b y) → r x ≤ r y) := by
  classical
  have k := pack_order e
  have vx := valid x
  have vy := valid y
  have ea := ex x
  have eb := ex y
  have left : outer l r a b x → ¬ earlier l r a b x → r x ≤ r a := by
    intro _ nx
    by_contra! gt
    exact nx ⟨a,Or.inl rfl,by unfold rises; omega⟩
  have right : outer l r a b y → earlier l r a b y → l b ≤ l y := by
    rintro oy ⟨i,oi,d⟩
    by_contra! gt
    exact ok i y b oi oy (Or.inr (Or.inl rfl)) d (by unfold rises; omega)
  unfold bucket at k
  by_cases hx : outer l r a b x
  · by_cases hy : outer l r a b y
    · by_cases px : earlier l r a b x <;> by_cases py : earlier l r a b y <;>
        simp [hx,hy,px,py] at k ⊢
      · have := high_chain ok hx hy px py
        omega
      · omega
      · have := low_chain hx hy px py
        omega
    · have ra : r a ≤ r y := by by_contra! h; exact hy (Or.inr (Or.inr (Or.inl h)))
      by_cases px : earlier l r a b x
      · simp only [hx,px,hy,ite_true,ite_false] at k
        omega
      · simp [hx,hy,px]
        exact (left hx px).trans ra
  · have lb : l x ≤ l b := by by_contra! h; exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    by_cases hy : outer l r a b y
    · by_cases py : earlier l r a b y
      · simp [hx,hy,py]
        exact lb.trans (right hy py)
      · simp only [hx,hy,py,ite_true,ite_false] at k
        omega
    · have h : ¬ (l x < l y ∧ r y < r x) :=
        fun t => hy (Or.inr (Or.inr (Or.inr (Or.inr ⟨x,t⟩))))
      have g : ¬ (l y < l x ∧ r x < r y) :=
        fun t => hx (Or.inr (Or.inr (Or.inr (Or.inr ⟨y,t⟩))))
      simp only [hx,hy,ite_false] at k
      simp [hx,hy]
      omega

theorem endpoint_shape {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b) :
    smooth l r (endpointRank n l r a b) := by
  intro x y z axy ayz
  obtain ⟨p,_,_,q⟩ := endpoint_blocks l r a b valid ex ok x y axy
  obtain ⟨_,u,v,_⟩ := endpoint_blocks l r a b valid ex ok y z ayz
  constructor
  · by_cases h : outer l r a b y ∧ ¬ earlier l r a b y
    · exact (p h).trans (le_max_left _ _)
    · exact (u h).trans (le_max_right _ _)
  · by_cases h : outer l r a b y ∧ earlier l r a b y
    · exact (min_le_right _ _).trans (v h)
    · exact (min_le_left _ _).trans (q h)

theorem endpoint_order {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b) :
    Function.Injective (endpointRank n l r a b) ∧
      RowConvex (intervals n l r) Fin.val ∧
      RowConvex (fun j i => intervals n l r i j) (endpointRank n l r a b) := by
  refine ⟨endpoint_injective n l r a b,?_,?_⟩
  · intro i x y z p q hx hz
    exact ⟨hx.1.trans p,q.trans hz.2⟩
  · apply (columns_iff l r _ (fun i => (valid i).2)).mpr
    exact shape_columns _ _ _ (endpoint_shape l r a b valid ex ok)

theorem endpoint_criterion {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (br : bridges l r) (ex : anchors l r a b) :
    Biconvex (intervals n l r) ↔ noTriple l r a b := by
  constructor
  · rintro ⟨t,_,inj,_,_,c⟩
    exact shape_obstruction l r t a b ex (columns_shape l r t valid br
      ((columns_iff l r t (fun i => (valid i).2)).mp c) inj)
  · intro h
    obtain ⟨inj,c,d⟩ := endpoint_order l r a b valid ex h
    exact ⟨endpointRank n l r a b,Fin.val,inj,Fin.val_injective,c,d⟩

theorem choose_anchors {m : ℕ} (l r : Fin m → ℕ) (p : 0 < m) :
    ∃ a b, anchors l r a b := by
  have all : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,p⟩,Finset.mem_univ _⟩
  obtain ⟨u,_,low⟩ := Finset.exists_min_image _ l all
  obtain ⟨v,_,high⟩ := Finset.exists_max_image _ r all
  let first := Finset.univ.filter (fun i => l i = l u)
  let last := Finset.univ.filter (fun i => r i = r v)
  obtain ⟨a,ha,ra⟩ := Finset.exists_max_image first r ⟨u,by simp [first]⟩
  obtain ⟨b,hb,lb⟩ := Finset.exists_min_image last l ⟨v,by simp [last]⟩
  have la := (Finset.mem_filter.mp ha).2
  have rb := (Finset.mem_filter.mp hb).2
  refine ⟨a,b,?_⟩
  intro i
  rw [la,rb]
  refine ⟨low i (Finset.mem_univ _),high i (Finset.mem_univ _),?_,?_⟩
  · exact fun h => ra i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact fun h => lb i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end BiconvexInput
