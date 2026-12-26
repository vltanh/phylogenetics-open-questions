import QuintetImages.OtherShapes

noncomputable section
namespace QuintetImages

/-- The complete balanced fibre relation, including infinite-branch faces. -/
theorem balanced_fibre (x y z x' y' z' : ℝ) (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    balanced x y z = balanced x' y' z' ↔
      x = x' ∧ y*z = y'*z' ∧
        (x*(y*z) = 0 ∨ (y = y' ∧ z = z')) := by
  constructor
  · intro h
    have hd := b_encode_injective h
    have hx := congrArg BData.x hd
    have hr := congrArg BData.r hd
    have hn := congrArg BData.n hd
    dsimp [bParam] at hx hr hn
    subst x'
    refine ⟨rfl,hr,?_⟩
    by_cases hm : x*(y*z) = 0
    · exact Or.inl hm
    · right
      have hs : (x*(y*z))*y^2 = (x*(y*z))*y'^2 := by
        calc
          _ = x*y^3*z := by ring
          _ = x*y'^3*z' := hn
          _ = (x*(y'*z'))*y'^2 := by ring
          _ = _ := by rw [← hr]
      have he : y = y' := (sq_eq_sq₀ hy hy').mp (mul_left_cancel₀ hm hs)
      have hyn : y ≠ 0 := by intro hz; simp [hz] at hm
      refine ⟨he,?_⟩
      rw [← he] at hr
      exact mul_left_cancel₀ hyn hr
  · rintro ⟨hx,hr,hm | ⟨hyz,hzz⟩⟩
    · subst x'
      apply congrArg bEncode
      apply BData.ext
      · rfl
      · exact hr
      · change x*y*z = x*y'*z'
        calc
          _ = x*(y*z) := by ring
          _ = x*(y'*z') := congrArg (fun r : ℝ => x*r) hr
          _ = _ := by ring
      · change x*y^3*z = x*y'^3*z'
        calc
          _ = (x*(y*z))*y^2 := by ring
          _ = 0 := by rw [hm]; ring
          _ = (x*(y*z))*y'^2 := by rw [hm]; ring
          _ = (x*(y'*z'))*y'^2 := by rw [hr]
          _ = _ := by ring
    · subst x'
      subst y'
      subst z'
      rfl

theorem caterpillar_fibre (x y w x' y' w' : ℝ) :
    caterpillar x y w = caterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  constructor
  · intro h
    have hd := c_encode_injective h
    have hx := congrArg CData.x hd
    have hy := congrArg CData.y hd
    have hp := congrArg CData.p hd
    dsimp [cParam] at hx hy hp
    subst x'
    subst y'
    refine ⟨rfl,rfl,?_⟩
    by_cases hm : x*y = 0
    · exact Or.inl hm
    · right
      have hx : x ≠ 0 := by intro h; simp [h] at hm
      have hy : y ≠ 0 := by intro h; simp [h] at hm
      exact mul_left_cancel₀ (mul_ne_zero hx (pow_ne_zero 3 hy)) hp
  · rintro ⟨hx,hy,hm | hw⟩
    · subst x'
      subst y'
      rcases mul_eq_zero.mp hm with hx | hy
      · simp [caterpillar,cParam,hx]
      · simp [caterpillar,cParam,hy]
    · subst x'
      subst y'
      subst w'
      rfl

theorem pseudo_fibre (x y w x' y' w' : ℝ) :
    pseudocaterpillar x y w = pseudocaterpillar x' y' w' ↔
      x = x' ∧ y = y' ∧ (x*y = 0 ∨ w = w') := by
  constructor
  · intro h
    have hd := p_encode_injective h
    have hx := congrArg PData.x hd
    have hy := congrArg PData.y hd
    have hp := congrArg PData.p hd
    dsimp [pParam] at hx hy hp
    subst x'
    subst y'
    refine ⟨rfl,rfl,?_⟩
    by_cases hm : x*y = 0
    · exact Or.inl hm
    · exact Or.inr (mul_left_cancel₀ hm hp)
  · rintro ⟨hx,hy,hm | hw⟩
    · subst x'
      subst y'
      rcases mul_eq_zero.mp hm with hx | hy
      · simp [pseudocaterpillar,pParam,hx]
      · simp [pseudocaterpillar,pParam,hy]
    · subst x'
      subst y'
      subst w'
      rfl

end QuintetImages
