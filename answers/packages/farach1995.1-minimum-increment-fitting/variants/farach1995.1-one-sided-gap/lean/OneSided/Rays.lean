import OneSided.Defs

namespace OneSided

-- Distance along rays of a star, including the origin on any ray.
noncomputable def rayD {R : Type*} [DecidableEq R] (p q : R × ℝ) : ℝ :=
  if p.1 = q.1 then
    if p.2 ≤ q.2 then q.2 - p.2 else p.2 - q.2
  else p.2 + q.2

theorem ray_symm {R : Type*} [DecidableEq R] (p q : R × ℝ) :
    rayD p q = rayD q p := by
  unfold rayD
  split_ifs <;> (try simp_all) <;> linarith

theorem ray_bounds {R : Type*} [DecidableEq R] (p q : R × ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) :
    0 ≤ rayD p q ∧ rayD p q ≤ p.2 + q.2 ∧
      p.2 - q.2 ≤ rayD p q ∧ q.2 - p.2 ≤ rayD p q := by
  unfold rayD
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem ray_origin {R : Type*} [DecidableEq R] (r : R) (p : R × ℝ)
    (hp : 0 ≤ p.2) : rayD (r, 0) p = p.2 := by
  simp [rayD, hp]

set_option maxHeartbeats 0 in
theorem ray_triangle {R : Type*} [DecidableEq R] (p q s : R × ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hs : 0 ≤ s.2) :
    rayD p s ≤ rayD p q + rayD q s := by
  obtain ⟨rp, dp⟩ := p
  obtain ⟨rq, dq⟩ := q
  obtain ⟨rs, ds⟩ := s
  simp only [rayD, Prod.fst, Prod.snd] at *
  split_ifs <;> (try simp_all) <;> linarith

set_option maxHeartbeats 0 in
theorem ray_four {R : Type*} [DecidableEq R] (w x y z : R × ℝ)
    (hw : 0 ≤ w.2) (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) (hz : 0 ≤ z.2) :
    rayD w x + rayD y z ≤ rayD w y + rayD x z ∨
    rayD w x + rayD y z ≤ rayD w z + rayD x y := by
  obtain ⟨rw, dw⟩ := w
  obtain ⟨rx, dx⟩ := x
  obtain ⟨ry, dy⟩ := y
  obtain ⟨rz, dz⟩ := z
  by_contra! hn
  rcases hn with ⟨h1, h2⟩
  simp only [rayD, Prod.fst, Prod.snd] at *
  split_ifs at h1 h2 <;> (try simp_all) <;> linarith

theorem ray_tree {X R : Type*} [DecidableEq R] (P : X → R × ℝ)
    (h : ∀ x, 0 ≤ (P x).2) : TreeLike (fun x y => rayD (P x) (P y)) where
  zero x := by simp [rayD]
  nonneg x y := (ray_bounds (P x) (P y) (h x) (h y)).1
  symm x y := ray_symm (P x) (P y)
  tri x y z := ray_triangle (P x) (P y) (P z) (h x) (h y) (h z)
  four w x y z := ray_four (P w) (P x) (P y) (P z) (h w) (h x) (h y) (h z)

-- Adding a pendant of length 1/2 at every label adds exactly 1 off diagonal.
noncomputable def pad {X : Type*} [DecidableEq X] (d : X → X → ℝ) (x y : X) : ℝ :=
  if x = y then 0 else d x y + 1

theorem pad_tree {X : Type*} [DecidableEq X] (d : X → X → ℝ)
    (T : TreeLike d) : TreeLike (pad d) := by
  have pz (x : X) : pad d x x = 0 := by simp [pad]
  have ps (x y : X) : pad d x y = pad d y x := by
    by_cases h : x = y
    · subst y; rfl
    · simp [pad, h, Ne.symm h, T.symm x y]
  have pn (x y : X) : 0 ≤ pad d x y := by
    unfold pad
    split_ifs
    · norm_num
    · linarith [T.nonneg x y]
  have pt (x y z : X) : pad d x z ≤ pad d x y + pad d y z := by
    by_cases hxy : x = y
    · subst y; simp [pz]
    by_cases hyz : y = z
    · subst z; simp [pz]
    by_cases hxz : x = z
    · subst z; linarith [pz x, pn x y, pn y x]
    simp only [pad, if_neg hxy, if_neg hyz, if_neg hxz]
    linarith [T.tri x y z]
  refine ⟨pz, pn, ps, pt, ?_⟩
  intro a b c e
  by_cases hab : a = b
  · subst b
    left
    linarith [pz a, pt c a e, ps c a]
  by_cases hce : c = e
  · subst e
    left
    linarith [pz c, pt a c b, ps c b]
  by_cases hac : a = c
  · subst c
    right
    linarith [ps a b]
  by_cases hae : a = e
  · subst e
    left
    linarith [ps a b, ps a c]
  by_cases hbc : b = c
  · subst c
    left
    exact le_rfl
  by_cases hbe : b = e
  · subst e
    right
    linarith [ps b c]
  rcases T.four a b c e with h | h
  · left
    simp only [pad, if_neg hab, if_neg hce, if_neg hac, if_neg hbe]
    linarith
  · right
    simp only [pad, if_neg hab, if_neg hce, if_neg hae, if_neg hbc]
    linarith

end OneSided
