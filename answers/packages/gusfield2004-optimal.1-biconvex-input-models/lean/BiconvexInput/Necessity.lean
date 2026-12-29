module

public import BiconvexInput.EndpointOrder

@[expose] public section
namespace BiconvexInput

theorem outer_end {m : ℕ} (l r t : Fin m → ℕ) (a b : Fin m)
    (extrema : anchors l r a b) (shape : smooth l r t)
    (x : Fin m) (hx : outer l r a b x) : t x ≤ t a ∨ t b ≤ t x := by
  by_contra! no
  have ax := extrema x
  have ea := extrema a
  have aa := shape a x b no.1.le no.2.le
  have ab := extrema b
  rcases hx with rfl|rfl|h|h|⟨w,u,v⟩
  · omega
  · omega
  · omega
  · omega
  · have aw := extrema w
    rcases le_total (t w) (t x) with e|e
    · have := shape w x b e no.2.le
      omega
    · have := shape a x w no.1.le e
      omega

private lemma opposite {m : ℕ} {l r t : Fin m → ℕ} {a b : Fin m}
    (ex : anchors l r a b) (sh : smooth l r t) (ab : t a ≤ t b)
    (x y : Fin m) (rise : rises l r x y) :
    (t a < t x ∨ t a < t y) ∧ (t x < t b ∨ t y < t b) := by
  have exx := ex x
  have exy := ex y
  unfold rises at rise
  constructor
  · by_contra! h
    rcases le_total (t x) (t y) with e|e
    · have := sh x y a e h.2
      omega
    · have := sh y x b e (by omega)
      omega
  · by_contra! h
    rcases le_total (t x) (t y) with e|e
    · have := sh b x y h.1 e
      omega
    · have := sh a y x (by omega) e
      omega

theorem shape_obstruction {m : ℕ} (l r t : Fin m → ℕ) (a b : Fin m)
    (ex : anchors l r a b) (sh : smooth l r t) : noTriple l r a b := by
  have aux (u : Fin m → ℕ) (h : smooth l r u) (ab : u a ≤ u b) : noTriple l r a b := by
    intro x y z hx hy hz d e
    have p := outer_end l r u a b ex h x hx
    have q := outer_end l r u a b ex h y hy
    have v := outer_end l r u a b ex h z hz
    have f := opposite ex h ab x y d
    have g := opposite ex h ab y z e
    have w := opposite ex h ab x z ⟨d.1.trans e.1,d.2.trans e.2⟩
    omega
  rcases le_total (t a) (t b) with h|h
  · exact aux t sh h
  · let N := Finset.univ.sup t
    have le (i : Fin m) : t i ≤ N := Finset.le_sup (f := t) (Finset.mem_univ i)
    refine aux (fun i => N - t i) ?_ (by omega)
    intro x y z p q
    dsimp only at p q
    have := le x
    have := le y
    have := le z
    have := sh z y x (by omega) (by omega)
    omega

end BiconvexInput
