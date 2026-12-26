module
public import MetricPieces.Scale
@[expose] public noncomputable section
namespace MetricPieces
open Finset
variable {X : Type} {s t : Finset X} {u : X → X → ℝ}

theorem TreeOn.triangle (g : TreeOn s u)
    (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) (i : X) (hi : i ∈ s) :
    u x y ≤ u x i + u y i := by
  simpa [g.diag i hi] using g.four x hx y hy i hi i hi

variable [DecidableEq X] {f : X → X} {a : X → X → X → ℝ}

theorem home (p : Projection s t f) (i : X) (hi : i ∈ t) : i ∈ fibre s f i :=
  mem_filter.mpr ⟨p.sub hi,p.fix i hi⟩

private theorem upper (p : Projection s t f) (g : TreeOn t u)
    (q : ∀ i ∈ t, TreeOn (fibre s f i) (a i))
    (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) :
    join f u a x y ≤ a (f x) x (f x) + u (f x) (f y) + a (f y) y (f y) := by
  unfold join
  split
  · next e =>
      have m := p.maps y hy
      rw [e,g.diag _ m,add_zero]
      exact (q _ m).triangle x (mem_filter.mpr ⟨hx,e⟩) y
        (mem_filter.mpr ⟨hy,rfl⟩) _ (home p _ m)
  exact le_rfl

private theorem shared (p : Projection s t f) (gU : TreeOn t u)
    (q : ∀ i ∈ t, TreeOn (fibre s f i) (a i))
    (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) (z : X) (hz : z ∈ s)
    (w : X) (hw : w ∈ s) (e : f z = f x) :
    join f u a x y + join f u a z w ≤
      max (join f u a x z + join f u a y w) (join f u a x w + join f u a y z) := by
  have h := p.maps x hx
  have g := q _ h
  have xx : x ∈ fibre s f (f x) := mem_filter.mpr ⟨hx,rfl⟩
  have zz : z ∈ fibre s f (f x) := mem_filter.mpr ⟨hz,e⟩
  have ii := home p _ h
  by_cases b : f y = f x
  · have yy : y ∈ fibre s f (f x) := mem_filter.mpr ⟨hy,b⟩
    by_cases c : f w = f x
    · simpa only [join,e,b,c,ite_true] using g.four x xx y yy z zz w (mem_filter.mpr ⟨hw,c⟩)
    simp only [join,e,b,ite_true,ite_eq_right (Ne.symm c)]
    rcases le_max_iff.mp (g.four x xx y yy z zz _ ii) with d|d
    · exact le_max_of_le_left (by linarith only [d])
    · exact le_max_of_le_right (by linarith only [d])
  by_cases c : f w = f x
  · have ww : w ∈ fibre s f (f x) := mem_filter.mpr ⟨hw,c⟩
    simp only [join,e,c,ite_true,ite_eq_right (Ne.symm b),ite_eq_right b]
    rcases le_max_iff.mp (g.four x xx _ ii z zz w ww) with d|d
    · exact le_max_of_le_left (by linarith only [d,gU.sym _ h _ (p.maps y hy),g.sym _ ii w ww])
    · exact le_max_of_le_right (by linarith only [d,gU.sym _ h _ (p.maps y hy),g.sym _ ii z zz])
  apply le_max_of_le_right
  simp only [join,e,ite_eq_right (Ne.symm b),ite_eq_right (Ne.symm c),ite_eq_right b]
  linarith only [gU.sym _ (p.maps x hx) _ (p.maps y hy)]

theorem tree_join {X : Type} [DecidableEq X] (s t : Finset X) (f : X → X)
    (u : X → X → ℝ) (a : X → X → X → ℝ) (p : Projection s t f)
    (g : TreeOn t u) (q : ∀ i ∈ t, TreeOn (fibre s f i) (a i)) :
    TreeOn s (join f u a) := by
  have symm (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) :
      join f u a x y = join f u a y x := by
    by_cases e : f x = f y
    · simp only [join,e,ite_true]
      exact (q _ (p.maps y hy)).sym x (mem_filter.mpr ⟨hx,e⟩) y (mem_filter.mpr ⟨hy,rfl⟩)
    simp only [join,ite_eq_right e,ite_eq_right (Ne.symm e)]
    linarith only [g.sym _ (p.maps x hx) _ (p.maps y hy)]
  refine ⟨?_,symm,?_⟩
  · intro x hx
    simp only [join,ite_true]
    exact (q _ (p.maps x hx)).diag _ (mem_filter.mpr ⟨hx,rfl⟩)
  intro x hx y hy z hz w hw
  by_cases b : f z = f x
  · exact shared p g q x hx y hy z hz w hw b
  by_cases c : f w = f x
  · rw [symm z hz w hw,max_comm]
    exact shared p g q x hx y hy w hw z hz c
  by_cases d : f w = f y
  · rw [symm x hx y hy,symm z hz w hw,add_comm (join f u a x z),add_comm (join f u a x w)]
    exact shared p g q y hy x hx w hw z hz d
  by_cases e : f z = f y
  · rw [symm x hx y hy,max_comm,add_comm (join f u a x z),add_comm (join f u a x w)]
    exact shared p g q y hy x hx z hz w hw e
  apply (add_le_add (upper p g q x hx y hy) (upper p g q z hz w hw)).trans
  simp only [join,ite_eq_right (Ne.symm b),ite_eq_right (Ne.symm c),
    ite_eq_right (Ne.symm d),ite_eq_right (Ne.symm e)]
  rcases le_max_iff.mp (g.four _ (p.maps x hx) _ (p.maps y hy) _
    (p.maps z hz) _ (p.maps w hw)) with h|h
  · exact le_max_of_le_left (by linarith only [h])
  · exact le_max_of_le_right (by linarith only [h])

end MetricPieces
