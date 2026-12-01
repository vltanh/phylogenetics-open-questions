module

public import TripletStability

@[expose] public section
namespace TripletStability.Caterpillar

/-- A branch on consecutive positions i,...,i+k along a caterpillar. -/
def spine (i k : ℕ) : Branch ℕ :=
  match k with
  | 0 => .leaf i
  | j+1 => .fork (2*(i:ℝ)-2) (.leaf i) (spine (i+1) j)

theorem mem_spine (i k x : ℕ) : x ∈ leaves (spine i k) ↔ i ≤ x ∧ x ≤ i+k := by
  induction k generalizing i with
  | zero => simp [spine,leaves]; omega
  | succ j ih =>
    simp only [spine,leaves,Finset.mem_union,Finset.mem_singleton,ih]
    omega

theorem proper_spine (i k : ℕ) : Proper (spine i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ j ih =>
    refine ⟨trivial,ih _,Finset.disjoint_left.mpr ?_⟩
    intro x hx hr
    obtain rfl := Finset.mem_singleton.mp hx
    have := (mem_spine _ _ _).mp hr; omega

/-- The graph on n leaves has the edges of the square of the ordinary path. -/
def measured (last i j : ℕ) : Prop :=
  i ≤ last ∧ j ≤ last ∧ i ≠ j ∧ i ≤ j+2 ∧ j ≤ i+2

theorem spine_covered (i k last : ℕ) (U : Finset ℕ) (start : 0 < i) (stop : i+k ≤ last)
    (incl : ∀ x ≤ last, x ∈ U) : Covered U (measured last) (spine i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ j ih =>
    refine ⟨⟨i,by simp [leaves],i+1,(mem_spine _ _ _).mpr ⟨le_rfl,by omega⟩,
      i-1,incl _ (by omega),?_,?_,?_,?_⟩,trivial,ih (i+1) (by omega) (by omega)⟩
    · simp only [leaves,Finset.mem_union,Finset.mem_singleton,mem_spine]
      omega
    all_goals unfold measured; omega

noncomputable def depths (x : ℕ) : ℝ := if x=0 then 1/2 else 2*(x:ℝ)-7/2

theorem spine_dist (i k x y : ℕ) (start : 0 < i) (hx : i ≤ x) (hy : y ≤ i+k) (ne : x < y) :
    dist depths (spine i k) x y = 2*((y:ℝ)-x)-3 := by
  induction k generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases startX : x=i
    · subst x
      have yn : y ≠ i := by omega
      have yn0 : y ≠ 0 := by omega
      have in0 : i ≠ 0 := by omega
      have no : i ∉ leaves (spine (i+1) j) := by rw [mem_spine]; omega
      simp [spine,dist,leaves,yn,no,depths,yn0,in0]
      ring
    · have xin := (mem_spine (i+1) j x).mpr ⟨by omega,by omega⟩
      have yin := (mem_spine (i+1) j y).mpr ⟨by omega,by omega⟩
      simpa [spine,dist,leaves,startX,xin,yin] using ih (i+1) (by omega) (by omega) (by omega)

def tree (m : ℕ) := rooted 0 (spine 1 (m+1))

theorem mem_tree (m x : ℕ) : x ∈ leaves (tree m) ↔ x ≤ m+2 := by
  simp only [tree,rooted,leaves,Finset.mem_union,Finset.mem_singleton,mem_spine]
  omega

theorem count_tree (m : ℕ) : (leaves (tree m)).card = m+3 := by
  have eq : leaves (tree m) = Finset.range (m+3) := by ext x; simp only [mem_tree,Finset.mem_range]; omega
  simp [eq]

theorem proper_tree (m : ℕ) : Proper (tree m) := by
  refine ⟨trivial,proper_spine _ _,Finset.disjoint_left.mpr ?_⟩
  intro x hx hr
  obtain rfl := Finset.mem_singleton.mp hx
  have := (mem_spine _ _ _).mp hr; omega

theorem covered_tree (m : ℕ) :
    Covered (leaves (tree m)) (measured (m+2)) (spine 1 (m+1)) :=
  spine_covered 1 (m+1) (m+2) _ (by omega) (by omega) (fun x hx => (mem_tree _ _).mpr hx)

theorem distance_formula (m x y : ℕ) (xy : x < y) (ym : y ≤ m+2) :
    dist depths (tree m) x y = 2*((y:ℝ)-x)-3 := by
  by_cases h : x=0
  · subst x
    have ne : y ≠ 0 := by omega
    have hn : 0 ∉ leaves (spine 1 (m+1)) := by rw [mem_spine]; omega
    simp [tree,rooted,dist,leaves,ne,hn,depths]; ring
  · have xl := (mem_spine 1 (m+1) x).mpr ⟨by omega,by omega⟩
    have yl := (mem_spine 1 (m+1) y).mpr ⟨by omega,by omega⟩
    simpa only [tree,rooted,dist,leaves,Finset.mem_singleton,h,false_and,↓reduceIte,
      xl,yl,true_and] using spine_dist 1 (m+1) x y (by omega) (by omega) (by omega) xy

theorem covered_changes (m : ℕ) {x y : ℕ} (edge : measured (m+2) x y) :
    |dist depths (tree m) x y| = 1 := by
  obtain ⟨xm,ym,ne,xy,yx⟩ := edge
  have forward (x y : ℕ) (ym : y ≤ m+2) (lt : x < y) (near : y ≤ x+2) :
      |dist depths (tree m) x y| = 1 := by
    rw [distance_formula _ _ _ lt ym]
    rcases (show y=x+1 ∨ y=x+2 by omega) with rfl|rfl <;> push_cast <;> norm_num
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact forward x y ym lt yx
  · rw [dist_symm]; exact forward y x xm gt xy

/-- A valid cover on m+3 leaves attains 2(m+3)-5 exactly at the two extremes. -/
theorem sharp (m : ℕ) :
    Proper (tree m) ∧ (leaves (tree m)).card = m+3 ∧
    Covered (leaves (tree m)) (measured (m+2)) (spine 1 (m+1)) ∧
    (∀ x y, measured (m+2) x y → |dist depths (tree m) x y| = 1) ∧
    |dist depths (tree m) 0 (m+2)| = 2*((m:ℝ)+3)-5 := by
  refine ⟨proper_tree _,count_tree _,covered_tree _,fun _ _ h=>covered_changes _ h,?_⟩
  rw [distance_formula _ _ _ (by omega) le_rfl]; push_cast
  rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])]
  ring

end TripletStability.Caterpillar
