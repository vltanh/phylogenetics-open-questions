module
public import Coordinates
@[expose] public section
namespace WeightedSunlet

def largeC (s m l : ℝ) := s+m+l
def smallC (s m l : ℝ) := m+l-s
noncomputable def shortGap (C u : ℝ) := (C-u)/2
noncomputable def longGap (C u : ℝ) := (C+u)/2

theorem triangle_candidates (s m l C : ℝ) (order : s ≤ m ∧ m ≤ l) (h : fits (triple s m l) C) :
    C=largeC s m l ∨ C=smallC s m l := by
  rcases h with h|h
  · exact Or.inl h
  · simp only [triple,min_eq_left order.2,min_eq_left order.1] at h
    right;unfold smallC;linarith

theorem smaller_positive (s m l : ℝ) : l < smallC s m l ↔ s < m := by unfold smallC; constructor <;> intro h <;> linarith

/-- For an open set of contrast triples, both circumferences admit positive
edge lengths. Reducing the circumference shifts every pendant stem by s/2. -/
theorem two_triangle_families {s m l : ℝ} (ps : 0 < s) (sm : s < m) (ml : m ≤ l) :
    let C := largeC s m l
    let K := smallC s m l
    K < C ∧ 0 < shortGap C s ∧ 0 < shortGap C m ∧ 0 < shortGap C l ∧
      0 < longGap K s ∧ 0 < shortGap K m ∧ 0 < shortGap K l ∧
      shortGap C s+shortGap C m+shortGap C l=C ∧ longGap K s+shortGap K m+shortGap K l=K ∧
      (∀ u, u=s ∨ u=m ∨ u=l → delta C (shortGap C u)=u ∧ delta K (shortGap K u)=u) ∧
      delta K (longGap K s)=s ∧ (C-K)/4=s/2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [largeC,smallC,shortGap,longGap]; linarith)
  · intro u h
    have pos : 0 ≤ u := by rcases h with h|h|h <;> linarith
    have same (z : ℝ) : delta z (shortGap z u) = u := by
      unfold delta shortGap
      rw [show z-2*((z-u)/2)=u by ring,abs_of_nonneg pos]
    exact ⟨same _,same _⟩
  · unfold delta longGap
    rw [show smallC s m l-2*((smallC s m l+s)/2)= -s by ring,abs_neg,abs_of_pos ps]

theorem stem_shift {C K s p q : ℝ} (change : C-K=2*s) :
    2*((p+s/2)+(q+s/2))+K=2*(p+q)+C := by linarith

end WeightedSunlet
