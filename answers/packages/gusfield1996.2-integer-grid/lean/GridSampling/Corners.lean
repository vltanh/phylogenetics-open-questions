module
public import GridSampling.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Rays and motion along a tight row yield corners that share no tight inequality. -/
@[expose] public noncomputable section
namespace GridSampling

variable {rows : List Halfplane}

theorem ray_term (r : Halfplane) (x y a b t : ℝ) :
    term r (x+t*a) (y+t*b) = term r x y + t*term r a b := by unfold term; ring

theorem zero_velocity (x a R : ℝ) (h : ∀ t : ℝ, 0≤t → |x+t*a| ≤ R) : a = 0 := by
  have h0 := abs_le.mp (h 0 le_rfl)
  simp at h0
  rcases lt_trichotomy a 0 with hn|he|hp
  · have ht : 0 ≤ (-R-x-1)/a := div_nonneg_of_nonpos (by linarith) hn.le
    have s := abs_le.mp (h _ ht)
    rw [div_mul_cancel₀ _ hn.ne] at s
    linarith
  · exact he
  have ht : 0 ≤ (R-x+1)/a := div_nonneg (by linarith) hp.le
  have s := abs_le.mp (h _ ht)
  rw [div_mul_cancel₀ _ hp.ne'] at s
  linarith

theorem hit (hb : bounded rows) {x y : ℝ} (hx : closed rows x y) (a b : ℝ)
    (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ closed rows (x+t*a) (y+t*b) ∧
      ∃ r ∈ rows, 0 < term r a b ∧ term r (x+t*a) (y+t*b) = r.c := by
  classical
  let S := rows.toFinset.filter (fun r => 0 < term r a b)
  have ne : S.Nonempty := by
    by_contra hn
    have un : ∀ t : ℝ, 0 ≤ t → closed rows (x+t*a) (y+t*b) := by
      intro t ht r hr
      have no : term r a b ≤ 0 :=
        le_of_not_gt (fun g => hn ⟨r,by simp [S,hr,g]⟩)
      rw [ray_term]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht no)).trans (hx _ hr)
    obtain ⟨R,H⟩ := hb
    exact nz.elim (fun e => e (zero_velocity x a R (fun t h => (H _ _ (un t h)).1)))
      (fun e => e (zero_velocity y b R (fun t h => (H _ _ (un t h)).2)))
  let time (r : Halfplane) := ((r.c:ℝ)-term r x y)/term r a b
  obtain ⟨r,hr,hmin⟩ := S.exists_min_image time ne
  obtain ⟨hr,hp⟩ : r ∈ rows ∧ 0 < term r a b := by simpa [S] using hr
  have ht : 0 ≤ time r := div_nonneg (sub_nonneg.mpr (hx r hr)) hp.le
  refine ⟨time r,ht,?_,r,hr,hp,?_⟩
  · intro s hs
    rw [ray_term]
    by_cases p : 0 < term s a b
    · have h := (le_div_iff₀ p).mp (hmin s (by simp [S,hs,p]))
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt p))).trans
      (hx _ hs)
  rw [ray_term,show time r * term r a b = (r.c:ℝ)-term r x y from div_mul_cancel₀ _ hp.ne']
  ring

def det (r s : Halfplane) : ℤ := r.a*s.b-r.b*s.a
def Corner (rows : List Halfplane) (x y : ℝ) :=
  closed rows x y ∧ ∃ r ∈ rows, ∃ s ∈ rows, det r s ≠ 0 ∧
    term r x y = r.c ∧ term s x y = s.c

theorem ends (hb : bounded rows) {x y : ℝ} (hx : closed rows x y)
    (r : Halfplane) (hr : r ∈ rows) (tight : term r x y = r.c) :
    ∃ u v w z, Corner rows u v ∧ Corner rows w z ∧
      ∀ s ∈ rows, term s x y < s.c → term s u v < s.c ∨ term s w z < s.c := by
  have nz : (r.b:ℝ) ≠ 0 ∨ -(r.a:ℝ) ≠ 0 := by
    simp only [neg_ne_zero,Ne,Int.cast_eq_zero]; exact r.normal.symm
  obtain ⟨t,ht,h1,p,hp,pt,pe⟩ := hit hb hx r.b (-r.a) nz
  obtain ⟨u,hu,h2,q,hq,qu,qe⟩ := hit hb hx (-r.b) r.a (by simpa using nz)
  refine ⟨_,_,_,_,⟨h1,r,hr,p,hp,?_,?_,pe⟩,⟨h2,r,hr,q,hq,?_,?_,qe⟩,?_⟩
  · have h : 0 < -(det r p:ℝ) := by unfold det; push_cast; unfold term at pt; linarith
    exact fun e => by simp [e] at h
  · rw [ray_term,tight]; unfold term; ring
  · have h : 0 < (det r q:ℝ) := by unfold det; push_cast; unfold term at qu; linarith
    exact fun e => by simp [e] at h
  · rw [ray_term,tight]; unfold term; ring
  intro s _ hs
  rw [ray_term,ray_term]
  rcases le_total (term s r.b (-r.a)) 0 with h|h
  · left; exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht h)) hs
  right
  have h' : term s (-r.b) r.a ≤ 0 := by unfold term at *; linarith
  exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu h')) hs

theorem spanning (hb : bounded rows) (nonempty : ∃ x y, inside rows x y) :
    ∃ x y u v w z, Corner rows x y ∧ Corner rows u v ∧ Corner rows w z ∧
      ∀ s ∈ rows, term s x y < s.c ∨ term s u v < s.c ∨ term s w z < s.c := by
  obtain ⟨a,b,h⟩ := nonempty
  have hc : closed rows a b := fun r hr => (h _ hr).le
  obtain ⟨_,_,hf,r,hr,_,he⟩ := hit hb hc 1 0 (by simp)
  obtain ⟨x,y,_,_,hxy,_⟩ := ends hb hf r hr he
  have direction : a-x ≠ 0 ∨ b-y ≠ 0 := by
    by_contra! hz
    obtain ⟨s,hs,_,_,_,e,_⟩ := hxy.2
    rw [←sub_eq_zero.mp hz.1,←sub_eq_zero.mp hz.2] at e
    exact (h _ hs).ne e
  obtain ⟨t,ht,htd,p,hp,_,pe⟩ := hit hb hc (a-x) (b-y) direction
  obtain ⟨u,v,w,z,hu,hw,hz⟩ := ends hb htd p hp pe
  refine ⟨x,y,u,v,w,z,hxy,hu,hw,?_⟩
  intro s hs
  rcases lt_or_ge (term s x y) s.c with e|e
  · exact Or.inl e
  right
  apply hz s hs
  rw [ray_term]
  have no : term s (a-x) (b-y) ≤ 0 := by
    have := h s hs
    unfold term at *
    linarith
  exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht no)) (h s hs)
end GridSampling
