module
public import ShortTBR.Words
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

theorem strip {q : Pt} {P : Pt → Prop} {a b : ℝ} (l u : ℝ → ℝ)
    (lo : a ≤ q.1) (hi : q.1 ≤ b)
    (v : l q.1 ≤ q.2) (w : q.2 ≤ u q.1)
    (la : ∃ A B, ∀ t, l t = A+B*t) (ua : ∃ A B, ∀ t, u t = A+B*t)
    (at_l : Covered P (a,l a)) (at_u : Covered P (a,u a)) (bt_l : Covered P (b,l b)) (bt_u : Covered P (b,u b)) :
    Covered P q := by
  intro f hf
  obtain ⟨r,hr,c⟩ := endpoint (fun z => f (q.1,z)) v w (by
    rw [blend_form hf (q.1,l q.1),blend_form hf (q.1,u q.1),blend_form hf (q.1,q.2)]
    dsimp only
    ring)
  have edge (g : ℝ → ℝ) (ga : ∃ A B, ∀ t, g t = A+B*t)
      (gl : Covered P (a,g a)) (gu : Covered P (b,g b)) (e : r = g q.1) :
      ∃ p, P p ∧ f p ≤ f q := by
    obtain ⟨A,B,d⟩ := ga
    obtain ⟨z,hz,cz⟩ := endpoint (fun x => f (x,g x)) lo hi (by
      rw [blend_form hf (a,g a),blend_form hf (b,g b),blend_form hf (q.1,g q.1)]
      simp only [d]
      ring)
    have h : Covered P (z,g z) := by rcases hz with rfl|rfl <;> assumption
    obtain ⟨p,pp,cp⟩ := h f hf
    exact ⟨p,pp,cp.trans (cz.trans (by rw [← e];exact c))⟩
  exact hr.elim (edge l la at_l bt_l) (edge u ua at_u bt_u)

variable {y : ℝ} {a : Pt}

theorem local_cover (hy : 0 < y) (h : localBox y a) : Covered (localV y) a := by
  obtain ⟨l,u,b,d,e⟩ := h
  obtain ⟨s,s',x,c,_⟩ := limits hy
  have pick (f : Pt → ℝ) (hf : Blend f) (t : ℝ) (tl : 1/2 ≤ t) (tu : t ≤ 1) :
      ∃ v, localV y v ∧ f v ≤ f (t,corr y*t) := by
    obtain ⟨v,hv,j⟩ := endpoint (fun t => f (t,corr y*t)) tl tu (by
      rw [blend_form hf (1/2,corr y*(1/2)),blend_form hf (1,corr y*1),blend_form hf (t,corr y*t)]
      dsimp only
      ring)
    refine ⟨_,?_,j⟩
    rcases hv with rfl|rfl
    · exact Or.inr (Or.inl (by simp [div_eq_mul_inv]))
    exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  have hi : Covered (localV y) (base y,corr y*base y) := by
    intro f hf
    exact pick f hf _ (by unfold base; field_simp;nlinarith) s'.le
  rcases le_total a.1 (base y) with z|z
  · refine strip (fun t => corr y*low y*t) (fun t => corr y*t)
      l z d b ⟨0,corr y*low y,by intro;ring⟩ ⟨0,corr y,by intro;ring⟩
      (Covered.use _ (Or.inl ?_)) (Covered.use _ (Or.inr (Or.inl ?_))) (Covered.use _ (Or.inr (Or.inr (Or.inl ?_)))) hi
    all_goals ext <;> simp [fixed]; ring
  refine strip (fun t => corr y*fixed y + corr y*slope y*(t-base y))
    (fun t => corr y*t) z u e b
    ⟨corr y*(fixed y-slope y*base y),corr y*slope y,by intro; ring⟩
    ⟨0,corr y,by intro;ring⟩
    (Covered.use _ (Or.inr (Or.inr (Or.inl ?_)))) hi
    (Covered.use _ (Or.inr (Or.inr (Or.inr (Or.inl ?_))))) (Covered.use _ (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
  · simp
  · rw [mul_assoc (corr y) (slope y),slope_eq hy]
    ext <;> simp; ring
  · simp

theorem signed_cover (lo : 0 ≤ offset y) (hi : offset y ≤ ceilingM y)
    (h : signedBox y a) : Covered (signedV y) a := by
  obtain ⟨l,u,v,w,d⟩ := h
  have mid : Covered (signedV y) (offset y,3/2) := by
    intro f hf
    obtain ⟨z,hz,g⟩ := endpoint (fun t => f (t,3/2)) lo hi (by
      rw [blend_form hf (0,3/2),blend_form hf (ceilingM y,3/2),blend_form hf (offset y,3/2)]
      dsimp only
      ring)
    refine ⟨_,?_,g⟩
    rcases hz with rfl|rfl <;> simp [signedV]
  have top : Covered (signedV y) (0,3/2) := Covered.use _ (by simp [signedV])
  have start : Covered (signedV y) (offset y,0) := Covered.use _ (by simp [signedV])
  rcases le_total a.1 (offset y) with r|r
  · exact strip (fun _ => 0) (fun _ => 3/2) l r v w
      ⟨0,0,by intro;ring⟩ ⟨3/2,0,by intro;ring⟩ (Covered.use _ (Or.inl rfl)) top start mid
  refine strip (fun t => t-offset y) (fun _ => 3/2) r u d w
    ⟨-offset y,1,by intro;ring⟩ ⟨3/2,0,by intro;ring⟩ (by simpa using start) mid
    (Covered.use _ ?_) (Covered.use _ ?_) <;> simp [signedV]

end ShortTBR
