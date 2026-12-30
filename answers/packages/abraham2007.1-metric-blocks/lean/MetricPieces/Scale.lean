module
public import MetricPieces.Defs
@[expose] public noncomputable section
namespace MetricPieces
open Finset
variable {X : Type} {s t : Finset X} {f : X → X} {m : Distance X}

theorem Distance.nn (a : Distance X) (x y : X) : 0 ≤ a.d x y := by
  by_cases h : x = y
  · rw [h,a.diag]
  exact (a.pos x y h).le

theorem Distance.route (a : Distance X) (x y u v : X) :
    a.d x y ≤ a.d x u + a.d y v + a.d u v := by
  linarith only [a.tri x u y,a.tri u v y,a.sym y v]

private theorem drop [DecidableEq X] (p : Projection s t f) (r r' : ℝ)
    (i : ∀ x ∈ s, ∀ y ∈ s, f x = f y → m.d x y ≤ r)
    (o : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → m.d x (f x) + m.d y (f y) ≤ r)
    (a b : X) (hb : b ∈ t) (ne : a ≠ b) (hr : r + m.d a b < r') :
    ∃ g, Cover m s (t.erase a) g r' := by
  have lt : r < r' := by linarith only [hr,m.pos a b ne]
  let g (x : X) := if f x = a then b else f x
  refine ⟨g, ⟨⟨Subset.trans (erase_subset _ _) p.sub, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x hx
    dsimp [g]
    split
    · exact mem_erase.mpr ⟨ne.symm,hb⟩
    · exact mem_erase.mpr ⟨by assumption,p.maps x hx⟩
  · intro x hx
    obtain ⟨n,h⟩ := mem_erase.mp hx
    simp [g,p.fix x h,n]
  · intro x hx y hy e
    by_cases h : f x = f y
    · exact lt_of_le_of_lt (i x hx y hy h) lt
    have q := o x hx y hy h
    have z := m.route x y (f x) (f y)
    by_cases u : f x = a <;> by_cases v : f y = a <;> simp [g,u,v] at e
    · exact (h (u.trans v.symm)).elim
    · rw [u,← e] at z q
      linarith only [q,z,hr]
    · rw [v,e] at z q
      linarith only [q,z,hr,m.sym a b]
    · exact (h e).elim
  · intro x hx y hy e
    have h : f x ≠ f y := fun he => e (by simp [g,he])
    have q := o x hx y hy h
    by_cases u : f x = a <;> by_cases v : f y = a <;> simp [g,u,v]
    · exact (h (u.trans v.symm)).elim
    · rw [u] at q
      linarith only [q,m.tri x a b,hr]
    · rw [v] at q
      linarith only [q,m.tri y a b,hr]
    · exact lt_of_le_of_lt q lt

private theorem reduce (R δ D : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (anchor : ∃ x ∈ s, ∃ y ∈ s, m.d x y = D)
    (k : ℕ) (n : t.card = k+1) (r : ℝ) (small : δ ≤ r)
    (p : Cover m s t f r) (big : r * (R+1)^k ≤ D) : Packing m s δ R := by
  classical
  have h : 0 < r := hδ.trans_le small
  induction k generalizing t f r with
  | zero =>
    obtain ⟨x,hx,y,hy,e⟩ := anchor
    have z : f x = f y := by
      by_contra hn
      have lt := one_lt_card.mpr ⟨_, p.maps x hx, _, p.maps y hy, hn⟩
      omega
    have g := p.inside x hx y hy z
    rw [pow_zero,mul_one] at big
    linarith only [g,big,e]
  | succ k ih =>
    by_cases sep : Separated m t (R*r)
    · have q : δ ≤ R*r := small.trans (le_mul_of_one_le_left h.le hR)
      exact ⟨t,f,r,p.toProjection,by omega,h.le,fun x hx y hy u =>
        q.trans (sep x hx y hy u),sep,fun x hx y hy u => (p.outside x hx y hy u).le⟩
    unfold Separated at sep
    push Not at sep
    obtain ⟨a,ha,b,hb,ne,d⟩ := sep
    have step : r + m.d a b < r*(R+1) := by linarith only [d]
    obtain ⟨g,z⟩ := drop p.toProjection r _ (fun x hx y hy u => (p.inside x hx y hy u).le)
      (fun x hx y hy u => (p.outside x hx y hy u).le) a b hb ne step
    have l : δ ≤ r*(R+1) := small.trans (le_mul_of_one_le_right h.le (by linarith))
    apply ih (f := g) (t := t.erase a) (by rw [card_erase_of_mem ha,n]; omega)
      _ l z _ (hδ.trans_le l)
    rw [pow_succ',← mul_assoc] at big
    exact big

theorem packing {X : Type} (m : Distance X) (s : Finset X) (δ R D : ℝ)
    (n : 2 ≤ s.card) (hδ : 0 < δ) (hR : 1 ≤ R) (hd : Diameter m s D)
    (budget : δ * (R+1)^(s.card-2) ≤ D) : Packing m s δ R := by
  classical
  have p : Projection s s id := ⟨Subset.rfl,fun _ h => h,fun _ _ => rfl⟩
  by_cases sep : Separated m s δ
  · refine ⟨s,id,0,p,n,le_rfl,sep,?_,?_⟩
    · intro x _ y _ _
      rw [mul_zero]
      exact m.nn x y
    · intro x _ y _ _
      simp [m.diag]
  unfold Separated at sep
  push Not at sep
  obtain ⟨a,ha,b,hb,ne,d⟩ := sep
  obtain ⟨f,q⟩ := drop (m := m) p 0 δ (by
    intro x _ y _ h
    change x = y at h
    rw [h,m.diag]) (by intros; simp [m.diag]) a b hb ne (by simpa using d)
  exact reduce R δ D hR hδ hd.1 _ (by rw [card_erase_of_mem ha]; omega)
    δ le_rfl q budget

end MetricPieces
