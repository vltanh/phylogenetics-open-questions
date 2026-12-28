module

public import TriangleCoordinates.Messages

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem fits_join {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (x : I → ℝ) :
    fits w s (.join p q) x ↔ fits w s p x ∧ fits w s q x := by
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨⟨fun i h => hi i (Or.inl h),fun e h => he e (Or.inl h)⟩,
      ⟨fun i h => hi i (Or.inr h),fun e h => he e (Or.inr h)⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨fun i h => Or.elim h (a i) (c i),fun e h => Or.elim h (b e) (d e)⟩

theorem fits_link {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (e : E) (t : Port) (x : I → ℝ)
    (ha : (w.first e).1 = root p) (hb : w.second e = some (root q,t)) :
    fits w s (.link p q e t) x ↔ fits w s p x ∧ fits w s q x ∧ 0 < s.weight e ∧
      s.weight e < signal s (root p) (w.first e).2 (x (root p)) *
        signal s (root q) t (x (root q)) := by
  have hc : capacity w (candidate s x) e =
      signal s (root p) (w.first e).2 (x (root p)) * signal s (root q) t (x (root q)) := by
    unfold capacity join
    rw [ha,hb]
    rfl
  rw [← hc]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨⟨fun i h => hi i (Or.inl h),fun j h => he j (Or.inl h)⟩,
      ⟨fun i h => hi i (Or.inr h),fun j h => he j (Or.inr (Or.inl h))⟩,
      he e (Or.inr (Or.inr rfl))⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,h⟩
    refine ⟨fun i h' => Or.elim h' (a i) (c i),?_⟩
    rintro j (hj|hj|rfl)
    · exact b j hj
    · exact d j hj
    · exact h

theorem forest_extension {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : treePlan w p) (r : ℝ) :
    passes w s p r ↔ ∃ x, fits w s p x ∧ x (root p) = r := by
  induction p generalizing r with
  | tip i =>
    constructor
    · intro hv
      refine ⟨fun _ => r,⟨?_,fun _ hu => False.elim hu⟩,rfl⟩
      rintro j hj
      change i = j at hj
      subst j
      exact hv
    · rintro ⟨x,hx,rfl⟩
      exact hx.1 _ (root_inside _)
  | join p q ih ih' =>
    obtain ⟨hp,hq,hdis⟩ := h
    rw [passes,ih hp]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,a,ha⟩
      obtain ⟨y,hy,_⟩ := (ih' hq a).mp ha
      obtain ⟨z,hz,hz',hroot,_⟩ := combine w s p q hp hq hdis x y hx hy
      exact ⟨z,(fits_join w s p q z).mpr ⟨hz,hz'⟩,hroot⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hu,hv⟩ := (fits_join w s p q x).mp hx
      exact ⟨⟨x,hu,rfl⟩,_,(ih' hq _).mpr ⟨x,hv,rfl⟩⟩
  | link p q e t ih ih' =>
    obtain ⟨hp,hq,hdis,ha,hb⟩ := h
    rw [passes_link,ih hp]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,he,a,hy,hh⟩
      obtain ⟨y,hy',hry⟩ := (ih' hq a).mp hy
      obtain ⟨z,hz,hz',hroot,hroot'⟩ := combine w s p q hp hq hdis x y hx hy'
      refine ⟨z,(fits_link w s p q e t z ha hb).mpr ⟨hz,hz',he,?_⟩,hroot⟩
      rw [hroot,hroot',hry]
      exact hh
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hu,hv,he,he'⟩ := (fits_link w s p q e t x ha hb).mp hx
      exact ⟨⟨x,hu,rfl⟩,he,_,(ih' hq _).mpr ⟨x,hv,rfl⟩,he'⟩

theorem forest_fits {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : covers w p) (x : I → ℝ) : fits w s p x ↔ accepts w s x := by
  constructor
  · intro hx
    refine ⟨fun i => (hx.1 i (h.2.1 i)).1,?_⟩
    intro e
    by_cases he : w.second e = none
    · have hv := (hx.1 (w.first e).1 (h.2.1 _)).2 e rfl he
      simpa only [signal,capacity,candidate,join,he,mul_one] using hv
    · exact hx.2 e (h.2.2 e he)
  · intro hx
    refine ⟨?_,fun e _ => hx.2 e⟩
    intro i _
    refine ⟨hx.1 i,?_⟩
    rintro e rfl he
    simpa only [signal,capacity,candidate,join,he,mul_one] using hx.2 e

theorem forest_search {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : covers w p) :
    (∃ x, stochasticNetwork x ∧ project w x = s) ↔ ∃ r, passes w s p r := by
  rw [network_image]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(forest_extension w s p h.1 _).mpr ⟨x,(forest_fits w s p h x).mpr hx,rfl⟩⟩
  · rintro ⟨r,hr⟩
    obtain ⟨x,hx,_⟩ := (forest_extension w s p h.1 r).mp hr
    exact ⟨x,(forest_fits w s p h x).mp hx⟩

end

end TriangleCoordinates
