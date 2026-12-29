module

public import GalledPlanarity.GridDefs
public import GalledPlanarity.Results

@[expose] public noncomputable section

namespace GalledPlanarity

variable {E : Set Span} {e f : Span} {x y : ℝ}

theorem slope_one (h : e.1 + 4 ≤ e.2) : 1 ≤ grade e := by
  have v : 4 / (e.2 - e.1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < e.2 - e.1)).mpr (by linarith)
  unfold grade
  linarith

theorem slope_lt (he : e.1 + 4 ≤ e.2) (h : e.2 - e.1 < f.2 - f.1) :
    grade e < grade f := by
  have v := div_lt_div_of_pos_left (show (0:ℝ) < 4 by norm_num) (by linarith : 0 < e.2 - e.1) h
  unfold grade
  linarith

theorem scale_peak (he : e.1 + 4 ≤ e.2) :
    grade e * ((e.2 - e.1)/2) = peak e := by
  have h : e.2 - e.1 ≠ 0 := by linarith
  unfold grade peak
  field_simp
  ring

theorem roof_peak (e : Span) (he : e.1 + 4 ≤ e.2) :
    roof e (middle e) = peak e := by
  unfold roof middle
  rw [show (e.1 + e.2) / 2 - e.1 = (e.2 - e.1) / 2 by ring,
      show e.2 - (e.1 + e.2) / 2 = (e.2 - e.1) / 2 by ring, min_self, scale_peak he]

theorem peak_bound (he : e.1 + 4 ≤ e.2) (x : ℝ) : roof e x ≤ peak e := by
  rw [← scale_peak he]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [slope_one he])
  rcases le_total (x-e.1) (e.2-x) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem roof_positive (he : e.1 + 4 ≤ e.2) :
    0 < roof e x ↔ e.1 < x ∧ x < e.2 := by
  have h : 0 < grade e := by linarith [slope_one he]
  simpa [roof, lt_min_iff] using (mul_pos_iff_of_pos_left h :
    0 < grade e * min (x - e.1) (e.2 - x) ↔ 0 < min (x - e.1) (e.2 - x))

theorem tilt_choice (E : Set Span) (e : Span) :
    tilt E e = -1 ∨ tilt E e = 1 := by
  unfold tilt
  split <;> simp

theorem above_bounds (he : e.1 + 4 ≤ e.2) (p : aboveBase E e x y) :
    e.1 < x ∧ x < e.2 ∧ roof e x ≤ y ∧ y ≤ peak e + 1 := by
  rcases p with ⟨hp, rfl | ⟨t,⟨ht,ht'⟩,rfl,rfl⟩⟩
  · exact ⟨((roof_positive he).mp hp).1, ((roof_positive he).mp hp).2,
      le_rfl, by linarith [peak_bound he x]⟩
  · refine ⟨?_,?_, (peak_bound he _).trans (by linarith), by linarith⟩ <;>
      rcases tilt_choice E e with h | h <;> rw [h] <;> unfold middle <;> linarith

theorem tilt_margin (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (e.2 - e.1) / 2 + t ≤
      min (middle e + tilt E e * t - f.1) (f.2 - (middle e + tilt E e * t)) := by
  have h := hg.1 e he
  obtain ⟨hl',hr'⟩ := hg.2 e he f hf
  have hleft : f.1 = e.1 → ¬shadowed E e := by
    rintro eq ⟨c,hc,hm⟩
    have lt := lt_of_le_of_ne hr (fun q => hne (Prod.ext eq.symm q))
    exact ho _ hm f hf ⟨hc.trans_eq eq.symm,by linarith,lt⟩
  have hright : e.2 = f.2 → shadowed E e := by
    intro eq
    exact ⟨f.1,lt_of_le_of_ne hl (fun q => hne (Prod.ext q.symm eq)), by rw [eq] ; exact hf⟩
  obtain ⟨ht0,ht1⟩ := ht
  unfold middle tilt
  split
  · rename_i hs
    have neq : e.1 ≠ f.1 := fun h' => hleft h'.symm hs
    rcases hl' with h' | h' | h'
    · exact (neq h').elim
    · linarith
    · exact le_min (by linarith) (by linarith)
  · rename_i hs
    have neq : e.2 ≠ f.2 := fun h' => hs (hright h')
    rcases hr' with h' | h' | h'
    · exact (neq h').elim
    · exact le_min (by linarith) (by linarith)
    · linarith

theorem nested_clearance (hg : grid E) (ho : ordered E) (he : e ∈ E) (hf : f ∈ E)
    (hl : f.1 ≤ e.1) (hr : e.2 ≤ f.2) (hne : e ≠ f) (p : aboveBase E e x y) :
    y < roof f x := by
  have h := hg.1 e he
  have hw : e.2 - e.1 < f.2 - f.1 := by
    by_contra! h'
    exact hne (Prod.ext (by linarith) (by linarith))
  have g := slope_lt h hw
  have gf : 0 < grade f := by linarith [slope_one h]
  obtain ⟨a,b,_⟩ := above_bounds h p
  rcases p.2 with rfl | ⟨t,ht,rfl,rfl⟩
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right g ?_) (mul_le_mul_of_nonneg_left ?_ gf.le)
    · exact lt_min (by linarith) (by linarith)
    · exact min_le_min (by linarith) (by linarith)
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (tilt_margin hg ho he hf hl hr hne t ht) gf.le)
    rw [mul_add, ← scale_peak h]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right g (by linarith))
      (le_mul_of_one_le_left ht.1.le (slope_one (hg.1 f hf)))

theorem spans_disjoint (hg : grid E) (ho : ordered E) : separated E := by
  intro e he f hf hne x y p q
  obtain ⟨a,b,c,_⟩ := above_bounds (hg.1 e he) p
  obtain ⟨d,g,k,_⟩ := above_bounds (hg.1 f hf) q
  by_cases lo : f.1 ≤ e.1
  · by_cases hi : e.2 ≤ f.2
    · exact (nested_clearance hg ho he hf lo hi hne p).not_ge k
    · have h' : e.1 ≤ f.1 := by
        by_contra! lt
        exact ho f hf e he ⟨lt,by linarith,by linarith⟩
      exact (nested_clearance hg ho hf he h' (by linarith) hne.symm q).not_ge c
  · have h' : f.2 ≤ e.2 := by
      by_contra! lt
      exact ho e he f hf ⟨by linarith,by linarith,lt⟩
    exact (nested_clearance hg ho hf he (by linarith) h' hne.symm q).not_ge c

theorem alternating_cross (he : e.1 + 4 ≤ e.2) (hf : f.1 + 4 ≤ f.2)
    (h : e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) :
    ∃ x : ℝ, 0 < roof e x ∧ roof e x = roof f x := by
  have left : 0 < roof e f.1 := (roof_positive he).mpr ⟨h.1,h.2.1⟩
  have right : 0 < roof f e.2 := (roof_positive hf).mpr ⟨h.2.1,h.2.2⟩
  have zero₁ : roof f f.1 = 0 := by
    simp [roof, min_eq_left (by linarith : (0:ℝ) ≤ f.2 - f.1)]
  have zero₂ : roof e e.2 = 0 := by
    simp [roof, min_eq_right (by linarith : (0:ℝ) ≤ e.2 - e.1)]
  let diff := fun x => roof f x - roof e x
  have cont : Continuous diff := by
    unfold diff roof
    fun_prop
  have h₁ : diff f.1 < 0 := sub_neg.mpr (zero₁.trans_lt left)
  have h₂ : 0 < diff e.2 := sub_pos.mpr (zero₂.trans_lt right)
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := intermediate_value_Icc h.2.1.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (diff f.1) (diff e.2) from ⟨h₁.le,h₂.le⟩)
  have lt : x < e.2 := lt_of_le_of_ne hy (by rintro rfl ; exact h₂.ne' hz)
  exact ⟨x,(roof_positive he).mpr ⟨h.1.trans_le hx,lt⟩, (sub_eq_zero.mp hz).symm⟩

theorem grid_criterion (E : Set Span) (hg : grid E) : separated E ↔ ordered E := by
  refine ⟨?_,spans_disjoint hg⟩
  intro hs e he f hf h
  obtain ⟨x,hy,eq⟩ := alternating_cross (hg.1 e he) (hg.1 f hf) h
  have ne : e ≠ f := by
    rintro rfl
    exact h.1.false
  exact hs e he f hf ne x _ ⟨hy,Or.inl rfl⟩ ⟨hy,Or.inl eq⟩

theorem stalk_shift {a d : ℝ} (hd : -1 ≤ d ∧ d ≤ 1) (p : stalk a d x y) :
    a - 1 ≤ x ∧ x ≤ a + 1 := by
  have lower := mul_le_mul_of_nonneg_right hd.1 p.1.le
  have upper := mul_le_mul_of_nonneg_right hd.2 p.1.le
  rw [p.2.2]
  constructor <;> linarith [p.2.1]

theorem stalk_clear {a d : ℝ} (hg : grid E) (he : e ∈ E) (hd : donor E a d)
    (p : stalk a d x y) (q : aboveBase E e x y) : False := by
  have h := hg.1 e he
  obtain ⟨left,right,hq,_⟩ := above_bounds h q
  obtain ⟨lo,hi⟩ := stalk_shift ⟨hd.1,hd.2.1⟩ p
  obtain ⟨hl,hr,endpoint⟩ := hd.2.2 e he
  have u : 3 ≤ x - e.1 := by
    rcases hl with eq | sep | sep
    · have := p.2.2
      rw [endpoint (Or.inl eq)] at this
      linarith
    · linarith
    · linarith
  have v : 3 ≤ e.2 - x := by
    rcases hr with eq | sep | sep
    · have := p.2.2
      rw [endpoint (Or.inr eq)] at this
      linarith
    · linarith
    · linarith
  have b : 3 ≤ roof e x := (le_min u v).trans
    (le_mul_of_one_le_left (by linarith [le_min u v]) (slope_one h))
  linarith [p.2.1]

theorem stalk_unique {a b d r : ℝ} (ha : donor E a d) (hb : donor E b r)
    (hs : spaced a b) (p : stalk a d x y) (q : stalk b r x y) : a = b ∧ d = r := by
  obtain ⟨alo,ahi⟩ := stalk_shift ⟨ha.1,ha.2.1⟩ p
  obtain ⟨blo,bhi⟩ := stalk_shift ⟨hb.1,hb.2.1⟩ q
  rcases hs with rfl | h | h
  · exact ⟨rfl, mul_right_cancel₀ p.1.ne' (add_left_cancel (p.2.2.symm.trans q.2.2))⟩
  · linarith
  · linarith

theorem spoke_unique {a b : ℝ} (p : spoke a x y) (q : spoke b x y) : a = b := by
  exact mul_right_cancel₀ (by linarith [p.1] : y + 1 ≠ 0) (p.2.2.symm.trans q.2.2)

variable {G : Graph} {p : ℕ → ℕ} {i j : ℕ}

theorem place_spaced (p : ℕ → ℕ) (i j : ℕ) : spaced (place p i) (place p j) := by
  rcases lt_trichotomy (p i) (p j) with h | h | h
  · have l : (p i : ℝ) + 1 ≤ p j := by exact_mod_cast h
    exact Or.inr (Or.inl (by unfold place ; linarith))
  · exact Or.inl (by unfold place ; rw [h])
  · have l : (p j : ℝ) + 1 ≤ p i := by exact_mod_cast h
    exact Or.inr (Or.inr (by unfold place ; linarith))

theorem place_inj (hr : row G p) (hi : i ∈ G.verts) (hj : j ∈ G.verts)
    (h : place p i = place p j) : i = j := by
  apply hr.1 hi hj
  simpa [place] using h

theorem span_preimage (hg : valid G) {e : Span} (he : e ∈ spans G p) :
    ∃ i ∈ G.verts, ∃ j ∈ G.verts, i ≠ j ∧ adj G i j ∧ e = (place p i, place p j) ∧ e.1 ≤ e.2 := by
  obtain ⟨⟨i,j⟩,h,rfl⟩ := he
  obtain ⟨hi,hj,ne⟩ := hg _ h
  rcases le_total (place p i) (place p j) with l | l
  · exact ⟨i,hi,j,hj,ne,Or.inl h,by simp [ends,min_eq_left l,max_eq_right l],
      min_le_max⟩
  · exact ⟨j,hj,i,hi,Ne.symm ne,Or.inr h,by simp [ends,min_eq_right l,max_eq_left l],
      min_le_max⟩

theorem span_grid (hg : valid G) (hr : row G p) : grid (spans G p) := by
  constructor
  · intro s hs
    obtain ⟨i,hi,j,hj,ne,_,rfl,h⟩ := span_preimage hg hs
    change place p i ≤ place p j at h
    rcases place_spaced p i j with eq | l | l
    · exact (ne (place_inj hr hi hj eq)).elim
    · exact l
    · linarith
  · intro s hs t ht
    obtain ⟨i,_,j,_,_,_,rfl,_⟩ := span_preimage hg hs
    obtain ⟨k,_,l,_,_,_,rfl,_⟩ := span_preimage hg ht
    exact ⟨place_spaced p i k,place_spaced p j l⟩

theorem donor_tick (hg : valid G) (hr : row G p) (hi : i ∈ G.verts) {d : ℝ}
    (hd : tick G i d) : donor (spans G p) (place p i) d := by
  have hd' : -1 ≤ d ∧ d ≤ 1 := by
    unfold tick at hd
    split at hd
    · rcases hd with rfl | rfl <;> norm_num
    · rw [hd]
      norm_num
  refine ⟨hd'.1,hd'.2,?_⟩
  intro s hs
  obtain ⟨a,ha,b,hb,_,hab,rfl,_⟩ := span_preimage hg hs
  refine ⟨place_spaced p i a,place_spaced p i b,?_⟩
  intro h
  have step (k : ℕ) (hk : adj G i k) : d = 0 := by
    have non : ins G i ∪ outs G i ≠ ∅ := by
      refine Finset.ne_empty_iff_nonempty.mpr ⟨k,?_⟩
      simpa [adj, or_comm] using hk
    simpa [tick,non] using hd
  rcases h with h | h
  · exact step b (place_inj hr hi ha h ▸ hab)
  · exact step a (place_inj hr hi hb h ▸ hab.symm)

theorem drawing_criterion (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p) :
    clearRow G p ↔ ordered (spans G p) := by
  have hg' := span_grid hg hr
  refine ⟨fun h => (grid_criterion _ hg').mp h.1, fun h =>
    ⟨spans_disjoint hg' h,?_,?_,?_⟩⟩
  · intro v hv d hd s hs x y h₁ h₂
    exact stalk_clear hg' hs (donor_tick hg hr hv hd) h₁ h₂
  · intro v hv w hw d r hd hr' x y h₁ h₂
    obtain ⟨eq,eq'⟩ := stalk_unique (donor_tick hg hr hv hd) (donor_tick hg hr hw hr')
      (place_spaced p v w) h₁ h₂
    exact ⟨place_inj hr hv hw eq,eq'⟩
  · intro v hv w hw x y h₁ h₂
    exact place_inj hr hv hw (spoke_unique h₁ h₂)

theorem drawing_box (G : Graph) (p : ℕ → ℕ) (hg : valid G) (hr : row G p)
    (s : Span) (hs : s ∈ spans G p) (x y : ℝ) (h : aboveBase (spans G p) s x y) :
    0 < x ∧ x < 4 * G.verts.card ∧ 0 < y ∧ y < 4 * G.verts.card := by
  obtain ⟨u,v,_,bound⟩ := above_bounds ((span_grid hg hr).1 _ hs) h
  obtain ⟨i,_,j,hj,_,_,rfl,_⟩ := span_preimage hg hs
  have h0 : (0:ℝ) ≤ p i := by positivity
  have h1 : (p j : ℝ) < G.verts.card := by exact_mod_cast hr.2 j hj
  simp only [peak,place] at u v bound
  exact ⟨by linarith,by linarith,h.1,by linarith⟩

end GalledPlanarity
