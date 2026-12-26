import TriplePrediction.Defs

namespace TriplePrediction

private theorem threshold_iff (t c u r j : ℕ) (ht : 0<t) (hu : u≤t) (hr : r<t) :
    j*t+r < c*t+u ↔ j<c ∨ (j=c ∧ r<u) := by
  rcases lt_trichotomy j c with h | h | h
  · have hj : j+1≤c := by omega
    have hmul := Nat.mul_le_mul_right t hj
    constructor
    · intro _; exact Or.inl h
    · intro _; nlinarith
  · subst j; simp only [lt_self_iff_false, false_or, true_and]; omega
  · have hj : c+1≤j := by omega
    have hmul := Nat.mul_le_mul_right t hj
    constructor
    · intro hh; nlinarith
    · intro hh; rcases hh with hh | ⟨hh,_⟩ <;> omega

theorem rounded_closed (n t c u r : ℕ) (ht : 0<t) (hc : c<n)
    (hu : u≤t) (hr : r<t) :
    rounded n t (c*t+u) r = c + if r<u then 1 else 0 := by
  unfold rounded
  have hf : (Finset.range n).filter (fun j => j*t+r<c*t+u) =
      Finset.range (c + if r<u then 1 else 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [threshold_iff t c u r j ht hu hr]
    split_ifs <;> omega
  rw [hf, Finset.card_range]

private theorem prefix_sum (t a : ℕ) (z : ℤ) :
    (∑ r ∈ Finset.range t, if r<a then z else 0) = (min t a : ℕ)*z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : t<a
    · simp only [if_pos h, Nat.min_eq_left (by omega : t≤a),
        Nat.min_eq_left (by omega : t+1≤a)]
      push_cast
      ring
    · simp only [if_neg h, Nat.min_eq_right (by omega : a≤t),
        Nat.min_eq_right (by omega : a≤t+1), add_zero]

private theorem potential_cell012 (n t : ℕ) (V : Point→ℤ) (c r : Point)
    (ht : 0<t) (hc : c.x<n ∧ c.y<n ∧ c.z<n)
    (hr : r.z≤r.y ∧ r.y≤r.x ∧ r.x≤t) :
    potential n t V ⟨c.x*t+r.x,c.y*t+r.y,c.z*t+r.z⟩ = affine012 V c r t := by
  let v0 := V c
  let v1 := V (plus c ⟨1,0,0⟩)
  let v2 := V (plus c ⟨1,1,0⟩)
  let v3 := V (plus c one)
  have hp : ∀ j ∈ Finset.range t,
      V ⟨rounded n t (c.x*t+r.x) j, rounded n t (c.y*t+r.y) j,
          rounded n t (c.z*t+r.z) j⟩ =
        v0 + (if j<r.x then v1-v0 else 0) +
          (if j<r.y then v2-v1 else 0) + (if j<r.z then v3-v2 else 0) := by
    intro j hj
    have hjt : j<t := Finset.mem_range.mp hj
    rw [rounded_closed n t c.x r.x j ht hc.1 hr.2.2 hjt,
      rounded_closed n t c.y r.y j ht hc.2.1 (by omega) hjt,
      rounded_closed n t c.z r.z j ht hc.2.2 (by omega) hjt]
    by_cases hz : j<r.z
    · have hy : j<r.y := by omega
      have hx : j<r.x := by omega
      simp only [if_pos hz, if_pos hy, if_pos hx]
      change v3 = _
      ring
    · by_cases hy : j<r.y
      · have hx : j<r.x := by omega
        simp only [if_neg hz, if_pos hy, if_pos hx]
        change v2 = _
        ring
      · by_cases hx : j<r.x
        · simp only [if_neg hz, if_neg hy, if_pos hx]
          change v1 = _
          ring
        · simp only [if_neg hz, if_neg hy, if_neg hx]
          change v0 = _
          ring
  unfold potential
  rw [Finset.sum_congr rfl hp]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, prefix_sum, Nat.min_eq_right hr.2.2,
    Nat.min_eq_right (by omega : r.y≤t), Nat.min_eq_right (by omega : r.z≤t)]
  rfl

private theorem potential_permute (n t : ℕ) (V : Point→ℤ) (p : Point) (o : Order) :
    potential n t V p =
      potential n t (fun q => V (permute (inverse o) q)) (permute o p) := by
  cases o <;> rfl

theorem potential_cell (n t : ℕ) (V : Point→ℤ) (c r : Point) (o : Order)
    (ht : 0<t) (hc : c.x<n ∧ c.y<n ∧ c.z<n)
    (hr : r.x≤t ∧ r.y≤t ∧ r.z≤t) (hs : sorted o r) :
    potential n t V ⟨c.x*t+r.x,c.y*t+r.y,c.z*t+r.z⟩ = affine V c r t o := by
  have hperm : permute o ⟨c.x*t+r.x,c.y*t+r.y,c.z*t+r.z⟩ =
      ⟨(permute o c).x*t+(permute o r).x,
        (permute o c).y*t+(permute o r).y,
        (permute o c).z*t+(permute o r).z⟩ := by
    cases o <;> rfl
  rw [potential_permute n t V _ o, hperm]
  unfold affine
  have hc' : (permute o c).x < n ∧ (permute o c).y < n ∧ (permute o c).z < n := by
    cases o <;> simp only [permute] <;> aesop
  have hr' : (permute o r).x ≤ t := by
    cases o <;> simp only [permute] <;> aesop
  exact potential_cell012 n t _ (permute o c) (permute o r) ht hc' ⟨hs.1, hs.2, hr'⟩

private theorem affine_step (V : Point→ℤ) (c r : Point) (o : Order) (m : Mask) (t : ℕ) :
    affine V c (plus r (maskPoint m)) t o - affine V c r t o = slope V c o m := by
  cases o <;> simp only [affine, affine012, slope, permute, inverse, plus, maskPoint]
    <;> push_cast <;> ring

private theorem common_order (r d : Point) (hd : d.x≤1 ∧ d.y≤1 ∧ d.z≤1) :
    ∃ o : Order, sorted o r ∧ sorted o (plus r d) := by
  have h :
      (r.z≤r.y ∧ r.y≤r.x ∧ r.z+d.z≤r.y+d.y ∧ r.y+d.y≤r.x+d.x) ∨
      (r.y≤r.z ∧ r.z≤r.x ∧ r.y+d.y≤r.z+d.z ∧ r.z+d.z≤r.x+d.x) ∨
      (r.z≤r.x ∧ r.x≤r.y ∧ r.z+d.z≤r.x+d.x ∧ r.x+d.x≤r.y+d.y) ∨
      (r.x≤r.z ∧ r.z≤r.y ∧ r.x+d.x≤r.z+d.z ∧ r.z+d.z≤r.y+d.y) ∨
      (r.y≤r.x ∧ r.x≤r.z ∧ r.y+d.y≤r.x+d.x ∧ r.x+d.x≤r.z+d.z) ∨
      (r.x≤r.y ∧ r.y≤r.z ∧ r.x+d.x≤r.y+d.y ∧ r.y+d.y≤r.z+d.z) := by
    omega
  rcases h with h | h | h | h | h | h
  · exact ⟨.xyz, by simpa [sorted,permute,plus,and_assoc] using h⟩
  · exact ⟨.xzy, by simpa [sorted,permute,plus,and_assoc] using h⟩
  · exact ⟨.yxz, by simpa [sorted,permute,plus,and_assoc] using h⟩
  · exact ⟨.yzx, by simpa [sorted,permute,plus,and_assoc] using h⟩
  · exact ⟨.zxy, by simpa [sorted,permute,plus,and_assoc] using h⟩
  · exact ⟨.zyx, by simpa [sorted,permute,plus,and_assoc] using h⟩

/-- A closed cell contains both endpoints of every integral one-column move. -/
private theorem closed_cell (n t p d : ℕ) (hn : 0<n) (ht : 0<t)
    (hd : d≤1) (hp : p+d≤n*t) :
    ∃ c r : ℕ, c<n ∧ p=c*t+r ∧ r+d≤t ∧ (d=1 → p/t=c) := by
  by_cases h : p<n*t
  · refine ⟨p/t,p%t,?_,?_,?_,?_⟩
    · exact (Nat.div_lt_iff_lt_mul ht).mpr h
    · have hh := Nat.div_add_mod p t
      simpa [Nat.mul_comm] using hh.symm
    · have hh := Nat.mod_lt p ht
      omega
    · intro _; rfl
  · have he : p=n*t := by omega
    have hz : d=0 := by nlinarith
    refine ⟨n-1,t,by omega,?_,?_,?_⟩
    · rw [he]
      have hnn : n-1+1=n := by omega
      nlinarith
    · omega
    · omega

private theorem letter_cell (f : ℕ→Bool) (p c : ℕ) (b : Bool)
    (h : δ b=1 → p=c) : letter f p b = letter f c b := by
  cases b
  · rfl
  · rw [h (by rfl)]

/-- Soundness of one simplex-gradient inequality for an actual alignment column. -/
theorem certified_step (n t : ℕ) (mode : Mode) (w : Words) (V : Point→ℤ)
    (hn : 0<n) (ht : 0<t) (hV : Certified n mode w V)
    (p : Point) (m : Mask) (hp : within n t (advance p m)) :
    potential n t V (advance p m) - potential n t V p ≤ stepCost mode w t p m := by
  have hd (b : Bool) : δ b≤1 := by cases b <;> simp [δ]
  obtain ⟨cx,rx,hcx,hpx,hrx,hix⟩ :=
    closed_cell n t p.x (δ m.x) hn ht (hd _) hp.1
  obtain ⟨cy,ry,hcy,hpy,hry,hiy⟩ :=
    closed_cell n t p.y (δ m.y) hn ht (hd _) hp.2.1
  obtain ⟨cz,rz,hcz,hpz,hrz,hiz⟩ :=
    closed_cell n t p.z (δ m.z) hn ht (hd _) hp.2.2
  let c : Cell n := ⟨⟨cx,hcx⟩,⟨cy,hcy⟩,⟨cz,hcz⟩⟩
  let r : Point := ⟨rx,ry,rz⟩
  obtain ⟨o,ho,ho'⟩ := common_order r (maskPoint m) ⟨hd _,hd _,hd _⟩
  have pp : p = ⟨cx*t+rx,cy*t+ry,cz*t+rz⟩ := by
    cases p; simp_all
  have pq : advance p m =
      ⟨cx*t+(rx+δ m.x),cy*t+(ry+δ m.y),cz*t+(rz+δ m.z)⟩ := by
    rw [pp]; simp only [advance,plus,maskPoint]; congr 1 <;> omega
  have h0 := potential_cell n t V c.point r o ht
    ⟨hcx,hcy,hcz⟩ (by dsimp [r]; exact ⟨by omega,by omega,by omega⟩) ho
  have h1 := potential_cell n t V c.point (plus r (maskPoint m)) o ht
    ⟨hcx,hcy,hcz⟩ ⟨hrx,hry,hrz⟩ ho'
  have hv := hV c o m
  have he : stepCost mode w t p m = columnCost mode w c.point m := by
    unfold stepCost columnCost blockIndex
    rw [letter_cell w.x (p.x/t) cx m.x hix,
      letter_cell w.y (p.y/t) cy m.y hiy,
      letter_cell w.z (p.z/t) cz m.z hiz]
    rfl
  rw [he]
  have hh : potential n t V (advance p m) - potential n t V p = slope V c.point o m := by
    rw [pq,pp]
    change potential n t V
        ⟨c.point.x*t+(plus r (maskPoint m)).x,
         c.point.y*t+(plus r (maskPoint m)).y,
         c.point.z*t+(plus r (maskPoint m)).z⟩ -
      potential n t V ⟨c.point.x*t+r.x,c.point.y*t+r.y,c.point.z*t+r.z⟩ = _
    rw [h1,h0,affine_step]
  rw [hh]
  exact hv

/-- Reusable lower-bound theorem: the finite base-grid certificate covers every stretch. -/
theorem certificate_sound (n t : ℕ) (mode : Mode) (w : Words) (V : Point→ℤ)
    (hn : 0<n) (ht : 0<t) (hV : Certified n mode w V)
    {p q : Point} {v : ℤ} (h : Trace n t mode w p q v) :
    potential n t V q - potential n t V p ≤ v := by
  induction h with
  | nil p => simp
  | cons p m hm hp hp' tail ih =>
    have hs := certified_step n t mode w V hn ht hV p m hp'
    linarith

private theorem rounded_zero (n t r : ℕ) : rounded n t 0 r = 0 := by
  simp [rounded]

private theorem rounded_full (n t r : ℕ) (ht : 0<t) (hr : r<t) :
    rounded n t (n*t) r = n := by
  unfold rounded
  have hf : (Finset.range n).filter (fun j => j*t+r<n*t) = Finset.range n := by
    apply Finset.filter_eq_self.mpr
    intro j hj
    have hjn : j<n := Finset.mem_range.mp hj
    have hh := Nat.mul_le_mul_right t (show j+1≤n by omega)
    nlinarith
  rw [hf,Finset.card_range]

theorem potential_zero (n t : ℕ) (V : Point→ℤ) :
    potential n t V zero = (t:ℤ)*V zero := by
  simp [potential,zero,rounded_zero]

theorem potential_full (n t : ℕ) (V : Point→ℤ) (ht : 0<t) :
    potential n t V (full n t) = (t:ℤ)*V ⟨n,n,n⟩ := by
  unfold potential full
  have h : ∀ r∈Finset.range t,
      V ⟨rounded n t (n*t) r,rounded n t (n*t) r,rounded n t (n*t) r⟩ = V ⟨n,n,n⟩ := by
    intro r hr
    rw [rounded_full n t r ht (Finset.mem_range.mp hr)]
  rw [Finset.sum_congr rfl h]
  simp

theorem potential_pairEnd (n t : ℕ) (V : Point→ℤ) (ht : 0<t) :
    potential n t V (pairEnd n t) = (t:ℤ)*V ⟨n,n,0⟩ := by
  unfold potential pairEnd
  have h : ∀ r∈Finset.range t,
      V ⟨rounded n t (n*t) r,rounded n t (n*t) r,rounded n t 0 r⟩ = V ⟨n,n,0⟩ := by
    intro r hr
    rw [rounded_full n t r ht (Finset.mem_range.mp hr),rounded_zero]
  rw [Finset.sum_congr rfl h]
  simp

end TriplePrediction
