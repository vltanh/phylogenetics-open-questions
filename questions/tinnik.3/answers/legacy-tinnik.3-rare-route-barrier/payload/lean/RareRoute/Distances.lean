import RareRoute.Contraction

/-! Pair distances are computed from the actual weighted tree constructors.
Each edge contributes its length exactly when its descendant leaf set separates
the queried pair. This is the usual path-length definition on a leaf-labelled
tree. The displayed trees here have distinct labels. -/

namespace RareRoute.MTree

def present (a : ℕ) : MTree → Bool
  | .leaf b => decide (a=b)
  | .node _ s _ t => present a s || present a t

def separates (p q : Bool) : ℕ := if p=q then 0 else 1

def pairDistance (a b : ℕ) : MTree → ℕ
  | .leaf _ => 0
  | .node x s y t => pairDistance a b s + pairDistance a b t +
      x * separates (present a s) (present b s) +
      y * separates (present a t) (present b t)

def fourSums (t : MTree) : ℕ × ℕ × ℕ :=
  (pairDistance 0 1 t + pairDistance 2 3 t,
   pairDistance 0 3 t + pairDistance 1 2 t,
   pairDistance 1 3 t + pairDistance 0 2 t)

theorem pairDistance_symm (a b : ℕ) (t : MTree) :
    pairDistance a b t = pairDistance b a t := by
  induction t with
  | leaf => rfl
  | node x s y t ihs iht =>
    simp only [pairDistance, ihs, iht]
    simp [separates, eq_comm]

theorem base_present_core (second : Bool) (metric source a : ℕ) (ha : a < 3) :
    present a (base second metric source) = true := by
  interval_cases a <;> cases second <;>
    by_cases h0 : source=0 <;> by_cases h1 : source=1 <;>
    simp [base, cherryBase, specialLabel, otherLabel, present, h0, h1]

theorem base_present_x_low (second : Bool) (metric source : ℕ) (hs : source ≤ 1) :
    present 3 (base second metric source) = true := by
  interval_cases source <;> simp [base, cherryBase, present]

theorem grow_present_core (metric source j a : ℕ) (ha : a < 3) (t : MTree) :
    present a (grow metric source j t) = present a t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hz : a ≠ j+4 := by omega
    have hx : a ≠ 3 := by omega
    simp only [grow]
    split_ifs <;> simp [present, hz, hx, ih]

theorem grow_core_distance (metric source j a b : ℕ) (ha : a < 3) (hb : b < 3)
    (t : MTree) (hpa : present a t = true) (hpb : present b t = true) :
    pairDistance a b (grow metric source j t) = pairDistance a b t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have haz : a ≠ j+4 := by omega
    have hbz : b ≠ j+4 := by omega
    have hax : a ≠ 3 := by omega
    have hbx : b ≠ 3 := by omega
    have hga := grow_present_core metric source j a ha t
    have hgb := grow_present_core metric source j b hb t
    rw [hpa] at hga
    rw [hpb] at hgb
    simp only [grow]
    split_ifs <;>
      simp [pairDistance, present, separates, haz, hbz, hax, hbx, hga, hgb, ih]

theorem grow_low_present (metric source j a : ℕ) (hs : source ≤ 1) (ha : a < 4)
    (t : MTree) : present a (grow metric source j t) = present a t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hsel : source ≠ j+2 := by omega
    have hz : a ≠ j+4 := by omega
    simp [grow, hsel, present, hz, ih]

theorem grow_low_distance (metric source j a b : ℕ) (hs : source ≤ 1)
    (ha : a < 4) (hb : b < 4) (t : MTree)
    (hpa : present a t = true) (hpb : present b t = true) :
    pairDistance a b (grow metric source j t) = pairDistance a b t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hsel : source ≠ j+2 := by omega
    have haz : a ≠ j+4 := by omega
    have hbz : b ≠ j+4 := by omega
    have hga := grow_low_present metric source j a hs ha t
    have hgb := grow_low_present metric source j b hs hb t
    rw [hpa] at hga
    rw [hpb] at hgb
    simp [grow, hsel, pairDistance, present, separates, haz, hbz, hga, hgb, ih]

theorem low_source_preserves_fourSums (second : Bool) (k source : ℕ) (hs : source ≤ 1) :
    fourSums (emittedRaw second k source) = fourSums (base second k source) := by
  have hc (a : ℕ) (ha : a < 4) : present a (base second k source) = true := by
    by_cases ha3 : a < 3
    · exact base_present_core second k source a ha3
    · have : a=3 := by omega
      subst a
      exact base_present_x_low second k source hs
  have hd (a b : ℕ) (ha : a<4) (hb : b<4) :
      pairDistance a b (emittedRaw second k source) =
        pairDistance a b (base second k source) :=
    grow_low_distance k source k a b hs ha hb _ (hc a ha) (hc b hb)
  simp only [fourSums, hd 0 1 (by omega) (by omega), hd 2 3 (by omega) (by omega),
    hd 0 3 (by omega) (by omega), hd 1 2 (by omega) (by omega),
    hd 1 3 (by omega) (by omega), hd 0 2 (by omega) (by omega)]

theorem fourSums_rareA (k : ℕ) :
    fourSums (emittedRaw false k 0) = (k+10,k+8,k+10) := by
  rw [low_source_preserves_fourSums false k 0 (by omega)]
  simp [fourSums, base, specialLabel, otherLabel, pairDistance, present, separates] <;> omega

theorem fourSums_rareB (k : ℕ) :
    fourSums (emittedRaw true k 0) = (k+10,k+10,k+8) := by
  rw [low_source_preserves_fourSums true k 0 (by omega)]
  simp [fourSums, base, specialLabel, otherLabel, pairDistance, present, separates] <;> omega

theorem fourSums_C (second : Bool) (k : ℕ) :
    fourSums (emittedRaw second k 1) = (k+7,k+11,k+11) := by
  rw [low_source_preserves_fourSums second k 1 (by omega)]
  cases second <;>
    simp [fourSums, base, cherryBase, specialLabel, otherLabel, pairDistance,
      present, separates] <;> omega

theorem side_source_present_x (second : Bool) (metric source j : ℕ) (hs : 2 ≤ source) :
    present 3 (grow metric source j (base second metric source)) =
      decide (source ≤ j+1) := by
  have h0 : source ≠ 0 := by omega
  have h1 : source ≠ 1 := by omega
  induction j with
  | zero =>
    have hle : ¬source ≤ 1 := by omega
    cases second <;> simp [grow, base, h0, h1, present, cherryBase,
      specialLabel, otherLabel, hle]
  | succ j ih =>
    have hz : 3 ≠ j+4 := by omega
    by_cases hsel : source = j+2
    · subst source
      simp [grow, present, ih, hz]
    · by_cases hprev : source ≤ j+1
      · have hnew : source ≤ j+1+1 := by omega
        simp [grow, hsel, present, ih, hz, hprev, hnew]
      · have hnew : ¬source ≤ j+1+1 := by omega
        simp [grow, hsel, present, ih, hz, hprev, hnew]

def baseDepth (a : ℕ) : ℕ := if a=2 then 2 else 3

theorem side_base_distance_x (second : Bool) (metric source a : ℕ)
    (hs : 2 ≤ source) (ha : a<3) :
    pairDistance a 3 (base second metric source) = baseDepth a := by
  have h0 : source ≠ 0 := by omega
  have h1 : source ≠ 1 := by omega
  interval_cases a <;> cases second <;>
    simp [base, h0, h1, baseDepth, pairDistance, present, separates,
      cherryBase, specialLabel, otherLabel]

theorem side_distance_x (second : Bool) (metric source j a : ℕ)
    (hs : 2 ≤ source) (hj : j ≤ metric) (ha : a<3) :
    pairDistance a 3 (grow metric source j (base second metric source)) =
      if source ≤ j+1 then metric+baseDepth a+3 else j+baseDepth a := by
  revert hj
  induction j with
  | zero =>
    intro hj
    have hle : ¬source ≤ 1 := by omega
    simpa [grow, hle] using side_base_distance_x second metric source a hs ha
  | succ j ih =>
    intro hj
    have hga : present a (grow metric source j (base second metric source)) = true := by
      rw [grow_present_core metric source j a ha]
      exact base_present_core second metric source a ha
    have hgx := side_source_present_x second metric source j hs
    have hd := ih (by omega)
    have haz : a ≠ j+4 := by omega
    have hax : a ≠ 3 := by omega
    have hxz : 3 ≠ j+4 := by omega
    by_cases hsel : source = j+2
    · have hprev : ¬source ≤ j+1 := by omega
      have hnew : source ≤ j+1+1 := by omega
      simp [grow, hsel, pairDistance, present, separates, hga, hgx, hd,
        haz, hax, hxz, hprev, hnew] <;> omega
    · by_cases hprev : source ≤ j+1
      · have hnew : source ≤ j+1+1 := by omega
        simp [grow, hsel, pairDistance, present, separates, hga, hgx, hd,
          haz, hax, hxz, hprev, hnew]
      · have hnew : ¬source ≤ j+1+1 := by omega
        simp [grow, hsel, pairDistance, present, separates, hga, hgx, hd,
          haz, hax, hxz, hprev, hnew] <;> omega

theorem side_core_distances (second : Bool) (metric source : ℕ) (hs : 2 ≤ source) :
    (pairDistance 0 1 (emittedRaw second metric source),
     pairDistance 0 2 (emittedRaw second metric source),
     pairDistance 1 2 (emittedRaw second metric source)) = (4,5,5) := by
  have h0 : source ≠ 0 := by omega
  have h1 : source ≠ 1 := by omega
  have hd (a b : ℕ) (ha : a<3) (hb : b<3) :
      pairDistance a b (emittedRaw second metric source) =
        pairDistance a b (base second metric source) :=
    grow_core_distance metric source metric a b ha hb _
      (base_present_core second metric source a ha)
      (base_present_core second metric source b hb)
  rw [hd 0 1 (by omega) (by omega), hd 0 2 (by omega) (by omega),
    hd 1 2 (by omega) (by omega)]
  cases second <;> simp [base, h0, h1, pairDistance, present, separates,
    cherryBase, specialLabel, otherLabel]

theorem fourSums_side (second : Bool) (k source : ℕ)
    (hs : 2 ≤ source) (hupper : source ≤ k+1) :
    fourSums (emittedRaw second k source) = (k+9,k+11,k+11) := by
  have hd := side_core_distances second k source hs
  have hab := congrArg Prod.fst hd
  have hac := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hd
  have hbc := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hd
  change pairDistance 0 1 (emittedRaw second k source) = 4 at hab
  change pairDistance 0 2 (emittedRaw second k source) = 5 at hac
  change pairDistance 1 2 (emittedRaw second k source) = 5 at hbc
  have hax := side_distance_x second k source k 0 hs le_rfl (by omega)
  have hbx := side_distance_x second k source k 1 hs le_rfl (by omega)
  have hcx := side_distance_x second k source k 2 hs le_rfl (by omega)
  simp only [hupper, if_true, baseDepth, ↓reduceIte] at hax hbx hcx
  change pairDistance 0 3 (emittedRaw second k source) = k+3+3 at hax
  change pairDistance 1 3 (emittedRaw second k source) = k+3+3 at hbx
  change pairDistance 2 3 (emittedRaw second k source) = k+2+3 at hcx
  simp only [fourSums, hab, hac, hbc, hax, hbx, hcx] <;> omega

/-- The four-point calculation, applied to the contraction of the literal
selected graph. The two repeated larger sums exceed the smaller sum by twice
the internal quartet edge length. -/
theorem fourSums_literal {k : ℕ} (second : Bool) (bits : Fin (k+1) → Bool) :
    fourSums (Graph.pruneContract second bits k le_rfl 1) =
      if Graph.prefixExit bits k le_rfl = 0 then
        if second then (k+10,k+10,k+8) else (k+10,k+8,k+10)
      else if Graph.prefixExit bits k le_rfl = 1 then
        (k+7,k+11,k+11)
      else (k+9,k+11,k+11) := by
  rw [Graph.full_contraction_is_emittedRaw]
  by_cases h0 : Graph.prefixExit bits k le_rfl = 0
  · cases second <;> simp [h0, fourSums_rareA, fourSums_rareB]
  · by_cases h1 : Graph.prefixExit bits k le_rfl = 1
    · simp [h0, h1, fourSums_C]
    · have hbound := Graph.prefixExit_bound bits k le_rfl
      have hlow : 2 ≤ Graph.prefixExit bits k le_rfl := by omega
      simpa [h0, h1] using fourSums_side second k
        (Graph.prefixExit bits k le_rfl) hlow hbound

end RareRoute.MTree
