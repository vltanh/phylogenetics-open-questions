import WeightedCluster.Bounds

namespace WeightedCluster

theorem obstruction_of_gap (k : ℕ) (ρ : ℝ) (hρ : 1 < ρ)
    (hk : 2 < (k : ℝ) * (ρ - 1)) : Obstruction ρ k := by
  refine ⟨2 * k + 2, 0, shortcut_walk k, ?_⟩
  intro a b p
  have hl := preserving_lower k ρ (by linarith) a b p
  have hs : cost ρ (2 * k + 2) 0 = 2 * (k : ℝ) + 2 := by
    simp [cost]
  rw [hs]
  nlinarith

private theorem exists_nat_mul_gt (ε B : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ B < (k : ℝ) * ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / ε))
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hn : 1 ≤ k := by exact_mod_cast hkpos
  have hdiv : B / ε < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  exact ⟨k, hn, (div_lt_iff₀ hε).mp hdiv⟩

/-- For every rank weight above one, no shared-cluster-constrained shortest-path
algorithm can be correct on all ranked trees. -/
theorem high_weight_cluster_failure (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ Obstruction ρ k := by
  obtain ⟨k, hk, hgap⟩ := exists_nat_mul_gt (ρ - 1) 2 (by linarith)
  exact ⟨k, hk, obstruction_of_gap k ρ hρ hgap⟩

theorem additive_gap (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ - 1) - 2 ≤ cost ρ a b - cost ρ (2 * k + 2) 0 := by
  have hl := preserving_lower k ρ hρ a b p
  have hs : cost ρ (2 * k + 2) 0 = 2 * (k : ℝ) + 2 := by simp [cost]
  rw [hs]
  nlinarith

theorem arbitrarily_large_gap (ρ M : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Walk Unrestricted (source k) (target k) (2 * k + 2) 0 ∧
      ∀ a b, Walk (Contains cherry) (source k) (target k) a b →
        M < cost ρ a b - cost ρ (2 * k + 2) 0 := by
  obtain ⟨k, hk, hgap⟩ := exists_nat_mul_gt (ρ - 1) (M + 2) (by linarith)
  refine ⟨k, hk, shortcut_walk k, ?_⟩
  intro a b p
  have hh := additive_gap k ρ (by linarith) a b p
  linarith

/-- An exact finite-k multiplicative bound; its right side tends to (rho+1)/2.
The denominator is the cost of the explicit unrestricted shortcut, not an
assumed formula for the unrestricted distance. -/
theorem ratio_bound (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2) ≤
      cost ρ a b / (2 * (k : ℝ) + 2) := by
  have hl := preserving_lower k ρ hρ a b p
  have hd : 0 < 2 * (k : ℝ) + 2 := by positivity
  apply (le_div_iff₀ hd).2
  have he : ((ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2)) *
      (2 * (k : ℝ) + 2) = (k : ℝ) * (ρ + 1) := by
    field_simp [ne_of_gt hd]
    <;> ring
  rw [he]
  exact hl



/-- A block minimum loses that role at the first merger with a smaller taxon. -/
private def lose {N : ℕ} (T : Hierarchy N) (r : Fin N) (x : ℕ) : Prop :=
  x ∈ T r ∧ (∃ y ∈ T r, y < x) ∧
    ∀ i < r, x ∈ T i → ∀ y ∈ T i, x ≤ y

private theorem minPart {N : ℕ} {T : Hierarchy N} (v : Valid T) (r : Fin N)
    (P : ℕ → Prop) (hne : ∃ x ∈ T r, P x)
    (hpart : ∀ i < r, ∀ x ∈ T i, P x → ∀ y ∈ T i, P y) :
    ∃ x ∈ T r, P x ∧ ∀ i < r, x ∈ T i → ∀ y ∈ T i, x ≤ y := by
  classical
  let x := Nat.find hne
  have hx : x ∈ T r ∧ P x := Nat.find_spec hne
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro i hi hxi y hy
  have sub := (v.ordered i r hi).resolve_right fun h => Set.disjoint_left.mp h hxi hx.1
  exact Nat.find_min' hne ⟨sub hy, hpart i hi x hxi hx.2 y hy⟩

private theorem lose_exists {N : ℕ} {T : Hierarchy N} (v : Valid T) (r : Fin N) :
    ∃ x, lose T r x := by
  classical
  let S := Finset.univ.filter fun i => i < r ∧ T i ⊆ T r
  by_cases h : S.Nonempty
  · let s := S.max' h
    obtain ⟨hs, sub⟩ := (Finset.mem_filter.mp (Finset.max'_mem S h)).2
    have hlt : s < r := hs
    have hout : ∃ y ∈ T r, y ∉ T s := by
      by_contra! he
      exact hlt.ne (v.injective (Set.Subset.antisymm sub (fun _ hy => he _ hy)))
    obtain ⟨a, _, _, ha, _⟩ := v.nontrivial s
    obtain ⟨x,hx,hxs,mx⟩ := minPart v r (fun z => z ∈ T s) ⟨a, sub ha, ha⟩ (by
      intro i hi z hz hzs y hy
      have his : i ≤ s := by
        have hiz : T i ⊆ T r := (v.ordered i r hi).resolve_right fun e =>
          Set.disjoint_left.mp e hz (sub hzs)
        exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hiz⟩)
      rcases his.eq_or_lt with e|e
      · exact e ▸ hy
      · exact ((v.ordered i s e).resolve_right fun u => Set.disjoint_left.mp u hz hzs) hy)
    obtain ⟨y,hy,hys,my⟩ := minPart v r (fun z => z ∉ T s) hout (by
      intro i hi z hz hzs w hw hws
      have his : i ≤ s := by
        have hiw : T i ⊆ T r := (v.ordered i r hi).resolve_right fun e =>
          Set.disjoint_left.mp e hw (sub hws)
        exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hiw⟩)
      rcases his.eq_or_lt with e|e
      · exact hzs (e ▸ hz)
      · exact hzs (((v.ordered i s e).resolve_right fun u => Set.disjoint_left.mp u hw hws) hz))
    rcases lt_trichotomy x y with e|e|e
    · exact ⟨y,hy,⟨x,hx,e⟩,my⟩
    · exact (hys (e ▸ hxs)).elim
    · exact ⟨x,hx,⟨y,hy,e⟩,mx⟩
  · have hf : ∀ x ∈ T r, ∀ i < r, x ∈ T i → ∀ y ∈ T i, x ≤ y := by
      intro x hx i hi hxi
      have sub := (v.ordered i r hi).resolve_right fun e => Set.disjoint_left.mp e hxi hx
      exact (h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,sub⟩⟩).elim
    obtain ⟨x,y,hxy,hx,hy⟩ := v.nontrivial r
    rcases hxy.lt_or_gt with e|e
    · exact ⟨y,hy,⟨x,hx,e⟩,hf y hy⟩
    · exact ⟨x,hx,⟨y,hy,e⟩,hf x hx⟩

/-- Every rank loses a minimum. Distinct ranks lose distinct positive taxa,
so each rank loses just one. -/
private theorem lose_unique {N : ℕ} {T : Hierarchy N} (v : Valid T) {r : Fin N}
    {x y : ℕ} (hx : lose T r x) (hy : lose T r y) : x = y := by
  classical
  have uniq : ∀ i j z, lose T i z → lose T j z → i = j := by
    intro i j z hi hj
    rcases lt_trichotomy i j with e|e|e
    · obtain ⟨w,hw,hw'⟩ := hi.2.1
      exact (hw'.not_ge (hj.2.2 i e hi.1 w hw)).elim
    · exact e
    · obtain ⟨w,hw,hw'⟩ := hj.2.1
      exact (hw'.not_ge (hi.2.2 j e hj.1 w hw)).elim
  choose f hf using lose_exists v
  let key (z : ℕ) : ℕ := z - 1
  have hk : ∀ i z, lose T i z → key z < N ∧ key z + 1 = z := by
    intro i z hz
    have ub := v.bounded i z hz.1
    obtain ⟨w,_,hw⟩ := hz.2.1
    unfold key
    omega
  let g : Fin N → Fin N := fun i => ⟨key (f i), (hk i _ (hf i)).1⟩
  have hg : Function.Injective g := by
    intro i j e
    have he : key (f i) = key (f j) := congrArg Fin.val e
    have ef : f i = f j := by rw [← (hk i _ (hf i)).2, he, (hk j _ (hf j)).2]
    exact uniq i j (f j) (ef ▸ hf i) (hf j)
  have get : ∀ z, lose T r z → f r = z := by
    intro z hz
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective hg (⟨key z,(hk r z hz).1⟩ : Fin N)
    have he : key (f i) = key z := congrArg Fin.val hi
    have ef : f i = z := by rw [← (hk i _ (hf i)).2, he, (hk r _ hz).2]
    have e := uniq i r z (ef ▸ hf i) hz
    exact e ▸ ef
  exact (get x hx).symm.trans (get y hy)

private def joint {N : ℕ} (T : Hierarchy N) (r : Fin N) := 0 ∈ T r ∧ 1 ∈ T r

private theorem lose_one {N : ℕ} {T : Hierarchy N} {r : Fin N} (h : joint T r)
    (hl : ∀ i < r, ¬joint T i) : lose T r 1 := by
  refine ⟨h.2, ⟨0, h.1, by decide⟩, ?_⟩
  intro i hi hi1 y hy
  by_contra! he
  have hy0 : y = 0 := by omega
  exact hl i hi ⟨hy0 ▸ hy,hi1⟩

private theorem joint_earlier {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U)
    (h0 : 0 ∉ T e.lower) (h1 : 1 ∉ T e.lower) (h : joint U e.lower) :
    ∃ j < e.lower, joint T j := by
  classical
  by_contra! bad
  have hlt : e.lower < e.upper := by have := e.consecutive; omega
  have hu : joint T e.upper := ⟨e.new_below h.1,e.new_below h.2⟩
  have ho := lose_one hu (by
    intro i hi
    by_cases he : i = e.lower
    · subst i; exact fun z => h0 z.1
    · exact bad i (by have := e.consecutive; omega))
  obtain ⟨w,_,_,hw,_⟩ := e.valid_left.nontrivial e.lower
  obtain ⟨x,hx,hxl,hmin⟩ := minPart e.valid_left e.upper (fun z => z ∈ T e.lower)
      ⟨w,e.old_below hw,hw⟩ (by
        intro i hi z hz hzl y hy
        by_cases he : i = e.lower
        · exact he ▸ hy
        · have hl : i < e.lower := by have := e.consecutive; omega
          exact ((e.valid_left.ordered i e.lower hl).resolve_right fun q =>
            Set.disjoint_left.mp q hz hzl) hy)
  have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => h0 (h ▸ hxl)
  have he := lose_unique e.valid_left (x := x) ⟨hx,⟨0,hu.1,hx0⟩,hmin⟩ ho
  exact h1 (he ▸ hxl)

private theorem pre_cherry {N : ℕ} {T : Hierarchy N} (v : Valid T) {r : Fin N}
    (h : T r = cherry) (i : Fin N) (hi : i < r) : Disjoint (T i) cherry := by
  rw [← h]
  refine (v.ordered i r hi).resolve_left ?_
  intro hs
  obtain ⟨x,y,ne,hx,hy⟩ := v.nontrivial i
  rw [h] at hs
  have h0 : x ≤ 1 := hs hx
  have h1 : y ≤ 1 := hs hy
  apply hi.ne
  apply v.injective
  rw [h]
  refine Set.Subset.antisymm hs ?_
  intro z hz
  change z ≤ 1 at hz
  rcases (show z = x ∨ z = y by omega) with e|e
  · exact e ▸ hx
  · exact e ▸ hy

private theorem break_joint {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U)
    (ht : T e.lower = cherry) : ¬joint U e.lower := by
  intro h
  have hpre (i : Fin N) (hi : i < e.lower) : Disjoint (U i) cherry := by
    rw [e.unchanged i hi.ne]
    exact pre_cherry e.valid_left ht i hi
  have ho := lose_one h (by
    intro i hi z
    exact Set.disjoint_left.mp (hpre i hi) z.1 (show 0 ≤ 1 by decide))
  have extra : ∃ x ∈ U e.lower, x ∉ cherry := by
    by_contra! no
    apply e.changed
    rw [ht]
    refine Set.Subset.antisymm ?_ (fun x hx => no x hx)
    intro x hx
    change x ≤ 1 at hx
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
    · exact h.1
    · exact h.2
  obtain ⟨x,hx,hxc,hmin⟩ := minPart e.valid_right e.lower (fun z => z ∉ cherry) extra (by
    intro i hi _ _ _ y hy
    exact fun hc => Set.disjoint_left.mp (hpre i hi) hy hc)
  change ¬x ≤ 1 at hxc
  have he := lose_unique e.valid_right (x := x) ⟨hx,⟨0,h.1,by omega⟩,hmin⟩ ho
  omega

private noncomputable def score (s : Set ℕ) : ℕ := by
  classical
  exact if 0 ∉ s ∧ 1 ∉ s then 1 else 0

private noncomputable def free {N : ℕ} (T : Hierarchy N) : ℕ := ∑ r, score (T r)

private theorem free_step {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U) :
    free T + score (U e.lower) = free U + score (T e.lower) := by
  unfold free
  have same : (∑ r ∈ Finset.univ.erase e.lower, score (T r)) =
      ∑ r ∈ Finset.univ.erase e.lower, score (U r) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [e.unchanged i (Finset.mem_erase.mp hi).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.lower),
      ← Finset.sum_erase_add _ (fun r => score (U r)) (Finset.mem_univ e.lower), same]
  omega

/-- The sum of the count of clades avoiding the pair and a rank joining the
pair falls by at most one, choosing the witness rank backwards. -/
private theorem joint_nni {N : ℕ} {T U : Hierarchy N} (e : NNIEdge T U)
    {i : Fin N} (hi : joint U i) :
    ∃ j, joint T j ∧ free T + j.val ≤ free U + i.val + 1 := by
  have hf := free_step e
  have hs : score (T e.lower) ≤ 1 := by unfold score; split <;> omega
  by_cases he : i = e.lower
  · subst i
    by_cases ht : 0 ∉ T e.lower ∧ 1 ∉ T e.lower
    · obtain ⟨j,hj,hjoint⟩ := joint_earlier e ht.1 ht.2 hi
      exact ⟨j,hjoint,by omega⟩
    · have hz : score (T e.lower) = 0 := by unfold score; simp only [ht, ite_false]
      exact ⟨e.upper,⟨e.new_below hi.1,e.new_below hi.2⟩,by have := e.consecutive; omega⟩
  · refine ⟨i,?_,by omega⟩
    unfold joint at *
    rwa [e.unchanged i he] at hi

private theorem joint_rank {N : ℕ} {T U : Hierarchy N} (e : RankEdge T U)
    {i : Fin N} (hi : joint U i) :
    ∃ j, joint T j ∧ free T + j.val ≤ free U + i.val + 1 := by
  have hf : free U = free T := by
    unfold free
    simp_rw [e.swapped]
    exact Equiv.sum_comp (Equiv.swap e.lower e.upper) (fun r => score (T r))
  refine ⟨Equiv.swap e.lower e.upper i,?_,?_⟩
  · unfold joint at *
    rwa [e.swapped i] at hi
  · have := e.consecutive
    by_cases ha : i = e.lower
    · rw [ha, Equiv.swap_apply_left]; omega
    by_cases hb : i = e.upper
    · rw [hb, Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]; omega

private theorem joint_walk {N : ℕ} {T V : Hierarchy N} {a b : ℕ}
    (p : Walk Unrestricted T V a b) {i : Fin N} (hi : joint V i) :
    ∃ j, joint T j ∧ free T + j.val ≤ free V + i.val + a + b := by
  induction p with
  | nil _ _ => exact ⟨i,hi,by omega⟩
  | nni _ e _ ih =>
    obtain ⟨r,hr,hw⟩ := ih hi
    obtain ⟨j,hj,hs⟩ := joint_nni e hr
    exact ⟨j,hj,by omega⟩
  | rank _ e _ ih =>
    obtain ⟨r,hr,hw⟩ := ih hi
    obtain ⟨j,hj,hs⟩ := joint_rank e hr
    exact ⟨j,hj,by omega⟩

/-- Breaking the cherry increases the potential at its first loss. -/
private theorem walk_cases {N : ℕ} {T V : Hierarchy N} {a b : ℕ}
    (p : Walk Unrestricted T V a b) {i : Fin N} (hi : joint V i) :
    ∀ r, T r = cherry → Walk (Contains cherry) T V a b ∨
      free T + r.val + 2 ≤ free V + i.val + a + b := by
  induction p with
  | nil hv _ =>
    exact fun r hr => Or.inl (Walk.nil hv ⟨r,hr⟩)
  | @nni T U V a b _ e q ih =>
    intro r hr
    have hf := free_step e
    by_cases he : r = e.lower
    · subst r
      obtain ⟨j,hj,hw⟩ := joint_walk q hi
      have hlt : e.lower < j := by
        rcases lt_trichotomy e.lower j with h|h|h
        · exact h
        · exact (break_joint e hr (h.symm ▸ hj)).elim
        · have hj0 : 0 ∈ T j := by rw [← e.unchanged j h.ne]; exact hj.1
          exact (Set.disjoint_left.mp (pre_cherry e.valid_left hr j h) hj0
            (show 0 ≤ 1 by decide)).elim
      have hz : score (T e.lower) = 0 := by
        rw [hr]
        simp [score, cherry]
      right
      omega
    · have hu : U r = cherry := (e.unchanged r he).trans hr
      rcases ih hi r hu with hp|hp
      · exact Or.inl (Walk.nni ⟨r,hr⟩ e hp)
      · have hs : score (T e.lower) ≤ 1 := by unfold score; split <;> omega
        right
        omega
  | @rank T U V a b _ e q ih =>
    intro r hr
    let j := Equiv.swap e.lower e.upper r
    have hj : U j = cherry := by rw [e.swapped]; simpa [j] using hr
    rcases ih hi j hj with hp|hp
    · exact Or.inl (Walk.rank ⟨r,hr⟩ e hp)
    · have hf : free U = free T := by
        unfold free
        simp_rw [e.swapped]
        exact Equiv.sum_comp (Equiv.swap e.lower e.upper) (fun z => score (T z))
      have le : r.val ≤ j.val + 1 := by
        have := e.consecutive
        by_cases ha : r = e.lower
        · simp only [j,ha,Equiv.swap_apply_left]; omega
        by_cases hb : r = e.upper
        · simp only [j,hb,Equiv.swap_apply_right]; omega
        simp only [j,Equiv.swap_apply_of_ne_of_ne ha hb]; omega
      right
      omega

private theorem free_p (k j : ℕ) (hj : j ≤ k) : free (P k j) = j := by
  classical
  have he : (free (P k j) : ℝ) = badValue (P k j) := by
    unfold free badValue
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ∈ P k j i
    · simp [score,h]
    · have hn : 1 ∉ P k j i := by
        change ¬pRaw j (i.val + 1) 0 at h
        change ¬pRaw j (i.val + 1) 1
        unfold pRaw at *
        omega
      simp [score,h,hn]
  exact_mod_cast he.trans (badValue_P k j hj)

private theorem nni_min {N : ℕ} {T V : Hierarchy N} {a b : ℕ}
    (p : Walk Unrestricted T V a b) : badValue T ≤ badValue V + (a : ℝ) := by
  induction p with
  | nil _ _ => simp
  | nni _ e _ ih => push_cast; linarith [nni_bad_bound e]
  | rank _ e _ ih => linarith [rank_bad_eq e]

private theorem forget {N : ℕ} {T V : Hierarchy N} {a b : ℕ}
    (p : Walk (Contains cherry) T V a b) : Walk Unrestricted T V a b := by
  induction p with
  | nil hv _ => exact Walk.nil hv trivial
  | nni _ e _ ih => exact Walk.nni trivial e ih
  | rank _ e _ ih => exact Walk.rank trivial e ih

theorem unrestricted_counts (k a b : ℕ)
    (p : Walk Unrestricted (source k) (target k) a b) :
    k ≤ a ∧ (k ≤ b ∨ 2 * k + 2 ≤ a + b) := by
  constructor
  · have h := nni_min p
    unfold source target at h
    rw [badValue_P k k le_rfl, badValue_P k 0 (by omega)] at h
    norm_num at h
    exact h
  · let r : Fin (k+2) := ⟨k,by omega⟩
    have hr : source k r = cherry := by
      ext z
      change pRaw k (k+1) z ↔ z ≤ 1
      unfold pRaw
      omega
    have hi : joint (target k) 0 := by
      change pRaw 0 1 0 ∧ pRaw 0 1 1
      unfold pRaw
      omega
    rcases walk_cases p hi r hr with h|h
    · exact Or.inl (preserving_counts k a b h).2
    · unfold source target at h
      rw [free_p k k le_rfl, free_p k 0 (by omega)] at h
      change k + k + 2 ≤ 0 + 0 + a + b at h
      right
      omega

theorem unrestricted_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk Unrestricted (source k) (target k) a b ∧
      w = cost ρ a b} (min ((k : ℝ) * (ρ + 1)) (2 * (k : ℝ) + 2)) := by
  constructor
  · rcases le_total ((k : ℝ) * (ρ + 1)) (2 * (k : ℝ) + 2) with h|h
    · rw [min_eq_left h]
      refine ⟨k,k,forget (preserving_walk k),?_⟩
      unfold cost
      ring
    · rw [min_eq_right h]
      exact ⟨2*k+2,0,shortcut_walk k,by simp [cost]⟩
  · rintro w ⟨a,b,p,rfl⟩
    obtain ⟨ha,h⟩ := unrestricted_counts k a b p
    have ha' : (k : ℝ) ≤ a := by exact_mod_cast ha
    unfold cost
    rcases h with hb|hs
    · have hb' : (k : ℝ) ≤ b := by exact_mod_cast hb
      exact (min_le_left _ _).trans (by nlinarith)
    · have hs' : 2 * (k : ℝ) + 2 ≤ (a : ℝ) + b := by exact_mod_cast hs
      rcases le_total 1 ρ with hr|hr
      · exact (min_le_right _ _).trans (by nlinarith)
      · exact (min_le_left _ _).trans (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha'),
            mul_le_mul_of_nonneg_left hs' hρ])

theorem obstruction_iff (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Obstruction ρ k ↔ 2 < (k : ℝ) * (ρ - 1) := by
  constructor
  · rintro ⟨a,b,p,h⟩
    have hmin := (unrestricted_exact k ρ hρ).2
      (show cost ρ a b ∈ {w : ℝ | ∃ c d, Walk Unrestricted (source k) (target k) c d ∧
        w = cost ρ c d} from ⟨a,b,p,rfl⟩)
    have less := h k k (preserving_walk k)
    unfold cost at *
    rcases min_le_iff.mp hmin with h|h <;> nlinarith
  · intro h
    have hr : 1 < ρ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact obstruction_of_gap k ρ hr h

end WeightedCluster
