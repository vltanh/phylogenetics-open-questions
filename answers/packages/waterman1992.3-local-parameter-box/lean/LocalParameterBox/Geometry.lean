module
public import LocalParameterBox.Keys
public section
noncomputable section
namespace LocalParameterBox
open Set Filter
open scoped Topology

private theorem continuous_val (s : Plane) : Continuous (val s) := by
  unfold val dot
  fun_prop

private theorem val_affine (s : Plane) (a b : ℝ) (hab : a + b = 1) (x y : V) :
    val s (a • x + b • y) = a * val s x + b * val s y := by
  unfold val dot
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (s.slope _), ← Finset.mul_sum]
  linear_combination -s.base * hab

private theorem val_line (s : Plane) (p q : V) (t : ℝ) :
    val s (p + t • (q-p)) = val s p + t*(val s q-val s p) := by
  have he : p + t • (q-p) = (1-t) • p + t • q := by module
  rw [he, val_affine s (1-t) t (by ring)]
  ring

private theorem vanishes_from_interior (D : Finset Plane) (m : V)
    (hm : m ∈ interior (domain D)) (s : Plane) (hs : s ∈ D)
    (hz : val s m = 0) (p : V) : val s p = 0 := by
  let line (t : ℝ) : V := m + t • (p-m)
  have cont : Continuous line := by unfold line; fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝 0, line t ∈ domain D := by
    have lim : Tendsto line (𝓝 0) (𝓝 (line 0)) := cont.continuousAt
    have atCenter : domain D ∈ 𝓝 (line 0) := by
      simpa [line] using (mem_interior_iff_mem_nhds.mp hm)
    exact lim.eventually atCenter
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have negative : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, htp⟩ := (positive.and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u, hu, hup⟩ := (negative.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := htp s hs
  have h₂ := hup s hs
  simp only [line,val_line,hz,sub_zero,zero_add] at h₁ h₂
  have hle : val s p ≤ 0 := le_of_not_gt (fun hh =>
    (not_lt_of_ge h₂) (mul_neg_of_neg_of_pos hu hh))
  exact le_antisymm hle (nonneg_of_mul_nonneg_right h₁ ht)

theorem oracle_robust (D A : Finset Plane) (m p : V) (hmi : m ∈ interior (domain D))
    (hp : p ∈ domain D) (s : Plane) (hw : wins m p A s) :
    optimal A s p ∧ robust (domain D) A s := by
  refine ⟨wins_optimal hw, hw.1, ?_⟩
  let E := D.filter fun h => 0 < val h m
  let R := A.erase s
  let U := (⋂ a : E, {z | 0 < val (a:Plane) z}) ∩
    (⋂ a : R, {z | val (a:Plane) z < val s z})
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite (fun a : E => isOpen_lt continuous_const (continuous_val a))).inter
      (isOpen_iInter_of_finite (fun a : R => isOpen_lt (continuous_val a) (continuous_val s)))
  have lex (a : Plane) (ha : a ∈ R) : greater (key m p s) (key m p a) := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ha
    have h := hw.2 a hmem
    rcases lt_trichotomy (toLex (key m p a)) (toLex (key m p s)) with hlt | he | hgt
    · exact (greater_lex _ _).mpr hlt
    · exact (hne (key_injective m p (toLex.injective he))).elim
    · exact (h ((greater_lex _ _).mpr hgt)).elim
  have eventuallyBetter : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ R, val a (pert m p t) < val s (pert m p t) :=
    (R.finite_toSet.eventually_all).mpr (fun a ha => perturb_strict m p s a (lex a ha))
  have eventuallyInside : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ E, 0 < val a (pert m p t) := by
    apply (E.finite_toSet.eventually_all).mpr
    intro a ha
    obtain ⟨hd, hm⟩ := Finset.mem_filter.mp ha
    have keyPos : greater (key m p a) (key m p zero) := by
      rcases lt_or_eq_of_le (hp a hd) with h | hz
      · refine ⟨0, fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim, ?_⟩
        simpa [key,val,dot,zero] using h
      · have hz' : val a p = 0 := hz.symm
        have delta : dot a.slope (m-p) = val a m - val a p := by
          simp [dot,val,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
        refine ⟨1,fun j hj => ?_,?_⟩
        · have hj' : j = 0 := Fin.eq_of_val_eq (by omega)
          subst j
          change val a p = val zero p
          rw [hz']
          simp [val, dot, zero]
        · change dot zero.slope (m-p) < dot a.slope (m-p)
          rw [delta, hz', sub_zero]
          simpa [dot, zero] using hm
    simpa [val,zero,dot] using perturb_strict m p a zero keyPos
  obtain ⟨t,hin,hbetter⟩ := (eventuallyInside.and eventuallyBetter).exists
  have hpt : pert m p t ∈ U := by
    refine ⟨mem_iInter.mpr (fun h => hin h h.property), mem_iInter.mpr (fun a => hbetter a a.property)⟩
  refine ⟨U,hU,⟨pert m p t,hpt⟩,?_,?_⟩
  · intro z hz a ha
    by_cases hm : 0 < val a m
    · exact ((mem_iInter.mp hz.1) ⟨a, Finset.mem_filter.mpr ⟨ha,hm⟩⟩).le
    · have he := le_antisymm (le_of_not_gt hm) (interior_subset hmi a ha)
      exact (vanishes_from_interior D m hmi a ha he z).ge
  · intro z hz a ha hne
    exact (mem_iInter.mp hz.2) ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩⟩

private theorem domain_convex (D : Finset Plane) : Convex ℝ (domain D) := by
  intro x hx y hy a b ha hb hab s hs
  rw [val_affine s a b hab]
  exact add_nonneg (mul_nonneg ha (hx s hs)) (mul_nonneg hb (hy s hs))

private theorem domain_closed (D : Finset Plane) : IsClosed (domain D) := by
  have he : domain D = ⋂ s : D, (val (s:Plane)) ⁻¹' Ici 0 := by
    ext p
    simp [domain]
  rw [he]
  exact isClosed_iInter fun s => isClosed_Ici.preimage (continuous_val s)

private def subtract (s q : Plane) : Plane := ⟨s.base-q.base, s.slope-q.slope⟩

private theorem val_subtract (s q : Plane) (p : V) : val (subtract s q) p = val s p - val q p := by
  simp [val, dot, subtract, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem cell_domain (D S : Finset Plane) (s : Plane) :
    cell (domain D) S s = domain (D ∪ S.image (subtract s)) := by
  ext p
  constructor
  · intro hp a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hp.1 a h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (val_subtract s q p).symm ▸ sub_nonneg.mpr (hp.2 q hq)
  · intro hp
    refine ⟨fun a ha => hp a (Finset.mem_union_left _ ha), fun q hq => ?_⟩
    have h := hp (subtract s q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    exact sub_nonneg.mp ((val_subtract s q p) ▸ h)

private theorem extreme_domain_finite (D : Finset Plane) : {p | extreme (domain D) p}.Finite := by
  classical
  let active (p : V) := D.filter fun d => val d p = 0
  have hinj : Set.InjOn active {p | extreme (domain D) p} := by
    intro p hp q hq he
    let line (t : ℝ) : V := p+t • (q-p)
    have lim : ∀ᶠ t : ℝ in 𝓝 0, line t ∈ domain D := by
      apply (D.finite_toSet.eventually_all).mpr
      intro d hd
      by_cases hdp : val d p = 0
      · have hdq : val d q = 0 := (Finset.mem_filter.mp (show d ∈ active q from
          he ▸ Finset.mem_filter.mpr ⟨hd,hdp⟩)).2
        exact Eventually.of_forall fun t => by simp [line, val_line, hdp, hdq]
      · have strict : 0 < val d p := lt_of_le_of_ne (hp.1 d hd) (Ne.symm hdp)
        have hcont : Continuous (fun t : ℝ => val d (line t)) :=
          (continuous_val d).comp (by unfold line; fun_prop)
        have ht : Tendsto (fun t : ℝ => val d (line t)) (𝓝 0) (𝓝 (val d p)) := by
          have h : Tendsto (fun t : ℝ => val d (line t)) (𝓝 0) (𝓝 (val d (line 0))) :=
            hcont.continuousAt
          simpa only [line, zero_smul, add_zero] using h
        exact (ht.eventually (Ioi_mem_nhds strict)).mono fun t ht => ht.le
    have hneg : ∀ᶠ t : ℝ in 𝓝 0, line (-t) ∈ domain D := by
      have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-(0:ℝ))) :=
          continuous_neg.continuousAt
        simpa only [neg_zero] using h
      exact neg.eventually lim
    have sides : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ line t ∈ domain D ∧ line (-t) ∈ domain D := by
      have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      exact ht.and ((lim.and hneg).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, ht, lp, lm⟩ := sides.exists
    have mid : (1/2:ℝ) • (line t + line (-t)) = p := by unfold line; module
    have wall := hp.2 (line t) lp (line (-t)) lm mid
    funext i
    have hi := congrFun wall i
    change p i + t*(q i-p i) = p i at hi
    have hz : t * (q i-p i) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')).symm
  have hfin : (active '' {p | extreme (domain D) p}).Finite :=
    D.powerset.finite_toSet.subset (by
      rintro _ ⟨p, _, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  exact hfin.of_finite_image hinj

private theorem extreme_iff (K : Set V) (hv : Convex ℝ K) (p : V) :
    extreme K p ↔ p ∈ K.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp, fun x hx y hy hxy => ?_⟩
    obtain ⟨a,b,ha,hb,hab,repr⟩ := hxy
    let t := min a b / 2
    have ht : 0 < t := div_pos (lt_min ha hb) (by norm_num)
    have ta : t ≤ a := (half_le_self (lt_min ha hb).le).trans (min_le_left _ _)
    have tb : t ≤ b := (half_le_self (lt_min ha hb).le).trans (min_le_right _ _)
    let u := (a+t) • x + (b-t) • y
    let v := (a-t) • x + (b+t) • y
    have hu : u ∈ K := hv hx hy (by linarith) (by linarith) (by linarith)
    have hv' : v ∈ K := hv hx hy (by linarith) (by linarith) (by linarith)
    have mid : (1/2:ℝ) • (u+v) = p := by
      rw [← repr]
      unfold u v
      module
    have hUp := he u hu v hv' mid
    have xy : x = y := by
      funext i
      have E := congrFun (hUp.trans repr.symm) i
      change (a+t)*x i + (b-t)*y i = a*x i+b*y i at E
      have Z : t*(x i-y i) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_left ht.ne')
    rw [← repr, ← xy, ← add_smul, hab, one_smul]
  · rintro ⟨hp,he⟩
    refine ⟨hp,fun x hx y hy hxy => he x hx y hy ?_⟩
    exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by rw [← smul_add, hxy]⟩

theorem vertices_span (D S : Finset Plane) (s : Plane) (compact : IsCompact (domain D)) :
    convexHull ℝ {p | extreme (cell (domain D) S s) p} = cell (domain D) S s := by
  let E := D ∪ S.image (subtract s)
  rw [cell_domain]
  have hsub : domain E ⊆ domain D :=
    fun p hp h hh => hp h (Finset.mem_union_left _ hh)
  have hc := compact.of_isClosed_subset (domain_closed E) hsub
  have hv := domain_convex E
  have same : {p | extreme (domain E) p} = (domain E).extremePoints ℝ := by
    ext p
    exact extreme_iff _ hv p
  change convexHull ℝ {p | extreme (domain E) p} = domain E
  have hclosed : IsClosed (convexHull ℝ {p | extreme (domain E) p}) :=
    ((extreme_domain_finite E).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have km := closure_convexHull_extremePoints hc hv
  rw [← same, hclosed.closure_eq] at km
  exact km

theorem vertex_certificate (D A S : Finset Plane) (compact : IsCompact (domain D))
    (hs : S ⊆ A) (hne : S.Nonempty)
    (certificate : ∀ p, cellVertex (domain D) S p → agrees A S p) :
    ∀ p ∈ domain D, agrees A S p := by
  intro p hp
  obtain ⟨s, hsS, hBest⟩ := Finset.exists_max_image S (fun q => val q p) hne
  refine ⟨s, hsS, hs hsS, fun a ha => ?_⟩
  have hpCell : p ∈ cell (domain D) S s := ⟨hp, hBest⟩
  have span : p ∈ convexHull ℝ {x | extreme (cell (domain D) S s) x} := by
    rwa [vertices_span D S s compact]
  have each : {x | extreme (cell (domain D) S s) x} ⊆ {x | val a x ≤ val s x} := by
    intro x hx
    obtain ⟨q,hq,haq⟩ := certificate x ⟨s,hsS,hx⟩
    exact (haq.2 a ha).trans (hx.1.2 q hq)
  have convex : Convex ℝ {x | val a x ≤ val s x} := by
    intro x hx y hy u v hu hv huv
    change val a (u • x + v • y) ≤ val s (u • x + v • y)
    rw [val_affine a u v huv, val_affine s u v huv]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
  exact convexHull_min each convex span


theorem extreme_subset {X : Type} [AddCommGroup X] [Module ℝ X] (K L : Set X)
    (p : X) (hl : L ⊆ K) (hp : p ∈ L) (h : extreme K p) : extreme L p := by
  exact ⟨hp,fun x hx y hy he => h.2 x (hl hx) y (hl hy) he⟩

theorem success_vertex (B : Set V) (A S : Finset Plane) (p : V)
    (hs : S ⊆ A) (hv : cellVertex B S p) (ha : agrees A S p) :
    p ∈ graphVertices B A := by
  obtain ⟨s, hsS, he⟩ := hv
  obtain ⟨t, htS, ht⟩ := ha
  have htEq : val t p = val s p :=
    le_antisymm (he.1.2 t htS) (ht.2 s (hs hsS))
  have hOpt : optimal A s p := ⟨hs hsS, fun q hq => htEq ▸ ht.2 q hq⟩
  have ft : (p, val s p) ∈ epi B A := ⟨he.1.1, hOpt.2⟩
  have ex : extreme (epi B S) (p, val s p) := by
    refine ⟨⟨he.1.1, he.1.2⟩, ?_⟩
    intro u hu v hv mid
    have mid1 : (1/2:ℝ) • (u.1+v.1) = p := congrArg Prod.fst mid
    have mid2 : (1/2:ℝ) * (u.2+v.2) = val s p := congrArg Prod.snd mid
    have valmid := val_affine s (1/2) (1/2) (by norm_num) u.1 v.1
    rw [← smul_add, mid1] at valmid
    have huEq : u.2 = val s u.1 := by linarith [hu.2 s hsS, hv.2 s hsS]
    have hvEq : v.2 = val s v.1 := by linarith [hu.2 s hsS, hv.2 s hsS]
    have cubeU : u.1 ∈ cell B S s := ⟨hu.1, fun a ha => huEq ▸ hu.2 a ha⟩
    have cubeV : v.1 ∈ cell B S s := ⟨hv.1, fun a ha => hvEq ▸ hv.2 a ha⟩
    have edge := he.2 u.1 cubeU v.1 cubeV mid1
    exact Prod.ext edge (huEq.trans (congrArg (val s) edge))
  have epiSub : epi B A ⊆ epi B S := fun _ h => ⟨h.1, fun a ha => h.2 a (hs ha)⟩
  exact ⟨s, hs hsS, hOpt, extreme_subset _ _ _ epiSub ft ex⟩


theorem run_charges (B : Set V) (m : V) (A S : Finset Plane) (C : Finset V) (n : Nat)
    (h : Run B m A S C n) : n = S.card + C.card := by
  induction h with
  | start s _ => simp
  | success old p hv fresh ok ih => simp [Finset.card_insert_of_notMem fresh,ih] <;> omega
  | cut old p s hv fresh win viol ih =>
    have hnew : s ∉ _ := fun hs => (lt_irrefl _ (viol s hs))
    simp [Finset.card_insert_of_notMem hnew,ih] <;> omega

theorem run_invariant (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n) :
    (∀ s ∈ S, robust (domain D) A s) ∧
    (∀ p ∈ C, p ∈ graphVertices (domain D) A ∧ agrees A S p) := by
  induction h with
  | start s hs =>
    exact ⟨fun t ht => (Finset.mem_singleton.mp ht).symm ▸
        (oracle_robust D A m m hmi (interior_subset hmi) s hs).2, by simp⟩
  | success old p hv fresh ok ih =>
    refine ⟨ih.1, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with hqp | hq
    · rw [hqp]
      exact ⟨success_vertex _ A _ p (fun s hs => (ih.1 s hs).1) hv ok, ok⟩
    · exact ih.2 q hq
  | cut old p s hv fresh win viol ih =>
    refine ⟨fun t ht => ?_, fun q hq => ?_⟩
    · rcases Finset.mem_insert.mp ht with hts | ht
      · rw [hts]
        obtain ⟨r,hr,hrv⟩ := hv
        exact (oracle_robust D A m p hmi hrv.1.1 s win).2
      · exact ih.1 t ht
    · obtain ⟨hQ,r,hr,hor⟩ := ih.2 q hq
      exact ⟨hQ,r,Finset.mem_insert_of_mem hr,hor⟩


theorem finite_graph (D A : Finset Plane) (_compact : IsCompact (domain D)) :
    (graphVertices (domain D) A).Finite := by
  have cellFinite (s : Plane) : {x | extreme (cell (domain D) A s) x}.Finite := by
    rw [cell_domain]
    exact extreme_domain_finite _
  have unionFinite : (⋃ s ∈ (A : Set Plane), {x | extreme (cell (domain D) A s) x}).Finite :=
    A.finite_toSet.biUnion fun s _ => cellFinite s
  apply unionFinite.subset
  rintro p ⟨s,hs,ho,he⟩
  have hCell : p ∈ cell (domain D) A s := ⟨he.1.1,ho.2⟩
  refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, hCell, ?_⟩⟩
  intro u hu v hv hm
  have eu : (u,val s u) ∈ epi (domain D) A := hu
  have ev : (v,val s v) ∈ epi (domain D) A := hv
  have mid : (1/2:ℝ) • ((u,val s u)+(v,val s v)) = (p,val s p) := by
    refine Prod.ext hm ?_
    have h := val_affine s (1/2) (1/2) (by norm_num) u v
    rw [← smul_add, hm] at h
    change (1/2:ℝ) * (val s u + val s v) = val s p
    linarith
  exact congrArg Prod.fst (he.2 _ eu _ ev mid)


theorem query_bound (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) :
    n ≤ ({s : Plane | robust (domain D) A s} : Set Plane).ncard +
      (graphVertices (domain D) A).ncard := by
  obtain ⟨hs,hc⟩ := run_invariant D A S m C n hmi h
  have hf : ({s : Plane | robust (domain D) A s} : Set Plane).Finite :=
    A.finite_toSet.subset (fun s h => h.1)
  rw [run_charges _ _ _ _ _ _ h]
  apply Nat.add_le_add
  · simpa using Set.ncard_le_ncard (show (S : Set Plane) ⊆ _ from fun p hp => hs p hp) hf
  · simpa using Set.ncard_le_ncard (show (C : Set V) ⊆ _ from fun p hp => (hc p hp).1)
      (finite_graph D A hcomp)

theorem output (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (hcomp : IsCompact (domain D))
    (h : Run (domain D) m A S C n) (stop : done (domain D) S C) :
    (∀ p ∈ domain D, agrees A S p) ∧ (∀ s, s ∈ S ↔ robust (domain D) A s) := by
  have nonempty {S C n} (run : Run (domain D) m A S C n) : S.Nonempty := by
    induction run with
    | start s win => exact ⟨s, by simp⟩
    | success old p hv fresh ok ih => exact ih
    | cut old p s hv fresh win viol ih => exact ⟨s, by simp⟩
  have hne := nonempty h
  obtain ⟨hs,hc⟩ := run_invariant D A S m C n hmi h
  have all := vertex_certificate D A S hcomp (fun s h => (hs s h).1) hne
    (fun p hv => (hc p (stop p hv)).2)
  refine ⟨all,fun s => ⟨hs s,?_⟩⟩
  rintro ⟨hsa,U,_,⟨p,hp⟩,hUB,strict⟩
  obtain ⟨t,ht,_,hopt⟩ := all p (hUB hp)
  by_contra hmiss
  have hne' : t ≠ s := fun he => hmiss (he ▸ ht)
  exact (not_lt_of_ge (hopt s hsa)) (strict p hp t (hs t ht).1 hne')

theorem progress (D A S : Finset Plane) (m : V) (C : Finset V) (n : Nat)
    (hmi : m ∈ interior (domain D)) (h : Run (domain D) m A S C n)
    (unfinished : ¬ done (domain D) S C) :
    ∃ S' C', Run (domain D) m A S' C' (n+1) := by
  have nonempty {S C n} (run : Run (domain D) m A S C n) : A.Nonempty := by
    induction run with
    | start s win => exact ⟨s,win.1⟩
    | success old p hv fresh ok ih => exact ih
    | cut old p s hv fresh win viol ih => exact ih
  unfold done at unfinished
  push Not at unfinished
  obtain ⟨p,hv,hfresh⟩ := unfinished
  by_cases ha : agrees A S p
  · exact ⟨S, insert p C, Run.success h p hv hfresh ha⟩
  · obtain ⟨s,hwin⟩ := exists_wins A (nonempty h) m p
    have hs := wins_optimal hwin
    obtain ⟨known,_⟩ := run_invariant D A S m C n hmi h
    refine ⟨insert s S,C,Run.cut h p s hv hfresh hwin ?_⟩
    intro q hq
    have hqA := (known q hq).1
    apply lt_of_le_of_ne (hs.2 q hqA)
    intro eq
    exact ha ⟨q,hq,hqA,fun t ht => eq ▸ hs.2 t ht⟩

theorem bary_relative (Q : Finset V) (h : Q.Nonempty) :
    relativePoint (convexHull ℝ (Q : Set V)) (bary Q) := by
  let k : ℝ := (Q.card : ℝ)⁻¹
  have mass_pos : (0:ℝ) < Q.card := by exact_mod_cast h.card_pos
  have kp : 0 < k := inv_pos.mpr mass_pos
  have ks : k ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h.card_pos)
  have hsum : ∑ x ∈ Q, k = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ mass_pos.ne'
  have same : ∑ x ∈ Q, k • x = bary Q := by
    rw [← Finset.smul_sum]
    rfl
  refine ⟨Finset.mem_convexHull'.mpr ⟨fun _ => k, fun _ _ => kp.le, hsum, same⟩, ?_⟩
  intro x hx _
  obtain ⟨w, hw, sumW, hxForm⟩ := Finset.mem_convexHull'.mp hx
  let t : ℝ := k/2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < 1 := by dsimp [t]; linarith
  let w' (z : V) := (k - t*w z)/(1-t)
  have upper (z : V) (hz : z ∈ Q) : w z ≤ 1 := by
    rw [← sumW]
    exact Finset.single_le_sum hw hz
  have hnew (z : V) (hz : z ∈ Q) : 0 ≤ w' z := by
    apply div_nonneg _ (sub_nonneg.mpr ht'.le)
    have hb := mul_le_mul_of_nonneg_left (upper z hz) ht.le
    dsimp [t] at *
    linarith
  have newSum : ∑ z ∈ Q, w' z = 1 := by
    unfold w'
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, sumW, mul_one,
      div_self (sub_ne_zero.mpr ht'.ne')]
  let y := ∑ z ∈ Q, w' z • z
  have hy : y ∈ convexHull ℝ (Q : Set V) :=
    Finset.mem_convexHull'.mpr ⟨w', hnew, newSum, rfl⟩
  refine ⟨y, hy, t, ht, ht', ?_⟩
  rw [← same, ← hxForm]
  unfold y
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  unfold w'
  field_simp [sub_ne_zero.mpr ht'.ne']
  ring


theorem face_ties (A : Finset Plane) (s : Plane) (G : Set V) (p q : V)
    (hs : ∀ z ∈ G, optimal A s z) (hp : relativePoint G p) (hq : relativePoint G q) :
    ∀ f ∈ A, optimal A f p ↔ optimal A f q := by
  intro f hf
  have step (p q : V) (hp : relativePoint G p) (hq : relativePoint G q)
      (hopt : optimal A f p) : optimal A f q := by
    by_cases he : q = p
    · simpa [he] using hopt
    obtain ⟨y,hy,t,ht,hlt,rep⟩ := hp.2 q hq.1 he
    have eq : val s p = val f p :=
      le_antisymm (hopt.2 _ (hs p hp.1).1) ((hs p hp.1).2 _ hf)
    have gq := (hs q hq.1).2 f hf
    have gy := (hs y hy).2 f hf
    have value (k : Plane) : val k p = t*val k q +(1-t)*val k y := by
      rw [rep, val_affine k t (1-t) (by ring)]
    have z : t * (val s q-val f q) = 0 := by
      nlinarith [value s, value f, mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr gy)]
    have eq' : val s q=val f q := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ht.ne')
    exact ⟨hf, fun a ha => eq' ▸ (hs q hq.1).2 a ha⟩
  exact ⟨step p q hp hq, step q p hq hp⟩


theorem path_face_ties (d : α → α → ℝ) (x y : List α) (T : Plane → Plane)
    (s : Plane) (G : Set V) (p q : V) (path : Path) (hpath : path ∈ paths x.length y.length)
    (hs : ∀ z ∈ G, optimal (scores d x y T) s z)
    (hp : relativePoint G p) (hq : relativePoint G q) :
    optimal (scores d x y T) (T (summary d x y path)) p ↔
    optimal (scores d x y T) (T (summary d x y path)) q := by
  apply face_ties (scores d x y T) s G p q hs hp hq
  simp only [scores, List.mem_toFinset, List.mem_map]
  exact ⟨path,hpath,rfl⟩

end LocalParameterBox
