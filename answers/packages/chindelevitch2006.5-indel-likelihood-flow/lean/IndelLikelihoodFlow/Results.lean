module

public import IndelLikelihoodFlow.Model

@[expose] public section

open IndelLikelihoodFlow Finset

namespace IndelLikelihoodFlowChallenge

theorem repeated_destination_columns (b : Branch) (past : Label) :
    b.entry past .conservation = b.entry past .starredConservation ∧
    b.entry past .deletion = b.entry past .starredDeletion ∧
    b.entry past .insertion = b.entry past .starredInsertion := by
  cases past <;> exact ⟨rfl, rfl, rfl⟩

theorem unique_interface_weight {m : ℕ} (b : Interface m) (table : Tables m)
    (S T : Finset (State m)) (s t : State m)
    (h : b.Factors table S T) (hs : s ∈ S) (ht : t ∈ T) :
    before b table s (b.u s, b.v t) * after b table (b.u s, b.v t) t =
      kernel table s t ∧
    ∀ z, z ≠ (b.u s, b.v t) → before b table s z * after b table z t = 0 := by
  obtain ⟨hcover, hfl, hfr, hlr, hf⟩ := h
  obtain ⟨hF, hL, hR⟩ := hf s hs t ht
  have hu : b.separate ∪ b.left ∪ b.right = univ := by
    ext e
    simp only [mem_union, mem_univ, iff_true]
    rcases hcover e with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdis : Disjoint (b.separate ∪ b.left) b.right :=
    disjoint_union_left.mpr ⟨hfr, hlr⟩
  constructor
  · simp only [before, after, ite_true]
    have h1 : (∏ e ∈ b.right, table e (s e) (b.v t e)) =
        ∏ e ∈ b.right, table e (s e) (t e) := by
      apply prod_congr rfl
      intro e he
      simp only [Interface.v, maskSignature, he, ite_true]
      exact (hR e he).symm
    have h2 : (∏ e ∈ b.left, table e (b.u s e) (t e)) =
        ∏ e ∈ b.left, table e (s e) (t e) := by
      apply prod_congr rfl
      intro e he
      simp only [Interface.u, maskSignature, he, ite_true]
      exact (hL e he).symm
    have h3 : (∏ e ∈ b.separate, table e (s e) (t e)) =
        (∏ e ∈ b.separate, b.leftFactor e (s e)) * (∏ e ∈ b.separate, b.rightFactor e (t e)) := by
      simp only [← prod_mul_distrib]
      exact prod_congr rfl hF
    rw [h1, h2, kernel, ← hu, prod_union hdis, prod_union hfl, h3]
    ring
  · intro z hz
    obtain ⟨u, v⟩ := z
    by_cases ha : b.u s = u
    · have hb : b.v t ≠ v := fun he => hz (Prod.ext ha.symm he.symm)
      simp [after, hb]
    · simp [before, ha]

theorem sum_interface_weight {m : ℕ} (b : Interface m) (table : Tables m)
    (S T : Finset (State m)) (s t : State m)
    (h : b.Factors table S T) (hs : s ∈ S) (ht : t ∈ T) :
    ∑ z ∈ (S.image b.u).product (T.image b.v),
      before b table s z * after b table z t = kernel table s t := by
  obtain ⟨he, hz⟩ := unique_interface_weight b table S T s t h hs ht
  have hm : (b.u s, b.v t) ∈ (S.image b.u).product (T.image b.v) :=
    mem_product.mpr ⟨mem_image_of_mem _ hs, mem_image_of_mem _ ht⟩
  rw [sum_eq_single_of_mem (b.u s, b.v t) hm (fun z _ hne => hz z hne), he]

private def outgoing {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (v : Fin n) : ℚ :=
  ∑ e, if g.tail e = v then f e else 0

private def incoming {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (v : Fin n) : ℚ :=
  ∑ e, if g.head e = v then f e else 0

private def net {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (v : Fin n) : ℚ :=
  outgoing g f v - incoming g f v

private def mark {n : ℕ} (a v : Fin n) : ℚ := if a = v then 1 else 0

private def balance {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (mass : ℚ) : Prop :=
  ∀ v, net g f v = mass * (mark g.starts v - mark g.ends v)

private theorem net_as_sum {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (v : Fin n) :
    net g f v = ∑ e, (mark (g.tail e) v - mark (g.head e) v) * f e := by
  simp [net, outgoing, incoming, mark, sub_mul, ite_mul, sum_sub_distrib]

private theorem net_add {n m : ℕ} (g : Trellis n m) (f h : Fin m → ℚ) (v : Fin n) :
    net g (fun e => f e + h e) v = net g f v + net g h v := by
  simp only [net_as_sum, mul_add, sum_add_distrib]

private theorem net_sub_scaled {n m : ℕ} (g : Trellis n m) (f h : Fin m → ℚ) (d : ℚ) (v : Fin n) :
    net g (fun e => f e - d * h e) v = net g f v - d * net g h v := by
  simp only [net_as_sum, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  ring

private theorem net_single {n m : ℕ} (g : Trellis n m) (e : Fin m) (v : Fin n) :
    net g (fun k => if k = e then 1 else 0) v = mark (g.tail e) v - mark (g.head e) v := by
  simp [net_as_sum, mul_ite]

private theorem path_tail_le {n m : ℕ} (g : Trellis n m) {v : Fin n}
    {path : List (Fin m)} (hpath : g.pathFrom v path) {e : Fin m} (he : e ∈ path) :
    v ≤ g.tail e := by
  induction path generalizing v with
  | nil => simp at he
  | cons a path ih =>
    obtain ⟨ha, ht⟩ := hpath
    rcases List.mem_cons.mp he with rfl | he
    · exact ha.ge
    · exact (ha.ge.trans (g.topological a).le).trans (ih ht he)

private theorem path_vertex_le {n m : ℕ} (g : Trellis n m) {v : Fin n}
    {path : List (Fin m)} (hpath : g.pathFrom v path) : v ≤ g.ends := by
  induction path generalizing v with
  | nil => exact hpath.le
  | cons e path ih =>
    obtain ⟨he, hr⟩ := hpath
    exact (he.ge.trans (g.topological e).le).trans (ih hr)

private theorem path_net {n m : ℕ} (g : Trellis n m) {v : Fin n}
    {path : List (Fin m)} (hpath : g.pathFrom v path) (w : Fin n) :
    net g (pathVector path) w = mark v w - mark g.ends w := by
  induction path generalizing v with
  | nil =>
    have hv : v = g.ends := hpath
    simp [net, outgoing, incoming, pathVector, hv]
  | cons e path ih =>
    obtain ⟨he, hr⟩ := hpath
    have hn : e ∉ path := fun hm => (g.topological e).not_ge (path_tail_le g hr hm)
    have heq : pathVector (e :: path) =
        (fun k => (if k = e then 1 else 0) + pathVector path k) := by
      funext k
      by_cases hk : k = e <;> simp [pathVector, hk, hn]
    rw [heq, net_add, net_single, ih hr, he]
    ring

private theorem balance_unit {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ)
    (h : unitFlow g f) : balance g f 1 := by
  intro v
  have he := h.2 v
  change net g f v = _ at he
  rw [he, one_mul]
  by_cases hs : v = g.starts
  · subst v
    simp [mark, Ne.symm g.different]
  · by_cases ht : v = g.ends
    · subst v
      simp [mark, hs, g.different]
    · simp [mark, hs, ht, Ne.symm hs, Ne.symm ht]

private theorem path_unitFlow {n m : ℕ} (g : Trellis n m) (path : List (Fin m))
    (hp : g.pathFrom g.starts path) : unitFlow g (pathVector path) := by
  constructor
  · intro e
    unfold pathVector
    split <;> norm_num
  · intro v
    change net g (pathVector path) v = _
    rw [path_net g hp]
    by_cases hs : v = g.starts
    · subst v
      simp [mark, Ne.symm g.different]
    · by_cases ht : v = g.ends
      · subst v
        simp [mark, g.different, Ne.symm g.different]
      · simp [mark, hs, ht, Ne.symm hs, Ne.symm ht]

private theorem positivePath {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ) (mass : ℚ)
    (hf : ∀ e, 0 ≤ f e) (hb : balance g f mass) (hm : 0 < mass)
    (v : Fin n) (hv : v = g.starts ∨ 0 < incoming g f v) :
    ∃ path, g.pathFrom v path ∧ ∀ e ∈ path, 0 < f e := by
  by_cases hEnd : v = g.ends
  · exact ⟨[], hEnd, by simp⟩
  have hin : 0 ≤ incoming g f v := sum_nonneg (fun e _ => by
    split <;> simp [hf])
  have hout : 0 < outgoing g f v := by
    have h := hb v
    unfold net at h
    by_cases hStart : v = g.starts
    · simp [mark, hStart, Ne.symm g.different] at h
      rw [hStart] at hin ⊢
      linarith
    · have hv' := hv.resolve_left hStart
      simp [mark, Ne.symm hEnd, Ne.symm hStart] at h
      linarith
  have hex : ∃ e : Fin m, g.tail e = v ∧ 0 < f e := by
    by_contra! hnone
    have hle : outgoing g f v ≤ 0 := by
      apply sum_nonpos
      intro e _
      by_cases he : g.tail e = v
      · simpa only [he, ite_true] using hnone e he
      · simp [he]
    exact hout.not_ge hle
  obtain ⟨e, he⟩ := hex
  have hn : 0 < incoming g f (g.head e) := by
    refine sum_pos' (fun j _ => ?_) ⟨e, mem_univ e, by simpa using he.2⟩
    split <;> simp [hf]
  obtain ⟨path, hp, hpos⟩ := positivePath g f mass hf hb hm (g.head e) (Or.inr hn)
  exact ⟨e :: path, ⟨he.1, hp⟩, by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact he.2
    · exact hpos a ha⟩
termination_by n - v.val
decreasing_by
  have h := g.topological e
  rw [he.1] at h
  omega

private def flowSupport {m : ℕ} (f : Fin m → ℚ) : Finset (Fin m) :=
  univ.filter (fun e => 0 < f e)

private theorem mass_positive_of_support {n m : ℕ} (g : Trellis n m)
    (hse : g.starts < g.ends) (f : Fin m → ℚ) (mass : ℚ)
    (hn : ∀ e, 0 ≤ f e) (hb : balance g f mass) (hs : (flowSupport f).Nonempty) : 0 < mass := by
  obtain ⟨e, he, hmin⟩ := exists_min_image (flowSupport f) g.tail hs
  let v := g.tail e
  have hzero (a : Fin m) (ha : g.tail a < v) : f a = 0 := by
    apply le_antisymm _ (hn a)
    exact le_of_not_gt (fun h => ha.not_ge (hmin a (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hin : incoming g f v = 0 := by
    apply sum_eq_zero
    intro a _
    split
    · rename_i he
      exact hzero a (by simpa [he] using g.topological a)
    · rfl
  have hout : 0 < outgoing g f v := by
    refine sum_pos' (fun a _ => ?_) ⟨e, mem_univ e, by simpa [v] using (mem_filter.mp he).2⟩
    split <;> simp [hn]
  have h := hb v
  unfold net at h
  rw [hin, sub_zero] at h
  by_cases hStart : v = g.starts
  · simp [mark, hStart, Ne.symm g.different] at h
    rw [hStart] at hout
    linarith
  · have hEnd : v = g.ends := by
      by_contra hne
      simp [mark, Ne.symm hStart, Ne.symm hne] at h
      linarith
    have hsout : outgoing g f g.starts = 0 := by
      apply sum_eq_zero
      intro a _
      split
      · rename_i ha
        exact hzero a (by simpa [ha, hEnd] using hse)
      · rfl
    have hsin : incoming g f g.starts = 0 := by
      apply sum_eq_zero
      intro a _
      split
      · rename_i ha
        exact hzero a ((by simpa [ha] using g.topological a : g.tail a < g.starts).trans
          (by simpa [hEnd] using hse))
      · rfl
    have hh := hb g.starts
    simp [net, mark, hsout, hsin, Ne.symm g.different] at hh
    simp [mark, hEnd, g.different, ← hh] at h
    rw [hEnd] at hout
    linarith

private theorem decompose {n m : ℕ} (g : Trellis n m) (hse : g.starts < g.ends)
    (f : Fin m → ℚ) (mass : ℚ) (hn : ∀ e, 0 ≤ f e) (hb : balance g f mass) :
    ∃ paths : List (List (Fin m) × ℚ),
      (∀ p ∈ paths, g.pathFrom g.starts p.1 ∧ 0 ≤ p.2) ∧
      (paths.map Prod.snd).sum = mass ∧
      ∀ e, (paths.map fun p => p.2 * pathVector p.1 e).sum = f e := by
  classical
  by_cases hs : (flowSupport f).Nonempty
  · have hpos := mass_positive_of_support g hse f mass hn hb hs
    obtain ⟨path, hpath, hweights⟩ := positivePath g f mass hn hb hpos g.starts (Or.inl rfl)
    have hnpath : path.toFinset.Nonempty := by
      cases path with
      | nil => exact (g.different hpath).elim
      | cons a p => exact ⟨a, List.mem_toFinset.mpr (List.mem_cons_self)⟩
    obtain ⟨e, he, hmin⟩ := exists_min_image path.toFinset f hnpath
    let d := f e
    have hp : 0 < d := hweights e (List.mem_toFinset.mp he)
    let f' (a : Fin m) := f a - d * pathVector path a
    have hn' (a : Fin m) : 0 ≤ f' a := by
      by_cases ha : a ∈ path
      · have hle := hmin a (List.mem_toFinset.mpr ha)
        simpa [f', pathVector, ha, d] using sub_nonneg.mpr hle
      · simpa [f', pathVector, ha] using hn a
    have hb' : balance g f' (mass-d) := by
      intro v
      change net g (fun a => f a - d * pathVector path a) v = _
      rw [net_sub_scaled, hb v, path_net g hpath]
      ring
    have hcard : (flowSupport f').card < (flowSupport f).card := by
      have hsub : flowSupport f' ⊆ flowSupport f := by
        intro a ha
        have ha' := (mem_filter.mp ha).2
        have hnonneg : 0 ≤ pathVector path a := (path_unitFlow g path hpath).1 a
        exact mem_filter.mpr ⟨mem_univ _, ha'.trans_le (sub_le_self _ (mul_nonneg hp.le hnonneg))⟩
      have hnot : e ∉ flowSupport f' := by
        simp [flowSupport, f', pathVector, d, List.mem_toFinset.mp he]
      have hmem : e ∈ flowSupport f := mem_filter.mpr ⟨mem_univ _, hp⟩
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (heq ▸ hmem)⟩)
    obtain ⟨ps, hps, hm, hf⟩ := decompose g hse f' (mass-d) hn' hb'
    refine ⟨(path,d) :: ps, ?_, ?_, ?_⟩
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | h
      · exact ⟨hpath, hp.le⟩
      · exact hps p h
    · simp only [List.map_cons, List.sum_cons, hm]
      ring
    · intro a
      simp only [List.map_cons, List.sum_cons, hf, f']
      ring
  · have hz : ∀ e, f e = 0 := by
      intro e
      apply le_antisymm _ (hn e)
      exact le_of_not_gt (fun he => hs ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
    have hm := hb g.starts
    simp [net, outgoing, incoming, hz, mark, Ne.symm g.different] at hm
    exact ⟨[], by simp, hm, fun e => by simpa using (hz e).symm⟩
termination_by (flowSupport f).card
decreasing_by exact hcard

theorem path_decomposition {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ)
    (hf : unitFlow g f) :
    ∃ paths : List (List (Fin m) × ℚ),
      (∀ p ∈ paths, g.pathFrom g.starts p.1 ∧ 0 ≤ p.2) ∧
      (paths.map Prod.snd).sum = 1 ∧
      ∀ e, (paths.map fun p => p.2 * pathVector p.1 e).sum = f e := by
  have hb := balance_unit g f hf
  obtain ⟨p, hp, _⟩ := positivePath g f 1 hf.1 hb (by norm_num) g.starts (Or.inl rfl)
  have hse : g.starts < g.ends := by
    have hle := path_vertex_le g hp
    exact lt_of_le_of_ne hle g.different
  exact decompose g hse f 1 hf.1 hb

private theorem path_cost {m : ℕ} (c : Fin m → ℚ) (path : List (Fin m)) :
    flowCost c (pathVector path) = ∑ e ∈ path.toFinset, c e := by
  simp only [flowCost, pathVector, mul_ite, mul_one, mul_zero, ← List.mem_toFinset]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem weighted_flow_cost {m : ℕ} (c : Fin m → ℚ) (paths : List (List (Fin m) × ℚ)) :
    (∑ e, c e * (paths.map fun p => p.2 * pathVector p.1 e).sum) =
      (paths.map fun p => p.2 * flowCost c (pathVector p.1)).sum := by
  induction paths with
  | nil => simp
  | cons p path ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih, flowCost, mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    ring

private theorem weighted_cost_bound {m : ℕ} (c : Fin m → ℚ) (a : ℚ)
    (paths : List (List (Fin m) × ℚ))
    (h : ∀ p ∈ paths, 0 ≤ p.2 ∧ a ≤ flowCost c (pathVector p.1)) :
    (paths.map Prod.snd).sum * a ≤
      (paths.map fun p => p.2 * flowCost c (pathVector p.1)).sum := by
  induction paths with
  | nil => simp
  | cons p path ih =>
    have hp := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2 hp.1)
      (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem integral_optimum {n m : ℕ} (g : Trellis n m) (cost : Fin m → ℚ)
    (feasible : ∃ f, unitFlow g f) :
    ∃ path, g.pathFrom g.starts path ∧ unitFlow g (pathVector path) ∧
      ∀ f, unitFlow g f → flowCost cost (pathVector path) ≤ flowCost cost f := by
  classical
  let sets := (univ : Finset (Finset (Fin m))).filter fun u =>
    ∃ path, g.pathFrom g.starts path ∧ path.toFinset = u
  let weight (u : Finset (Fin m)) := ∑ e ∈ u, cost e
  have hmem (p : List (Fin m)) (hp : g.pathFrom g.starts p) : p.toFinset ∈ sets :=
    mem_filter.mpr ⟨mem_univ _, p, hp, rfl⟩
  have hne : sets.Nonempty := by
    obtain ⟨f, hf⟩ := feasible
    obtain ⟨p, hp, _⟩ := positivePath g f 1 hf.1 (balance_unit g f hf) (by norm_num) g.starts (Or.inl rfl)
    exact ⟨_, hmem p hp⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image sets weight hne
  obtain ⟨p, hp, he⟩ := (mem_filter.mp hS).2
  refine ⟨p, hp, path_unitFlow g p hp, fun f hf => ?_⟩
  obtain ⟨paths, hpaths, hm, hs⟩ := path_decomposition g f hf
  have hl (item : List (Fin m) × ℚ) (hi : item ∈ paths) :
      0 ≤ item.2 ∧ flowCost cost (pathVector p) ≤ flowCost cost (pathVector item.1) := by
    refine ⟨(hpaths item hi).2, ?_⟩
    simpa only [path_cost, he] using hmin item.1.toFinset (hmem item.1 (hpaths item hi).1)
  have hbound := weighted_cost_bound cost (flowCost cost (pathVector p)) paths hl
  rw [hm, one_mul, ← weighted_flow_cost] at hbound
  simpa only [hs, flowCost] using hbound

theorem rank_one_pivot {S T : Type} (K : S → T → ℚ) (s0 : S) (t0 : T)
    (hp : 0 < K s0 t0) (hn : ∀ s t, 0 ≤ K s t) :
    (∃ f : S → ℚ, ∃ g : T → ℚ, (∀ s, 0 ≤ f s) ∧ (∀ t, 0 ≤ g t) ∧
      ∀ s t, K s t = f s * g t) ↔
    (∀ s t, K s t * K s0 t0 = K s t0 * K s0 t) := by
  constructor
  · rintro ⟨f, g, _, _, he⟩ s t
    simp only [he]
    ring
  · intro he
    refine ⟨fun s => K s t0, fun t => K s0 t / K s0 t0,
      fun s => hn s t0, fun t => div_nonneg (hn s0 t) hp.le, fun s t => ?_⟩
    rw [← mul_div_assoc, ← he s t]
    exact (mul_div_cancel_right₀ _ hp.ne').symm

theorem independent_cut_objectives {S T : Type} (left : Finset S) (right : Finset T)
    (f : S → ℚ) (g : T → ℚ) (s0 : S) (t0 : T)
    (hs : s0 ∈ left) (_ht : t0 ∈ right)
    (hf : ∀ s ∈ left, 0 ≤ f s ∧ f s ≤ f s0)
    (hg : ∀ t ∈ right, 0 ≤ g t ∧ g t ≤ g t0) :
    (∀ s ∈ left, ∀ t ∈ right, f s * g t ≤ f s0 * g t0) ∧
    (∑ s ∈ left, ∑ t ∈ right, f s * g t) =
      (∑ s ∈ left, f s) * (∑ t ∈ right, g t) := by
  constructor
  · intro s hsl t htr
    exact mul_le_mul (hf s hsl).2 (hg t htr).2 (hg t htr).1 (hf s0 hs).1
  · simp only [← mul_sum, ← sum_mul]

theorem independent_cut_posterior {S T : Type} (left : Finset S) (right : Finset T)
    (f : S → ℚ) (g : T → ℚ)
    (hf : 0 < ∑ s ∈ left, f s) (hg : 0 < ∑ t ∈ right, g t) :
    ∀ s ∈ left, ∀ t ∈ right,
      f s * g t / (∑ x ∈ left, ∑ y ∈ right, f x * g y) =
        (f s / (∑ x ∈ left, f x)) * (g t / (∑ y ∈ right, g y)) := by
  intro s _ t _
  simp only [← mul_sum, ← sum_mul]
  field_simp

end IndelLikelihoodFlowChallenge
