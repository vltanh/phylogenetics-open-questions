module
public import TraceDistortion.Bounds

/-! Threshold implications and equality of cut cost and displacement on valid cuts. -/
@[expose] public noncomputable section
namespace TraceDistortion
open Finset

variable {n r m : ℕ}

private theorem below_gap (S : Finset ℕ) (a b : ℕ) :
    gap (numBelow S a) (numBelow S b) ≤ gap a b := by
  have step (x y : ℕ) (h : x ≤ y) : numBelow S y ≤ numBelow S x + (y-x) := by
    have sub : S.filter (· < y) ⊆ S.filter (· < x) ∪ Ico x y := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      rcases lt_or_ge z x with g|g
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,g⟩)
      exact mem_union_right _ (mem_Ico.mpr ⟨g,he⟩)
    simpa only [numBelow,Nat.card_Ico] using (card_le_card sub).trans (card_union_le _ _)
  have mono (x y : ℕ) (h : x ≤ y) : numBelow S x ≤ numBelow S y :=
    card_le_card (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩)
  unfold gap
  rcases le_total a b with h|h
  · have := step a b h; have := mono a b h; omega
  have := step b a h; have := mono b a h; omega

private theorem compact_labels (I : Instance n r m) (t : Labels n) (ht : Ordered I t) :
    ∃ u, Ordered I u ∧ (∀ v, u v < n) ∧ distortion I u ≤ distortion I t ∧ score I u = score I t := by
  let S := univ.image t
  have mem (i) : t i ∈ S := mem_image_of_mem t (mem_univ i)
  have cap : S.card ≤ n := by simpa using (card_image_le (f:=t) (s:=univ))
  refine ⟨fun i => numBelow S (t i),fun i j h l => below_strict (mem i) (ht i j h l),
    fun i => lt_of_lt_of_le (below_lt (mem i)) cap,?_,?_⟩
  · exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (below_gap S (t (I.left e)) (t (I.right e)))) (I.positive e).le
      )
  have inj (i j) : numBelow S (t i) = numBelow S (t j) ↔ t i = t j := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    rcases lt_trichotomy (t i) (t j) with g|g|g
    · exact False.elim ((below_strict (mem i) g).ne h)
    · exact g
    exact False.elim ((below_strict (mem j) g).ne h.symm)
  simp only [score,inj]

private def encode (t : Labels n) : Cut n := fun v h => decide (h.val ≤ t v)

private theorem side_enc (t : Labels n) (ht : ∀ v, t v < n) (v : Fin n) (h : ℕ) :
    side (encode t) v h = true ↔ h ≤ t v := by
  have := ht v
  unfold side encode
  split_ifs <;> simp <;> omega

private def soft (I : Instance n r m) (c : Cut n) : ℚ :=
  ∑ e, I.weight e * ∑ h ∈ range n,
    (if side c (I.left e) h = side c (I.right e) h then 0 else 1)

private theorem soft_eq (I : Instance n r m) (c : Cut n) (t : Labels n) (ht : ∀ v, t v < n)
    (hc : ∀ v h, side c v h = true ↔ h ≤ t v) : soft I c = distortion I t := by
  unfold soft distortion
  apply sum_congr rfl
  intro e _
  congr 1
  let a := t (I.left e)
  let b := t (I.right e)
  have hh : (range n).filter (fun h => ¬side c (I.left e) h = side c (I.right e) h) =
      Ioc (min a b) (max a b) := by
    ext h
    have := ht (I.left e)
    have := ht (I.right e)
    simp only [mem_filter,mem_range,mem_Ioc,min_lt_iff,le_max_iff,a,b]
    have hl := hc (I.left e) h
    have hr := hc (I.right e) h
    have eqv (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> simp
    rw [eqv,hl,hr]
    omega
  simp only [sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,mul_one,hh,Nat.card_Ioc]
  rfl

private def vert (c : Cut n) : ℚ :=
  ∑ v, ∑ h ∈ range n, violates (side c v (h+1)) (side c v h)

private def stepCost (I : Instance n r m) (c : Cut n) (u v : Fin n) : ℚ := by
  classical
  exact if consecutive I u v then
    ∑ h ∈ range n, violates (side c u h) (side c v (h+1)) else 0

private theorem decomp (I : Instance n r m) (c : Cut n) : cutCost I c =
    (1 + ((n-1:ℕ):ℚ)*total I)*(vert c + ∑ u, ∑ v, stepCost I c u v) + soft I c := by
  rfl

private theorem clean_arc (a b : Bool) : violates a b = 0 ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num [violates]

private theorem cost_enc (I : Instance n r m) (t : Labels n) (ho : Ordered I t)
    (ht : ∀ v, t v < n) : cutCost I (encode t) = distortion I t := by
  classical
  have h1 : vert (encode t) = 0 := by
    refine sum_eq_zero (fun i _ => sum_eq_zero (fun h _ => (clean_arc _ _).mpr ?_))
    simp only [side_enc t ht]
    omega
  have h2 (u v) : stepCost I (encode t) u v = 0 := by
    unfold stepCost
    split
    next g =>
      refine sum_eq_zero (fun h _ => (clean_arc _ _).mpr ?_)
      have := ho u v g.1 g.2.1
      simp only [side_enc t ht]
      omega
    rfl
  rw [decomp,h1,soft_eq I _ t ht (side_enc t ht)]
  simp [h2]

private theorem sum_gap {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ i, f i = 0 ∨ 1 ≤ f i) : ∑ i ∈ s, f i = 0 ∨ 1 ≤ ∑ i ∈ s, f i := by
  by_cases g : ∀ i ∈ s, f i = 0
  · exact Or.inl (sum_eq_zero g)
  push Not at g
  obtain ⟨i,hi,hf⟩ := g
  right
  exact ((h i).resolve_left hf).trans (single_le_sum (fun j _ => by rcases h j with e|e <;> linarith) hi)

private theorem arc_gap (a b : Bool) : violates a b = 0 ∨ 1 ≤ violates a b := by
  unfold violates
  split <;> simp

private theorem zeros {α : Type} {s : Finset α} {f : α → ℚ}
    (h : ∀ i, f i = 0 ∨ 1 ≤ f i) (hs : ∑ i ∈ s, f i = 0) :
    ∀ i ∈ s, f i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => by rcases h i with e|e <;> linarith)).mp hs

private theorem good_cut (I : Instance n r m) (c : Cut n)
    (hc : cutCost I c ≤ ((n-1:ℕ):ℚ)*total I) :
    (∀ v h, h < n → side c v (h+1) = true → side c v h = true) ∧
    (∀ u v, consecutive I u v → ∀ h, h < n → side c u h = true → side c v (h+1) = true) ∧
    cutCost I c = soft I c := by
  classical
  let V (v) := ∑ h ∈ range n, violates (side c v (h+1)) (side c v h)
  let S (u) := ∑ v, stepCost I c u v
  have gv (v) : V v = 0 ∨ 1 ≤ V v := sum_gap _ _ (fun _ => arc_gap _ _)
  have gs (u v) : stepCost I c u v = 0 ∨ 1 ≤ stepCost I c u v := by
    unfold stepCost
    split
    · exact sum_gap _ _ (fun _ => arc_gap _ _)
    exact Or.inl rfl
  have g (u) : S u = 0 ∨ 1 ≤ S u := sum_gap _ _ (gs u)
  have vs := sum_gap univ V gv
  have ss := sum_gap univ S g
  have hn : 0 ≤ soft I c := by
    exact sum_nonneg (fun e _ => mul_nonneg (I.positive e).le
      (sum_nonneg (fun _ _ => by split <;> norm_num)))
  have hw : 0 ≤ ((n-1:ℕ):ℚ)*total I :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun e _ => (I.positive e).le))
  rw [decomp] at hc ⊢
  change (1+_)*((∑ v, V v) + (∑ u, S u)) + soft I c ≤ _ at hc
  have hh : (∑ v, V v) + (∑ u, S u) < 1 := by
    by_contra! he
    nlinarith
  have hv : ∑ v, V v = 0 := by rcases vs with a|a <;> rcases ss with b|b <;> linarith
  have hs : ∑ u, S u = 0 := by rcases vs with a|a <;> rcases ss with b|b <;> linarith
  refine ⟨fun v h hh => ?_,fun u v huv h hh => ?_,?_⟩
  · exact (clean_arc _ _).mp (zeros (fun _ => arc_gap _ _) (zeros gv hv v (mem_univ _)) h (mem_range.mpr hh))
  · have z := zeros (gs u) (zeros g hs u (mem_univ _)) v (mem_univ _)
    simp only [stepCost,ite_eq_left huv] at z
    exact (clean_arc _ _).mp (zeros (fun _ => arc_gap _ _) z h (mem_range.mpr hh))
  change (1+_)*((∑ v, V v) + (∑ u, S u)) + soft I c = _
  rw [hv,hs]; ring

private theorem cut_decode (c : Cut n)
    (hv : ∀ v h, h < n → side c v (h+1) = true → side c v h = true) (v : Fin n) :
    cutLabel c v < n ∧ ∀ h, side c v h = true ↔ h ≤ cutLabel c v := by
  let S := (range n).filter (fun h => side c v h = true)
  have hn := v.isLt
  have hz : 0 ∈ S := by simp [S,side,show 0<n by omega]
  obtain ⟨k,hk,hm⟩ := exists_max_image S id ⟨_,hz⟩
  obtain ⟨hb,hh⟩ := mem_filter.mp hk
  have hn' := mem_range.mp hb
  have down : ∀ a b : ℕ, a ≤ b → b < n → side c v b = true → side c v a = true := by
    intro a b hab
    induction hab with
    | refl => exact fun _ h => h
    | @step b _ ih => exact fun h j => ih (by omega) (hv v b (by omega) j)
  have det (h) : side c v h = true ↔ h ≤ k := by
    refine ⟨fun hs => ?_,fun ha => down h k ha hn' hh⟩
    by_cases hlt : h < n
    · exact hm _ (mem_filter.mpr ⟨mem_range.mpr hlt,hs⟩)
    simp [side,hlt,show h ≠ 0 by omega] at hs
  have eq : cutLabel c v = k := by
    have h : (range n).filter (fun h => h ≠ 0 ∧ side c v h = true) = Ioc 0 k := by
      ext h
      simp only [mem_filter,mem_range,det,mem_Ioc]
      omega
    rw [cutLabel,h,Nat.card_Ioc,Nat.sub_zero]
  rw [eq]
  exact ⟨hn',det⟩

private theorem of_steps (I : Instance n r m) (u : Labels n)
    (h : ∀ x y, consecutive I x y → u x < u y) : Ordered I u := by
  suffices ∀ d : ℕ, ∀ x y, y.val - x.val = d → I.row x = I.row y → x < y → u x < u y from
    fun x y a b => this _ x y rfl a b
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x y eq r b
    by_cases z : ∃ w, I.row w = I.row x ∧ x < w ∧ w < y
    · obtain ⟨w,h1,h2,h3⟩ := z
      exact lt_trans (ih (w.val-x.val) (by omega) x w rfl h1.symm h2)
        (ih (y.val-w.val) (by omega) w y rfl (h1.trans r) h3)
    exact h x y ⟨r,b,z⟩

private theorem loss_cap (I : Instance n r m) (t : Labels n) (ht : ∀ v, t v < n) :
    distortion I t ≤ ((n-1:ℕ):ℚ) * (total I - score I t) := by
  unfold distortion total score
  rw [←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  exact gap_cap _ _ _ (Nat.le_pred_of_lt (ht _)) (Nat.le_pred_of_lt (ht _)) _ (I.positive e).le

theorem cut_optimum {n r m : ℕ} (I : Instance n r m) (hn : 2 ≤ n)
    (c : Cut n) (hc : ∀ z, cutCost I c ≤ cutCost I z) :
    Ordered I (cutLabel c) ∧ cutCost I c = distortion I (cutLabel c) ∧
    (∀ t, Ordered I t → distortion I (cutLabel c) ≤ distortion I t) ∧
    total I - distortion I (cutLabel c) ≤ score I (cutLabel c) ∧
    (∀ t, Ordered I t → score I t ≤ total I - distortion I (cutLabel c) / (n-1 : ℚ)) := by
  have cmp (t) (ho : Ordered I t) (ht : ∀ v, t v < n) : cutCost I c ≤ distortion I t :=
    (hc _).trans_eq (cost_enc I t ho ht)
  have idO : Ordered I Fin.val := fun _ _ _ h => h
  have hb : cutCost I c ≤ ((n-1:ℕ):ℚ) * total I := by
    apply le_trans ((cmp _ idO Fin.isLt).trans (loss_cap I Fin.val Fin.isLt))
    have hz : 0 ≤ score I Fin.val :=
      sum_nonneg (fun e _ => by split <;> first | exact (I.positive e).le | exact le_rfl)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hz) (Nat.cast_nonneg _)
  obtain ⟨hv,hs,hh⟩ := good_cut I c hb
  have hd := cut_decode c hv
  have ho : Ordered I (cutLabel c) := by
    apply of_steps
    intro u v huv
    have he := hs u v huv _ (hd u).1 ((hd u).2 _ |>.mpr le_rfl)
    exact (hd v).2 _ |>.mp he
  have heq := hh.trans (soft_eq I c _ (fun i => (hd i).1) (fun i => (hd i).2))
  refine ⟨ho,heq,?_,?_,?_⟩
  · intro t h
    obtain ⟨u,g,a,b,_⟩ := compact_labels I t h
    exact heq.ge.trans ((cmp u g a).trans b)
  · rw [sub_le_comm]
    unfold total score distortion
    rw [←sum_sub_distrib]
    exact sum_le_sum (fun e _ => missed_weight _ _ _ (I.positive e).le)
  intro t h
  obtain ⟨u,g,a,_,b⟩ := compact_labels I t h
  have hh : (1:ℚ) < n := by exact_mod_cast show 1 < n by omega
  rw [le_sub_comm,div_le_iff₀ (sub_pos.mpr hh),mul_comm,←b,← Nat.cast_one (R:=ℚ),
    ←Nat.cast_sub (show 1 ≤ n by omega)]
  exact heq.ge.trans ((cmp u g a).trans (loss_cap I u a))

end TraceDistortion
