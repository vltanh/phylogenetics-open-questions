module
public import ParentCounts.Defs

/-! The degree bound and the fractional-cover inequality for surviving prefixes. -/

public noncomputable section
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

theorem prefix_degree {m : ℕ} (k : Side) (ys : Fin m → Side) (rs : Fin m → Finset Hierarchy)
    (w : Fin m → ℝ) (h : Fin m → ℕ) (f : k → ℕ)
    (hc : cover k ys w) (hp : permittedPrefix ys rs f)
    (hr : ∀ i, ∀ c ∈ rs i, c.card ≤ h i) :
    (((Finset.univ.image f).card : ℕ) : ℝ) ≤ ∑ i : Fin m, (h i : ℝ) * w i := by
  classical
  let colours := Finset.univ.image f
  have representative (j : colours) : ∃ t : k, f t = j.val := by
    rcases Finset.mem_image.mp j.property with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  choose pick hpick using representative
  have eachScope (i : Fin m) :
      ((Finset.univ.filter fun j : colours => (pick j).val ∈ ys i).card : ℝ) ≤ (h i : ℝ) := by
    let seen := Finset.univ.filter fun j : colours => (pick j).val ∈ ys i
    obtain ⟨parts, hparts, hpattern⟩ := hp i
    let taxon (j : seen) : (k ∩ ys i : Side) :=
      ⟨(pick j.val).val, Finset.mem_inter.mpr
        ⟨(pick j.val).property, (Finset.mem_filter.mp j.property).2⟩⟩
    have existsPart (j : seen) : ∃ p : parts, (taxon j).val ∈ p.val := by
      obtain ⟨p, hp, hm, _⟩ := (hpattern (taxon j) (taxon j)).mp rfl
      exact ⟨⟨p, hp⟩, hm⟩
    choose part hpart using existsPart
    have inj : Function.Injective part := by
      intro a b he
      have hsame := (hpattern (taxon a) (taxon b)).mpr
        ⟨(part a).val, (part a).property, hpart a, by rw [he]; exact hpart b⟩
      apply Subtype.ext
      apply Subtype.ext
      change f (pick a.val) = f (pick b.val) at hsame
      simpa only [hpick] using hsame
    have hcard : seen.card ≤ parts.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective part inj
    exact_mod_cast hcard.trans (hr i parts hparts)
  calc
    (colours.card : ℝ) = ∑ _j : colours, (1 : ℝ) := by simp
    _ ≤ ∑ j : colours, ∑ i : Fin m, if (pick j).val ∈ ys i then w i else 0 :=
      Finset.sum_le_sum fun j _ => hc.2 _ (pick j).property
    _ = ∑ i : Fin m, ∑ j : colours, if (pick j).val ∈ ys i then w i else 0 := Finset.sum_comm
    _ ≤ ∑ i : Fin m, (h i : ℝ) * w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (eachScope i) (hc.1 i)

private theorem weighted_slice_bound {ι κ : Type*} (scopes : Finset ι) (values : Finset κ)
    (w : ι → ℝ) (counts : ι → κ → ℝ) (hw : ∀ i ∈ scopes, 0 ≤ w i)
    (hcover : 1 ≤ ∑ i ∈ scopes, w i) (hv : values.Nonempty)
    (hpos : ∀ i ∈ scopes, ∀ j ∈ values, 0 < counts i j) :
    ∑ j ∈ values, ∏ i ∈ scopes, counts i j ^ w i ≤
      ∏ i ∈ scopes, (∑ j ∈ values, counts i j) ^ w i := by
  let W := ∑ i ∈ scopes, w i
  let weights := fun i => w i / W
  let totals := fun i => ∑ j ∈ values, counts i j
  let probabilities := fun i j => counts i j / totals i
  let total := ∏ i ∈ scopes, totals i ^ w i
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one hcover
  have hweights : ∑ i ∈ scopes, weights i = 1 := by
    simp only [weights, ← Finset.sum_div]
    exact div_self hW.ne'
  have htotal (i : ι) (hi : i ∈ scopes) : 0 < totals i :=
    Finset.sum_pos (hpos i hi) hv
  have hprob (i : ι) (hi : i ∈ scopes) (j : κ) (hj : j ∈ values) : 0 < probabilities i j :=
    div_pos (hpos i hi j hj) (htotal i hi)
  have prob_sum (i : ι) (hi : i ∈ scopes) : ∑ j ∈ values, probabilities i j = 1 := by
    simp only [probabilities, ← Finset.sum_div]
    exact div_self (htotal i hi).ne'
  have prob_le (i : ι) (hi : i ∈ scopes) (j : κ) (hj : j ∈ values) : probabilities i j ≤ 1 := by
    rw [← prob_sum i hi]
    exact Finset.single_le_sum (fun k hk => (hprob i hi k hk).le) hj
  have row (j : κ) (hj : j ∈ values) :
      ∏ i ∈ scopes, probabilities i j ^ w i ≤ ∑ i ∈ scopes, weights i * probabilities i j := by
    refine le_trans (Finset.prod_le_prod₀ (fun i hi => Real.rpow_nonneg (hprob i hi j hj).le _)
      (fun i hi => Real.rpow_le_rpow_of_exponent_ge (hprob i hi j hj) (prob_le i hi j hj)
        (div_le_self (hw i hi) hcover))) ?_
    exact Real.geom_mean_le_arith_mean_weighted scopes weights (probabilities · j)
      (fun i hi => div_nonneg (hw i hi) hW.le) hweights (fun i hi => (hprob i hi j hj).le)
  have probability_bound : ∑ j ∈ values, ∏ i ∈ scopes, probabilities i j ^ w i ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ values, ∑ i ∈ scopes, weights i * probabilities i j :=
        Finset.sum_le_sum row
      _ = 1 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        calc
          _ = ∑ i ∈ scopes, weights i := Finset.sum_congr rfl (fun i hi => by rw [prob_sum i hi, mul_one])
          _ = 1 := hweights
  have rearrange : ∑ j ∈ values, ∏ i ∈ scopes, counts i j ^ w i =
      total * (∑ j ∈ values, ∏ i ∈ scopes, probabilities i j ^ w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [total]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Real.mul_rpow (htotal i hi).le (hprob i hi j hj).le]
    congr 1
    dsimp [probabilities]
    field_simp [(htotal i hi).ne']
  rw [rearrange]
  have hn : 0 ≤ total :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (htotal i hi).le _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left probability_bound hn

private theorem trace_card_bound (k y : Side) (rows : Finset Hierarchy) (h d : ℕ)
    (data : Finset (k → ℕ)) (hd : 0 < d) (hr : ∀ c ∈ rows, c.card ≤ h)
    (hp : ∀ f ∈ data, (∃ c ∈ rows, ∀ a b : (k ∩ y : Side),
      trace y f a = trace y f b ↔ ∃ part ∈ c, a.val ∈ part ∧ b.val ∈ part) ∧
      ∀ t, f t < d) :
    (data.image (trace y)).card ≤ rows.card * d^h := by
  classical
  let codes := rows.attach.sigma fun c => (Finset.univ : Finset (c.val → Fin d))
  let decode (code : Σ c : rows, c.val → Fin d) (t : (k ∩ y : Side)) : ℕ :=
    if ht : ∃ p : code.1.val, t.val ∈ p.val
      then (code.2 (Classical.choose ht)).val else 0
  have encode : data.image (trace y) ⊆ codes.image decode := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨c, hc, hfit⟩, hbound⟩ := hp g hg
    have in_range (t : (k ∩ y : Side)) : trace y g t < d := hbound _
    let colours (p : c) : Fin d :=
      if ht : ∃ t : (k ∩ y : Side), t.val ∈ p.val
        then ⟨trace y g (Classical.choose ht), in_range _⟩ else ⟨0, hd⟩
    refine Finset.mem_image.mpr ⟨⟨⟨c, hc⟩, colours⟩, by simp [codes], ?_⟩
    funext t
    have hit : ∃ p : c, t.val ∈ p.val := by
      obtain ⟨p, hp, htp, _⟩ := (hfit t t).mp rfl
      exact ⟨⟨p, hp⟩, htp⟩
    unfold decode
    split
    · rename_i ht
      change (colours (Classical.choose ht)).val = trace y g t
      unfold colours
      split
      · rename_i ht'
        exact (hfit (Classical.choose ht') t).mpr
          ⟨(Classical.choose ht).val, (Classical.choose ht).property,
            Classical.choose_spec ht', Classical.choose_spec ht⟩
      · rename_i hnone
        exact False.elim (hnone ⟨t, Classical.choose_spec ht⟩)
    · rename_i hnone
      exact False.elim (hnone hit)
  apply le_trans (Finset.card_le_card encode)
  apply le_trans Finset.card_image_le
  simp only [codes, Finset.card_sigma, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  calc
    (∑ c ∈ rows.attach, d ^ c.val.card) ≤ ∑ _c ∈ rows.attach, d ^ h :=
      Finset.sum_le_sum fun c _ => Nat.pow_le_pow_right hd (hr c c.property)
    _ = rows.card * d ^ h := by simp

private theorem fractional_cover_count {m : ℕ} (k : Side) (ys : Fin m → Side) (w : Fin m → ℝ)
    (hc : cover k ys w) (active : Finset k) (data : Finset (k → ℕ)) (hd : data.Nonempty)
    (fixed : ∀ f ∈ data, ∀ g ∈ data, ∀ t : k, t ∉ active → f t = g t) :
    (data.card : ℝ) ≤ ∏ i : Fin m, ((data.image (trace (ys i))).card : ℝ) ^ w i := by
  classical
  induction active using Finset.induction_on generalizing data with
  | empty =>
    have hc₁ : data.card ≤ 1 := Finset.card_le_one.mpr fun f hf g hg =>
      funext fun t => fixed f hf g hg t (by simp)
    have right₁ : (1 : ℝ) ≤ ∏ i : Fin m, ((data.image (trace (ys i))).card : ℝ) ^ w i := by
      apply Finset.one_le_prod₀
      intro i _
      exact Real.one_le_rpow (by exact_mod_cast (hd.image (trace (ys i))).card_pos) (hc.1 i)
    exact (by exact_mod_cast hc₁ : (data.card : ℝ) ≤ 1).trans right₁
  | @insert t active ht ih =>
    let values := data.image fun f => f t
    let slice := fun (v : ℕ) => data.filter fun f => f t = v
    let scopes := Finset.univ.filter fun i : Fin m => t.val ∈ ys i
    let others := Finset.univ.filter fun i : Fin m => t.val ∉ ys i
    let out := ∏ i ∈ others, ((data.image (trace (ys i))).card : ℝ) ^ w i
    let counts := fun i v => ((slice v).image (trace (ys i))).card
    have values_nonempty : values.Nonempty := hd.image _
    have slice_nonempty (v : ℕ) (hv : v ∈ values) : (slice v).Nonempty := by
      obtain ⟨f, hf, hv⟩ := Finset.mem_image.mp hv
      exact ⟨f, Finset.mem_filter.mpr ⟨hf, hv⟩⟩
    have slices (v : ℕ) (hv : v ∈ values) :
        ((slice v).card : ℝ) ≤ out * ∏ i ∈ scopes, (counts i v : ℝ) ^ w i := by
      have hsub : slice v ⊆ data := Finset.filter_subset _ _
      have base := ih (slice v) (slice_nonempty v hv) (by
        intro f hf g hg u hu
        by_cases he : u = t
        · subst u
          exact (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm
        · exact fixed f (hsub hf) g (hsub hg) u (by simp [he, hu]))
      have expand : (∏ i : Fin m, (counts i v : ℝ) ^ w i) =
          (∏ i ∈ others, (counts i v : ℝ) ^ w i) * (∏ i ∈ scopes, (counts i v : ℝ) ^ w i) :=
        (Finset.prod_filter_not_mul_prod_filter Finset.univ _ _).symm
      change ((slice v).card : ℝ) ≤ ∏ i : Fin m, (counts i v : ℝ) ^ w i at base
      rw [expand] at base
      apply base.trans
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
      apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (by positivity) _)
      intro i _
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image (f := trace (ys i)) hsub)) (hc.1 i)
    have covered : 1 ≤ ∑ i ∈ scopes, w i := by
      simpa only [scopes, Finset.sum_filter] using hc.2 t.val t.property
    have disjoint_count (i : Fin m) (hi : i ∈ scopes) :
        (∑ v ∈ values, (counts i v : ℝ)) = ((data.image (trace (ys i))).card : ℝ) := by
      let u : (k ∩ ys i : Side) := ⟨t.val, Finset.mem_inter.mpr ⟨t.property, (Finset.mem_filter.mp hi).2⟩⟩
      have eval (f : k → ℕ) : trace (ys i) f u = f t := rfl
      have fibre (v : ℕ) :
          (slice v).image (trace (ys i)) =
            (data.image (trace (ys i))).filter fun f => f u = v := by
        ext F
        constructor
        · intro hF
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
          obtain ⟨hf₀, hf₁⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf₀, (eval f).trans hf₁⟩
        · intro hF
          obtain ⟨hF₀, hF₁⟩ := Finset.mem_filter.mp hF
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF₀
          exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, (eval f).symm.trans hF₁⟩, rfl⟩
      have all_values (f : (k ∩ ys i : Side) → ℕ) (hf : f ∈ data.image (trace (ys i))) :
          f u ∈ values := by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_image.mpr ⟨g, hg, (eval g).symm⟩
      simp only [counts, fibre, ← Nat.cast_sum]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise all_values).symm
    have hp : ∀ i ∈ scopes, ∀ v ∈ values, (0 : ℝ) < counts i v := by
      intro i _ v hv
      exact_mod_cast ((slice_nonempty v hv).image (trace (ys i))).card_pos
    have part := weighted_slice_bound scopes values w (fun i v => (counts i v : ℝ))
      (fun i _ => hc.1 i) covered values_nonempty hp
    have full_card : (data.card : ℝ) = ∑ v ∈ values, ((slice v).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (fun f => f t) data
    calc
      _ = ∑ v ∈ values, ((slice v).card : ℝ) := full_card
      _ ≤ ∑ v ∈ values, out * ∏ i ∈ scopes, (counts i v : ℝ) ^ w i := Finset.sum_le_sum slices
      _ = out * (∑ v ∈ values, ∏ i ∈ scopes, (counts i v : ℝ) ^ w i) := (Finset.mul_sum ..).symm
      _ ≤ out * ∏ i ∈ scopes, (∑ v ∈ values, (counts i v : ℝ)) ^ w i :=
        mul_le_mul_of_nonneg_left part (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
      _ = ∏ i : Fin m, ((data.image (trace (ys i))).card : ℝ) ^ w i := by
        have hsum : (∏ i ∈ scopes, (∑ v ∈ values, (counts i v : ℝ)) ^ w i) =
            ∏ i ∈ scopes, ((data.image (trace (ys i))).card : ℝ) ^ w i := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [disjoint_count i hi]
        rw [hsum]
        exact Finset.prod_filter_not_mul_prod_filter _ _ _

theorem prefix_count_bound {m : ℕ} (k : Side) (ys : Fin m → Side) (rs : Fin m → Finset Hierarchy)
    (w : Fin m → ℝ) (h : Fin m → ℕ) (d : ℕ) (p : Finset (k → ℕ))
    (hc : cover k ys w) (hd : 0 < d)
    (hr : ∀ i, ∀ c ∈ rs i, c.card ≤ h i)
    (hp : ∀ f ∈ p, permittedPrefix ys rs f ∧ canonical f ∧ ∀ t, f t < d) :
    (p.card : ℝ) ≤ ∏ i : Fin m, ((rs i).card * (d:ℝ) ^ h i) ^ w i := by
  classical
  by_cases hn : p.Nonempty
  · calc
      _ ≤ ∏ i : Fin m, ((p.image (trace (ys i))).card : ℝ) ^ w i :=
        fractional_cover_count k ys w hc Finset.univ p hn (by simp)
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (by positivity) _)
        intro i _
        apply Real.rpow_le_rpow (by positivity) _ (hc.1 i)
        exact_mod_cast trace_card_bound k (ys i) (rs i) (h i) d p hd (hr i)
          (fun f hf => ⟨(hp f hf).1 i, (hp f hf).2.2⟩)
  · have he : p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _

end ParentCounts
