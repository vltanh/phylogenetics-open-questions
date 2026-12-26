module

public import RobustPlacement.Defs
import all RobustPlacement.Defs

public noncomputable section

namespace RobustPlacement

variable {X : Type*} [MetricSpace X]

private theorem endpoint_radius (P : TreePaths X) (a b x : X) :
    max (dist x a) (dist x b) = dist x (P.midpoint a b) + dist a b / 2 := by
  have hpath := P.projected_on_path x a b
  have hleft := P.through_left x a b
  have hright := P.through_right x a b
  have hmid := P.through_midpoint x a b
  rw [P.midpoint_coordinate x a b] at hmid
  rw [dist_comm (P.project x a b) a] at hleft
  rcases le_total (dist a (P.project x a b)) (dist a b / 2) with hlo | hhi
  · rw [abs_of_nonpos (sub_nonpos.mpr hlo)] at hmid
    rw [max_eq_right (by linarith)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hhi)] at hmid
    rw [max_eq_left (by linarith)]
    linarith

/-- The farthest distance on the support is the radius about its diameter midpoint. -/
theorem diameter_midpoint (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (x : X) :
    IsGreatest (dist x '' S) (dist x (P.midpoint a b) + dist a b / 2) := by
  constructor
  · rw [← endpoint_radius P a b x]
    rcases le_total (dist x a) (dist x b) with hab | hba
    · exact ⟨b, h.2.1, (max_eq_right hab).symm⟩
    · exact ⟨a, h.1, (max_eq_left hba).symm⟩
  · rintro y ⟨z, hz, rfl⟩
    have hr : max (dist z a) (dist z b) ≤ dist a b :=
      max_le (h.2.2 z hz a h.1) (h.2.2 z hz b h.2.1)
    rw [endpoint_radius P a b z] at hr
    have hdist := dist_triangle x (P.midpoint a b) z
    rw [dist_comm (P.midpoint a b) z] at hdist
    linarith

private theorem moment_mono {Y : Type*} (p : Atoms Y) (f g : Y → ℝ)
    (hh : ∀ item ∈ p, 0 ≤ item.2 ∧ f item.1 ≤ g item.1) :
    moment p f ≤ moment p g := by
  induction p with
  | nil => exact le_rfl
  | cons a l ih =>
    have ha := hh a (List.mem_cons_self ..)
    exact add_le_add (mul_le_mul_of_nonneg_left ha.2 ha.1)
      (ih fun b hb => hh b (List.mem_cons_of_mem _ hb))

private theorem moment_const {Y : Type*} (p : Atoms Y) (x : ℝ) :
    moment p (fun _ => x) = mass p * x := by
  induction p with
  | nil => simp [moment, mass]
  | cons a l ih =>
    simp only [moment, mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul]

private theorem risk_dirac (x z : X) : risk [(z, 1)] x = dist x z := by
  simp [risk, moment]

private theorem unitOn_dirac {Y : Type*} {S : Set Y} {z : Y} (hz : z ∈ S) : UnitOn S [(z,1)] := by
  simp [UnitOn, mass, hz]

private theorem risk_le_upper {S : Set X} {p : Atoms X} (hp : UnitOn S p) (x : X)
    {u : ℝ} (hu : ∀ y ∈ S, dist x y ≤ u) : risk p x ≤ u := by
  calc
    _ ≤ moment p (fun _ => u) :=
      moment_mono p (dist x) (fun _ => u) (fun a ha => ⟨(hp.2 a ha).2, hu _ (hp.2 a ha).1⟩)
    _ = u := by rw [moment_const, hp.1, one_mul]

private theorem lower_le_risk {S : Set X} {p : Atoms X} (hp : UnitOn S p) (x : X)
    {l : ℝ} (hl : ∀ y ∈ S, l ≤ dist x y) : l ≤ risk p x := by
  calc
    _ = moment p (fun _ => l) := by rw [moment_const, hp.1, one_mul]
    _ ≤ risk p x :=
      moment_mono p (fun _ => l) (dist x) (fun a ha => ⟨(hp.2 a ha).2, hl _ (hp.2 a ha).1⟩)

private theorem greatest_risk_at {S : Set X} (observed : Atoms X) {tail : ℝ} (ht : 0 ≤ tail)
    (x : X) {u : ℝ} (h : IsGreatest (dist x '' S) u) :
    IsGreatest (risks observed tail S x) (risk observed x + tail * u) := by
  constructor
  · obtain ⟨z, hz, hd⟩ := h.1
    exact ⟨[(z, 1)], unitOn_dirac hz, by rw [risk_dirac, hd]⟩
  · rintro y ⟨p, hp, rfl⟩
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (risk_le_upper hp x (fun z hz => h.2 ⟨z, hz, rfl⟩)) ht)

/-- Point masses attain both extreme risks for finite atomic completions. -/
theorem sharp_risk_interval (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (observed : Atoms X) (tail : ℝ) (ht : 0 ≤ tail)
    (x near : X) (hn : near ∈ S) (hmin : ∀ y ∈ S, dist x near ≤ dist x y) :
    IsLeast (risks observed tail S x) (risk observed x + tail * dist x near) ∧
    IsGreatest (risks observed tail S x)
      (risk observed x + tail * (dist x (P.midpoint a b) + dist a b / 2)) := by
  refine ⟨⟨?_, ?_⟩, greatest_risk_at observed ht x (diameter_midpoint P S a b h x)⟩
  · exact ⟨[(near, 1)], unitOn_dirac hn, by rw [risk_dirac]⟩
  · rintro y ⟨p, hp, rfl⟩
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (lower_le_risk hp x hmin) ht)

private theorem upperRisk_formula (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (observed : Atoms X) (tail : ℝ) (ht : 0 ≤ tail) (x : X) :
    upperRisk observed tail S x = risk ((P.midpoint a b, tail) :: observed) x + tail * (dist a b / 2) := by
  rw [upperRisk, (greatest_risk_at observed ht x (diameter_midpoint P S a b h x)).csSup_eq]
  simp [risk, moment]
  ring

/-- The midpoint atom changes the worst-risk objective by one constant. -/
theorem minimax_is_weighted_median (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (observed : Atoms X) (tail : ℝ) (ht : 0 ≤ tail)
    (x : X) :
    (∀ y, upperRisk observed tail S x ≤ upperRisk observed tail S y) ↔
    weightedMedian ((P.midpoint a b, tail) :: observed) x := by
  simp only [upperRisk_formula P S a b h observed tail ht, weightedMedian, add_le_add_iff_right]

/-- The far-side mass passes one half precisely below the omitted-mass threshold. -/
theorem edge_sensitivity_threshold (tail q : ℝ) (hq : 1/2 < q) :
    1 / 2 < (1 - tail) * q ↔ tail < threshold q := by
  have hpos : 0 < 2*q := by linarith
  rw [threshold, lt_sub_iff_add_lt]
  constructor
  · intro h
    have ht : 1 / (2*q) < 1 - tail := (div_lt_iff₀ hpos).mpr (by linarith only [h])
    linarith
  · intro h
    have ht : 1 / (2*q) < 1 - tail := by linarith
    have hl := (div_lt_iff₀ hpos).mp ht
    linarith only [hl]

/-- With any maximizing cap allocation, its groupwise endpoint losses determine the capped risk. -/
theorem capped_risk_from_optimal_allocation {m : ℕ} (P : TreePaths X)
    (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ) (S : Fin m → Set X)
    (a b : Fin m → X) (hd : ∀ j, DiameterPair (S j) (a j) (b j)) (x : X) (v : ℝ)
    (h : IsGreatest {v | ∃ amount, capFeasible cap amount tail ∧
      v = ∑ j, amount j * max (dist x (a j)) (dist x (b j))} v) :
    cappedRisk observed tail cap S x = risk observed x + v := by
  classical
  let radius (j : Fin m) := max (dist x (a j)) (dist x (b j))
  have hD (j : Fin m) : IsGreatest (dist x '' S j) (radius j) := by
    simpa [radius, endpoint_radius P (a j) (b j) x] using
      diameter_midpoint P (S j) (a j) (b j) (hd j) x
  have hg : IsGreatest (cappedLosses observed tail cap S x) (risk observed x + v) := by
    constructor
    · obtain ⟨amount, ha, hv⟩ := h.1
      choose far hfar hdist using (fun j => (hD j).1)
      refine ⟨amount, ha, (fun j => [(far j, 1)]), (fun j => unitOn_dirac (hfar j)), ?_⟩
      congr 1
      rw [hv]
      apply Finset.sum_congr rfl
      intro j _
      rw [risk_dirac, hdist j]
    · rintro y ⟨amount, ha, laws, hl, rfl⟩
      have hsum : ∑ j, amount j * risk (laws j) x ≤ ∑ j, amount j * radius j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (risk_le_upper (hl j) x (fun z hz => (hD j).2 ⟨z, hz, rfl⟩)) (ha.1 j).1
      exact add_le_add (le_refl _) (hsum.trans (h.2 ⟨amount, ha, rfl⟩))
  exact hg.csSup_eq

open scoped BigOperators

private theorem fill_increment {I : Type*} (cap radius : I → ℝ)
    (order : List I) (r s t : ℝ) (hc : ∀ j ∈ order, 0 ≤ cap j)
    (hr : ∀ j ∈ order, radius j ≤ r)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ (order.map cap).sum) :
    fill t (order.map (fun j => (radius j, cap j))) -
      fill s (order.map (fun j => (radius j, cap j))) ≤ (t-s)*r := by
  induction order generalizing s t with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at ht
    have he : t = s := by linarith
    simp [he, fill]
  | cons j rest ih =>
    have hrj := hr j (List.mem_cons_self ..)
    have hmono : s - min s (cap j) ≤ t - min t (cap j) := by
      rcases le_total t (cap j) with h | h
      · rw [min_eq_left h, min_eq_left (hst.trans h), sub_self, sub_self]
      · rw [min_eq_right h]
        rcases le_total s (cap j) with h' | h'
        · rw [min_eq_left h']
          linarith
        · rw [min_eq_right h']
          linarith
    have hrest := ih (t := t - min t (cap j)) (s := s - min s (cap j))
      (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      (fun k hk => hr k (List.mem_cons_of_mem _ hk))
      (by simp) hmono (by
        simp only [List.map_cons, List.sum_cons] at ht
        rcases le_total t (cap j) with h | h
        · rw [min_eq_left h, sub_self]
          exact List.sum_nonneg (fun _ h => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
            exact hc k (List.mem_cons_of_mem _ hk))
        · rw [min_eq_right h]; linarith)
    have hgain : (min t (cap j)-min s (cap j)) * radius j ≤
        (min t (cap j)-min s (cap j)) * r :=
      mul_le_mul_of_nonneg_left hrj (sub_nonneg.mpr (min_le_min_right _ hst))
    simp only [List.map_cons, fill.eq_2]
    linarith only [hrest, hgain]

private theorem map_sum_mono {I : Type*} (f g : I → ℝ) (l : List I)
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem allocation_le_fill {I : Type*} (cap radius amount : I → ℝ) (order : List I)
    (hs : order.Pairwise (fun j k => radius k ≤ radius j))
    (ha : ∀ j ∈ order, 0 ≤ amount j ∧ amount j ≤ cap j) :
    (order.map fun j => amount j * radius j).sum ≤
      fill (order.map amount).sum (order.map (fun j => (radius j, cap j))) := by
  induction order with
  | nil => simp [fill]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.pairwise_cons.mp hs
    have ha' (k : I) (hk : k ∈ rest) := ha k (List.mem_cons_of_mem _ hk)
    have haja := ha j (List.mem_cons_self ..)
    let rem := (rest.map amount).sum
    let total := amount j + rem
    let take := min total (cap j)
    let restRows := rest.map (fun k => (radius k, cap k))
    have hrem : 0 ≤ rem := List.sum_nonneg (by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact (ha' k hk).1)
    have hcap : rem ≤ (rest.map cap).sum :=
      map_sum_mono amount cap rest (fun k hk => (ha' k hk).2)
    have htake : amount j ≤ take := le_min (by dsimp [total]; linarith) haja.2
    have hinc := fill_increment cap radius rest (radius j) (total-take) rem
      (fun k hk => (ha' k hk).1.trans (ha' k hk).2) hj
      (by dsimp [take]; simp) (by dsimp [total]; linarith) hcap
    have hpart := ih hrest ha'
    change amount j * radius j + (rest.map fun k => amount k * radius k).sum ≤
      take * radius j + fill (total-take) restRows
    change fill rem restRows - fill (total-take) restRows ≤ (rem-(total-take))*radius j at hinc
    change (rest.map fun k => amount k * radius k).sum ≤ fill rem restRows at hpart
    unfold total at hinc
    linarith only [hinc, hpart]

private theorem allocation_attains_fill {I : Type*} [DecidableEq I] (cap radius : I → ℝ)
    (order : List I) (hn : order.Nodup) (tail : ℝ)
    (hc : ∀ j ∈ order, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ (order.map cap).sum) :
    ∃ amount : I → ℝ, (∀ j ∈ order, 0 ≤ amount j ∧ amount j ≤ cap j) ∧
      (order.map amount).sum = tail ∧
      (order.map fun j => amount j * radius j).sum =
        fill tail (order.map (fun j => (radius j, cap j))) := by
  induction order generalizing tail with
  | nil =>
    have hy : tail = 0 := le_antisymm (by simpa using ht.2) ht.1
    exact ⟨fun _ => 0, by simp, by simp [hy], rfl⟩
  | cons j rest ih =>
    obtain ⟨hjr, hrn⟩ := List.nodup_cons.mp hn
    have hc' (k) (hk : k ∈ rest) := hc k (List.mem_cons_of_mem _ hk)
    let used := min tail (cap j)
    have hk : 0 ≤ tail-used ∧ tail-used ≤ (rest.map cap).sum := by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_total tail (cap j) with h | h
      · rw [show used = tail from min_eq_left h, sub_self]
        exact List.sum_nonneg (fun _ hk => by
          obtain ⟨k, hmem, rfl⟩ := List.mem_map.mp hk
          exact hc' k hmem)
      · rw [show used = cap j from min_eq_right h]
        have hh : tail ≤ cap j + (rest.map cap).sum := ht.2
        linarith
    obtain ⟨w, hw, hs, hv⟩ := ih hrn (tail-used) hc' hk
    let out (i : I) := if i = j then used else w i
    have hfirst : out j = used := ite_eq_left rfl
    have hsame (k : I) (hkr : k ∈ rest) : out k = w k := by
      change (if k = j then used else w k) = w k
      exact ite_eq_right (fun (he : k = j) => hjr (he ▸ hkr))
    have hout : rest.map out = rest.map w := List.map_congr_left hsame
    have hvalue : (rest.map fun k => out k * radius k) = rest.map (fun k => w k * radius k) :=
      List.map_congr_left fun k hk => congrArg (· * radius k) (hsame k hk)
    refine ⟨out, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with he | hkr
      · rw [he, hfirst]
        exact ⟨le_min ht.1 (hc j (List.mem_cons_self ..)), min_le_right tail (cap j)⟩
      · simpa only [hsame k hkr] using hw k hkr
    · rw [List.map_cons, List.sum_cons, hfirst, hout, hs]
      ring
    · simp only [List.map_cons, List.sum_cons, fill.eq_2]
      change out j * radius j + (rest.map fun k => out k * radius k).sum = _
      rw [hfirst, hvalue, hv]

private theorem sum_in_permutation_order {m : ℕ} (order : List (Fin m))
    (hp : order.Perm (List.ofFn id)) (f : Fin m → ℝ) :
    (order.map f).sum = ∑ j, f j := by
  rw [(hp.map f).sum_eq, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Filling the caps in nonincreasing radius order attains the largest feasible score. -/
theorem capped_greedy_score {m : ℕ} (cap radius : Fin m → ℝ) (tail : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j)
    (order : List (Fin m)) (hp : order.Perm (List.ofFn id))
    (hs : order.Pairwise (fun j k => radius k ≤ radius j)) :
    IsGreatest {v | ∃ amount, capFeasible cap amount tail ∧ v = ∑ j, amount j * radius j}
      (fill tail (order.map (fun j => (radius j, cap j)))) := by
  have hsum (f : Fin m → ℝ) := sum_in_permutation_order order hp f
  have hn : order.Nodup :=
    hp.nodup_iff.mpr (List.nodup_ofFn_ofInjective Function.injective_id)
  have hm (j : Fin m) : j ∈ order := hp.mem_iff.mpr (by simp)
  constructor
  · obtain ⟨amount, hbounds, htotal, hcost⟩ :=
      allocation_attains_fill cap radius order hn tail (fun j _ => hc j)
        ⟨ht.1, (hsum cap).symm ▸ ht.2⟩
    exact ⟨amount, ⟨fun j => hbounds j (hm j), (hsum amount) ▸ htotal⟩, (hsum _) ▸ hcost.symm⟩
  · rintro v ⟨amount, ha, rfl⟩
    have hUpper := allocation_le_fill cap radius amount order hs fun j _ => ha.1 j
    rw [hsum, hsum amount, ha.2] at hUpper
    exact hUpper

/-- The capped worst risk is the reported risk plus the greedy endpoint score. -/
theorem capped_radius_formula {m : ℕ} (P : TreePaths X) (observed : Atoms X) (tail : ℝ)
    (cap : Fin m → ℝ) (S : Fin m → Set X) (a b : Fin m → X)
    (hd : ∀ j, DiameterPair (S j) (a j) (b j))
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j) (x : X)
    (order : List (Fin m)) (hp : order.Perm (List.ofFn id))
    (hs : order.Pairwise (fun j k => max (dist x (a k)) (dist x (b k)) ≤
      max (dist x (a j)) (dist x (b j)))) :
    cappedRisk observed tail cap S x = risk observed x +
      fill tail (order.map (fun j => (max (dist x (a j)) (dist x (b j)), cap j))) :=
  capped_risk_from_optimal_allocation P observed tail cap S a b hd x _
    (capped_greedy_score cap (fun j => max (dist x (a j)) (dist x (b j))) tail hc ht order hp hs)

end RobustPlacement
