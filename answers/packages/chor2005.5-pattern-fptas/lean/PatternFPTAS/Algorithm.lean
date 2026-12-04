import PatternFPTAS.Buckets
noncomputable section
open scoped BigOperators
namespace PatternFPTAS

lemma grid_kernel_lower (hr : 0 < r) (hH : 2 ≤ H)
    (hu : u ∈ edgeGrid H) (a b : Fin r) : eta H/r ≤ kernel r u a b := by
  rcases grid_bounds hH hu with ⟨hu0,hu1⟩
  have h := div_le_div_of_nonneg_right hu0 (by positivity : (0 : ℝ) ≤ r)
  unfold kernel
  split_ifs <;> linarith

lemma grid_step_lower (hr : 0 < r) (hH : 2 ≤ H)
    (hu : u ∈ edgeGrid H) {x : Message k r} (hx : ∀ j a, 0 ≤ x j a) (j : Fin k) (a : Fin r) :
    (eta H/r)*(∑ b, x j b) ≤ step u x j a := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_right (grid_kernel_lower hr hH hu a b) (hx j b)

lemma grid_prune_lower (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : onGrid H t p) :
    (∀ j, (eta H/r)^(edges t) ≤ ∑ a, prune t p j a) ∧
    (0 < forks t → ∀ j a, (eta H/r)^(edges t) ≤ prune t p j a) := by
  induction t with
  | leaf x =>
      constructor
      · intro j; simp [edges,prune]
      · simp [forks]
  | fork l right ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hp,hv,hq⟩
      have hL := ihl p hp
      have hR := ihr q hq
      have L0 := (prune_bounds hr l p (grid_admissible hH _ _ hp)).1
      have R0 := (prune_bounds hr right q (grid_admissible hH _ _ hq)).1
      have hd : 0 ≤ eta H / (r : ℝ) := div_nonneg (eta_bounds hH).1.le (by positivity)
      have hall : ∀ j a, (eta H/r)^(edges (.fork l right)) ≤
          prune (.fork l right) (u,p,v,q) j a := by
        intro j a
        have DL := (mul_le_mul_of_nonneg_left (hL.1 j) hd).trans
          (grid_step_lower hr hH hu (fun j a => (L0 j a).1) j a)
        have DR := (mul_le_mul_of_nonneg_left (hR.1 j) hd).trans
          (grid_step_lower hr hH hv (fun j a => (R0 j a).1) j a)
        have LL : 0 ≤ step u (prune l p) j a :=
          (mul_nonneg hd (pow_nonneg hd _)).trans DL
        have hh := mul_le_mul DL DR (mul_nonneg hd (pow_nonneg hd _)) LL
        convert hh using 1 <;> simp [edges,prune,merge,pow_add,pow_succ] <;> ring
      constructor
      · intro j
        let a : Fin r := ⟨0,hr⟩
        calc
          (eta H/r)^(edges (.fork l right)) ≤ prune (.fork l right) (u,p,v,q) j a := hall j a
          _ ≤ ∑ b, prune (.fork l right) (u,p,v,q) j b := by
            apply Finset.single_le_sum
            · intro b _
              exact (prune_bounds hr (.fork l right) (u,p,v,q)
                (grid_admissible hH _ _ ⟨hu,hp,hv,hq⟩)).1 j b |>.1
            · simp
      · exact fun _ => hall

lemma grid_site_range (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : onGrid H t p) (hE : edges t ≤ E) (j : Fin k) :
    (base H)^(binDepth r H E) ≤ site t p j ∧ site t p j ≤ 1 := by
  have hd : 0 < eta H / (r : ℝ) := div_pos (eta_bounds hH).1 (by positivity)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have he1 : eta H ≤ 1 := (eta_bounds hH).2.trans (by norm_num)
  have hd1 : eta H/r ≤ 1 := (div_le_one (by positivity)).2 (he1.trans hr1)
  have hpow : (eta H/r)^(E+1) ≤ (eta H/r)^(edges t+1) :=
    pow_le_pow_of_le_one hd.le hd1 (by omega)
  have hlo : (eta H/r)^(edges t+1) ≤ site t p j := by
    have hsum := (grid_prune_lower hr hH t p hp).1 j
    have hdiv := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ r)
    have hm := mul_le_mul_of_nonneg_left he1 (pow_nonneg hd.le (edges t))
    have hm' := div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r)
    calc
      (eta H/r)^(edges t+1) = (eta H/r)^(edges t)*eta H/r := by rw [pow_succ]; ring
      _ ≤ (eta H/r)^(edges t)/r := by simpa using hm'
      _ ≤ site t p j := hdiv
  refine ⟨(bin_depth_sufficient hr hH E).trans (hpow.trans hlo),?_⟩
  exact (site_upper hr t p (grid_admissible hH _ _ hp) j).trans
    ((div_le_one (by positivity)).2 hr1)

lemma grid_positive (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : onGrid H t p) : positive t p := by
  intro j
  have h := (grid_site_range hr hH t p hp le_rfl j).1
  exact (pow_pos (base_bounds hH).1 _).trans_le h

lemma grid_message_range (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r) (p : Cfg t)
    (hp : onGrid H t p) (hE : edges t ≤ E) (ht : 0 < forks t) :
    ∀ j a, (base H)^(binDepth r H E) ≤ prune t p j a ∧ prune t p j a ≤ 1 := by
  have hd : 0 < eta H/(r : ℝ) := div_pos (eta_bounds hH).1 (by positivity)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : eta H/r ≤ 1 := (div_le_one (by positivity)).2
    ((eta_bounds hH).2.trans ((by norm_num : (1/2 : ℝ) ≤ 1).trans hr1))
  intro j a
  refine ⟨?_,(prune_bounds hr t p (grid_admissible hH _ _ hp)).1 j a |>.2⟩
  calc
    (base H)^(binDepth r H E) ≤ (eta H/r)^(E+1) := bin_depth_sufficient hr hH E
    _ ≤ (eta H/r)^(edges t) := pow_le_pow_of_le_one hd.le hd1 (by omega)
    _ ≤ prune t p j a := (grid_prune_lower hr hH t p hp).2 ht j a

-- TARGET table_feasible
theorem table_feasible (t : Tree k r) (p : Cfg t) (hp : p ∈ table H B t) :
    onGrid H t p := by
  induction t with
  | leaf x => trivial
  | fork l r ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      have hm := trim_subset (fun p => msgKey H B (prune (.fork l r) p))
        (raw H (table H B l) (table H B r)) hp
      rcases (raw_mem_iff _ _ _ _ _ _ _).mp hm with ⟨hu,hp,hv,hq⟩
      exact ⟨hu,ihl p hp,hv,ihr q hq⟩

lemma table_nonempty (hH : 2 ≤ H) (t : Tree k r) : (table H B t).Nonempty := by
  classical
  induction t with
  | leaf x => exact ⟨(),by exact Finset.mem_singleton_self ()⟩
  | fork l r ihl ihr =>
      rcases ihl with ⟨p,hp⟩
      rcases ihr with ⟨q,hq⟩
      let g := roundEdge H 0
      have hg : g ∈ edgeGrid H := (round_edge_spec hH (by norm_num) (by norm_num)).1
      have hc : (g,p,g,q) ∈ raw H (table H B l) (table H B r) :=
        (raw_mem_iff _ _ _ _ _ _ _).2 ⟨hg,hp,hg,hq⟩
      rcases trim_coverage (fun p => msgKey H B (prune (.fork l r) p)) _ _ hc with
        ⟨s,hs,_⟩
      exact ⟨s,hs⟩

-- TARGET table_card_bound
theorem table_card_bound (t : Tree k r) :
    (table H B t).card ≤ (B+2)^(k*r) := by
  classical
  cases t with
  | leaf x =>
      simp only [table,Finset.card_singleton]
      have hpos : 0 < (B+2)^(k*r) := pow_pos (by omega) _
      exact hpos
  | fork l right =>
      have h := trim_card_bound
        (fun p => msgKey H B (prune (.fork l right) p))
        (raw H (table H B l) (table H B right))
      simpa [table,Fintype.card_fun,← pow_mul,Nat.mul_comm r k] using h

-- TARGET table_coverage
/-- Coverage follows from the recursive construction, not from an approximation
certificate supplied as a hypothesis. All retained vectors have real witnesses. -/
theorem table_coverage (hr : 0 < r) (hH : 2 ≤ H) (t : Tree k r)
    (hE : edges t ≤ E) (p : Cfg t) (hp : onGrid H t p) :
    ∃ q ∈ table H (binDepth r H E) t,
      dominates ((base H)^(forks t)) (prune t q) (prune t p) := by
  induction t with
  | leaf x => exact ⟨(),by exact Finset.mem_singleton_self (),by simp [dominates,prune,forks]⟩
  | fork l right ihl ihr =>
      rcases p with ⟨u,p,v,q⟩
      rcases hp with ⟨hu,hp,hv,hq⟩
      have hEL : edges l ≤ E := by simp only [edges] at hE; omega
      have hER : edges right ≤ E := by simp only [edges] at hE; omega
      rcases ihl hEL p hp with ⟨p',hp',DL⟩
      rcases ihr hER q hq with ⟨q',hq',DR⟩
      let c : Cfg (.fork l right) := (u,p',v,q')
      have hc : c ∈ raw H (table H (binDepth r H E) l)
          (table H (binDepth r H E) right) :=
        (raw_mem_iff _ _ _ _ _ _ _).2 ⟨hu,hp',hv,hq'⟩
      rcases trim_coverage
        (fun p => msgKey H (binDepth r H E) (prune (.fork l right) p)) _ c hc with
        ⟨s,hs,hkey⟩
      have hcGrid : onGrid H (.fork l right) c :=
        ⟨hu,table_feasible _ _ hp',hv,table_feasible _ _ hq'⟩
      have hsGrid : onGrid H (.fork l right) s := table_feasible _ _ hs
      have hpos : 0 < forks (.fork l right) := by simp [forks]
      have Dtrim := same_key_domination hH
        (grid_message_range hr hH _ _ hcGrid hE hpos)
        (grid_message_range hr hH _ _ hsGrid hE hpos) hkey.symm
      have huA := grid_bounds hH hu
      have hvA := grid_bounds hH hv
      have he := (eta_bounds hH).1
      have ha := (base_bounds hH).1
      have L0 := (prune_bounds hr l p (grid_admissible hH _ _ hp)).1
      have R0 := (prune_bounds hr right q (grid_admissible hH _ _ hq)).1
      have SL := step_domination (v := u) (pow_nonneg ha.le _) zero_le_one
        (he.le.trans huA.1) huA.2 (fun j a => (L0 j a).1)
        (fun a b => by simp) DL
      have SR := step_domination (v := v) (pow_nonneg ha.le _) zero_le_one
        (he.le.trans hvA.1) hvA.2 (fun j a => (R0 j a).1)
        (fun a b => by simp) DR
      simp only [one_mul] at SL SR
      have hL0 := step_nonneg (he.le.trans huA.1) huA.2 (fun j a => (L0 j a).1)
      have hR0 := step_nonneg (he.le.trans hvA.1) hvA.2 (fun j a => (R0 j a).1)
      refine ⟨s,hs,?_⟩
      intro j a
      have hL'0 : 0 ≤ step u (prune l p') j a :=
        (mul_nonneg (pow_nonneg ha.le _) (hL0 j a)).trans (SL j a)
      have hm := mul_le_mul (SL j a) (SR j a)
        (mul_nonneg (pow_nonneg ha.le _) (hR0 j a)) hL'0
      have hm' := mul_le_mul_of_nonneg_left hm ha.le
      have ht := Dtrim j a
      change (base H)^(forks l+forks right+1)*
        (step u (prune l p) j a*step v (prune right q) j a) ≤ _
      have heq : (base H)^(forks l+forks right+1)*
          (step u (prune l p) j a*step v (prune right q) j a) =
          base H*((base H)^forks l*step u (prune l p) j a *
            ((base H)^forks right*step v (prune right q) j a)) := by
        simp [pow_add,pow_succ]; ring
      rw [heq]
      exact hm'.trans ht

lemma winner_spec (hH : 2 ≤ H) (t : Tree k r) (c : Fin k → ℕ) :
    winner H B t c ∈ table H B t ∧
      ∀ p ∈ table H B t, score H B t c (winner H B t c) ≤ score H B t c p := by
  classical
  have hne := table_nonempty (B:=B) hH t
  unfold winner
  dsimp only
  simp only [dif_pos hne]
  let z := ((table H B t).image (score H B t c)).min' (hne.image _)
  have hz : ∃ p ∈ table H B t, score H B t c p = z :=
    Finset.mem_image.mp (Finset.min'_mem _ _)
  change Classical.choose hz ∈ table H B t ∧ _
  refine ⟨(Classical.choose_spec hz).1,?_⟩
  intro p hp
  rw [(Classical.choose_spec hz).2]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)

-- TARGET continuous_coverage
/-- The actual table covers every continuous parameter choice. -/
theorem continuous_coverage (hr : 0 < r) (hH : 2 ≤ H)
    (t : Tree k r) (p : Cfg t) (hp : admissible t p) :
    ∃ q ∈ table H (binDepth r H (edges t)) t,
      ∀ j, ((1-eta H)^(2*edges t)*(base H)^(forks t))*site t p j ≤ site t q j := by
  rcases table_coverage hr hH t le_rfl (rounded H t p)
    (rounded_on_grid hH t p hp) with ⟨q,hq,Dtable⟩
  have Dgrid := rounded_pruning_domination hr hH t p hp
  have ha := (base_bounds hH).1
  refine ⟨q,hq,?_⟩
  intro j
  have hcoord : ∀ a, ((1-eta H)^(2*edges t)*(base H)^(forks t))*prune t p j a ≤
      prune t q j a := by
    intro a
    have hm := mul_le_mul_of_nonneg_left (Dgrid j a) (pow_nonneg ha.le (forks t))
    convert hm.trans (Dtable j a) using 1 <;> ring
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun a _ => hcoord a)
  have hd := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ r)
  rw [← Finset.mul_sum] at hd
  simpa only [site,mul_div_assoc] using hd

end PatternFPTAS
