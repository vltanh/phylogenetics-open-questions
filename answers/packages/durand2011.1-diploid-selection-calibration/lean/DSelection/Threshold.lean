module

public import DSelection.Process

@[expose] public section
namespace DSelection
open Finset

lemma weighted_positive {S : Type*} [Fintype S] (p w g : S → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (h : 0 < avg p (fun x => w x * g x)) :
    0 < avg p w := by
  have nn (x : S) (_ : x ∈ univ) := mul_nonneg (hp.1 x) (hw x)
  by_contra! bad
  have he : avg p w = 0 := le_antisymm bad (sum_nonneg nn)
  have e := (sum_eq_zero_iff_of_nonneg nn).mp he
  simp only [avg, ← mul_assoc,fun x => e x (mem_univ x),zero_mul,sum_const_zero,lt_self_iff_false] at h

theorem upper_set_test {S : Type*} [Fintype S] (R : S → S → Prop) (p w g : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w)
    (pos : 0 < avg p w) (gain : 0 ≤ avg p (fun x => w x * g x)) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧
      0 < avg p u ∧ 0 ≤ avg p (fun x => u x * g x) := by
  suffices step : ∀ n : ℕ, #{x | 0 < w x} = n → ∃ u : S → ℝ, Increasing R u ∧
      (∀ y, u y = 0 ∨ u y = 1) ∧ 0 < avg p u ∧ 0 ≤ avg p (fun x => u x * g x) from
    step _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro count
    have ex : ∃ i, 0 < p i * w i := by
      by_contra! h
      exact not_le.mpr pos (sum_nonpos fun i _ => h i)
    obtain ⟨i,hi⟩ := ex
    have wp : 0 < w i := pos_of_mul_pos_right hi (hp.1 i)
    have pp : 0 < p i := pos_of_mul_pos_left hi (hw i)
    let T := univ.filter (fun x => 0 < w x)
    have mi : i ∈ T := mem_filter.mpr ⟨mem_univ _,wp⟩
    obtain ⟨a,ha,least⟩ := exists_min_image T w ⟨i,mi⟩
    have amin := (mem_filter.mp ha).2
    let u (x) : ℝ := if 0 < w x then 1 else 0
    have nn (x) : 0 ≤ u x := by unfold u; split <;> norm_num
    have up : 0 < avg p u := by
      apply sum_pos' (fun x _ => mul_nonneg (hp.1 x) (nn x))
      exact ⟨i,mem_univ _,by simpa [u,wp] using pp⟩
    by_cases h : 0 ≤ avg p (fun x => u x * g x)
    · refine ⟨u,?_,?_,up,h⟩
      · intro x y xy
        have := inc x y xy
        unfold u
        split_ifs <;> linarith
      · intro y
        unfold u
        split <;> simp
    let v (x) := w x - w a * u x
    have vn (x) : 0 ≤ v x := by
      by_cases e : 0 < w x
      · simpa [v,u,e] using least x (mem_filter.mpr ⟨mem_univ _,e⟩)
      · simp [v,u,e,hw x]
    have vi : Increasing R v := by
      intro x y xy
      have cmp := inc x y xy
      by_cases e : 0 < w x
      · simp [v,u,e,e.trans_le cmp,cmp]
      · have zero : w x = 0 := le_antisymm (not_lt.mp e) (hw x)
        simpa [v,u,zero] using vn y
    have lt : #{x | 0 < v x} < n := by
      rw [← count]
      apply card_lt_card
      have sub : univ.filter (fun x => 0 < v x) ⊆ T := by
        intro x hx
        have vx := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le vx
          (sub_le_self (w x) (mul_nonneg amin.le (nn x)))⟩
      exact (ssubset_iff_of_subset sub).mpr ⟨a,ha,by simp [v,u,amin]⟩
    have decomp : avg p (fun x => v x * g x) =
        avg p (fun x => w x * g x) - w a * avg p (fun x => u x * g x) := by
      rw [← avg_center]
      congr 1
      funext x
      unfold v
      ring
    have better : 0 < avg p (fun x => v x * g x) := by
      rw [decomp]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg amin (not_le.mp h)).trans_le gain)
    exact ih _ lt v vn vi (weighted_positive p v g hp vn better) better.le rfl

theorem fitness_threshold {S : Type*} [Fintype S] (R : S → S → Prop) (p w f : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w) (pos : 0 < avg p w) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧ 0 < avg p u ∧
      avg (reweight p w) f ≤ avg (reweight p u) f := by
  let c := avg (reweight p w) f
  let g (x) := f x - c
  have eq (v : S → ℝ) : avg p (fun x => v x * g x) =
      avg p (fun x => v x * f x) - c * avg p v := by
    rw [← avg_center]
    congr 1
    funext x
    unfold g
    ring
  have h : 0 ≤ avg p (fun x => w x * g x) := by
    rw [eq]
    have t := (eq_div_iff pos.ne').mp (avg_reweight p w f)
    exact sub_nonneg.mpr t.le
  obtain ⟨u,iu,bu,pu,gu⟩ := upper_set_test R p w g hp hw inc pos h
  refine ⟨u,iu,bu,pu,?_⟩
  rw [eq] at gu
  rw [avg_reweight p u,le_div_iff₀ pu]
  exact sub_nonneg.mp gu


theorem threshold_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s) (f : S → ℝ) :
    ∃ ts, cutVersion R ss ts ∧ ∀ x, value true ss f x ≤ value true ts f x := by
  induction ss with
  | nil => exact ⟨[],⟨rfl,by simp⟩,fun _ => le_rfl⟩
  | cons s ss ih =>
    obtain ⟨ts,⟨base,cert⟩,dom⟩ := ih (fun u hu => ok u (by simp [hu]))
    obtain ⟨valid,inc⟩ := ok s (by simp)
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun x =>
      fitness_threshold (R x) (s.base x) (s.fitness x) (value true ts f)
        (valid x).1 (valid x).2.1 (inc x) (valid x).2.2)
    let t : Stage S := ⟨s.base,u⟩
    have tv : t.valid := by
      intro x
      refine ⟨(valid x).1,?_,(hu x).2.2.1⟩
      intro y
      change 0 ≤ u x y
      rcases (hu x).2.1 y with e|e <;> norm_num [e]
    refine ⟨t::ts,⟨?_,?_⟩,?_⟩
    · simp only [List.map_cons,base,t]
    · intro a ha
      rcases List.mem_cons.mp ha with e|ha
      · subst a
        exact ⟨tv,fun x => ⟨(hu x).1,(hu x).2.1⟩⟩
      · exact cert a ha
    · intro x
      exact (avg_mono (s.row true x) _ _ (transition_law s valid x true).1 dom).trans
        (hu x).2.2.2

theorem history_zero {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (hz : value true ss v x = 0) :
    value true ss u x = 0 := by
  induction ss generalizing x with
  | nil => exact hu x hz
  | cons s ss ih =>
    have tok : ∀ t ∈ ss, t.valid := fun t ht => ok t (by simp [ht])
    have row := transition_law s (ok s (by simp)) x true
    have nonneg (y) (_ : y ∈ univ) := mul_nonneg (row.1 y) (history_law ss tok true v hv y).1
    have h := (sum_eq_zero_iff_of_nonneg nonneg).mp hz
    apply sum_eq_zero
    intro y hy
    rcases mul_eq_zero.mp (h y hy) with a|b
    · exact mul_eq_zero_of_left a _
    · exact mul_eq_zero_of_right _ (ih tok y b)

theorem threshold_ratio {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (r : ℝ) :
    (∃ ts, ts.map Stage.base = ss.map Stage.base ∧ (∀ s ∈ ts, upgrades R s) ∧
      0 < value true ts v x ∧ r < ratio true ts u v x) ↔
    (∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧ r < ratio true ts u v x) := by
  constructor
  · rintro ⟨ts,base,ok,pos,better⟩
    obtain ⟨ws,⟨matchBase,cert⟩,dom⟩ := threshold_policy R ts ok (fun y => u y - r * v y)
    have gt : 0 < value true ws u x - r * value true ws v x := by
      have d := dom x
      rw [history_center,history_center] at d
      exact (sub_pos.mpr ((lt_div_iff₀ pos).mp better)).trans_le d
    have good : ∀ s ∈ ws, s.valid := fun s hs => (cert s hs).1
    have wp : 0 < value true ws v x := by
      refine lt_of_le_of_ne (history_law ws good true v hv x).1 ?_
      intro h
      rw [history_zero ws good u v hv hu x h.symm, ← h] at gt
      linarith
    exact ⟨ws,⟨matchBase.trans base,cert⟩,wp,(lt_div_iff₀ wp).mpr (sub_pos.mp gt)⟩
  · rintro ⟨ts,⟨base,cert⟩,pos,better⟩
    exact ⟨ts,base,fun s hs => ⟨(cert s hs).1,fun y => ((cert s hs).2 y).1⟩,pos,better⟩


theorem finite_policies {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) :
    ∃ L : Finset (List (Stage S)), ∀ ts, ts ∈ L ↔ cutVersion R ss ts := by
  classical
  suffices h : ∃ L : Finset (List (Stage S)), ∀ ts, cutVersion R ss ts → ts ∈ L by
    obtain ⟨L,cover⟩ := h
    refine ⟨L.filter (cutVersion R ss),fun ts => ?_⟩
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨cover ts h,h⟩⟩
  induction ss with
  | nil =>
    refine ⟨{[]},fun ts h => ?_⟩
    simpa using h.1
  | cons s ss ih =>
    obtain ⟨L,cover⟩ := ih
    let make (t : (S → S → Bool) × List (Stage S)) : List (Stage S) :=
      ⟨s.base,fun x y => if t.1 x y then 1 else 0⟩::t.2
    refine ⟨((univ : Finset (S → S → Bool)) ×ˢ L).image make,?_⟩
    intro ts h
    obtain ⟨base,valid⟩ := h
    cases ts with
    | nil => simp at base
    | cons t ts =>
      simp only [List.map_cons,List.cons.injEq] at base
      have member : ts ∈ L := cover ts ⟨base.2,fun a ha => valid a (by simp [ha])⟩
      let b (x y : S) := decide (t.fitness x y = 1)
      refine mem_image.mpr ⟨(b,ts),mem_product.mpr ⟨mem_univ _,member⟩,?_⟩
      have e : (fun x y => if b x y then (1:ℝ) else 0) = t.fitness := by
        funext x y
        rcases ((valid t (by simp)).2 x).2 y with v|v <;> norm_num [b,v]
      simp only [make,e,← base.1]

theorem optimal_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s)
    (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x) (hu : ∀ x, v x = 0 → u x = 0)
    (x : S) (pos : 0 < value true ss v x) :
    ∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧
      ∀ ws, ws.map Stage.base = ss.map Stage.base → (∀ s ∈ ws, upgrades R s) →
        0 < value true ws v x → ratio true ws u v x ≤ ratio true ts u v x := by
  classical
  obtain ⟨L,mem⟩ := finite_policies R ss
  let K := L.filter (fun ts => 0 < value true ts v x)
  have ex : K.Nonempty := by
    obtain ⟨ts,a,b,_⟩ := (threshold_ratio R ss u v hv hu x (ratio true ss u v x - 1)).mp
      ⟨ss,rfl,ok,pos,by linarith⟩
    exact ⟨ts,mem_filter.mpr ⟨(mem ts).mpr a,b⟩⟩
  obtain ⟨ts,t,best⟩ := exists_max_image K (fun ws => ratio true ws u v x) ex
  refine ⟨ts,(mem ts).mp (mem_filter.mp t).1,(mem_filter.mp t).2,?_⟩
  intro ws base inc positive
  by_contra! h
  obtain ⟨ys,a,b,c⟩ := (threshold_ratio R ss u v hv hu x (ratio true ts u v x)).mp
    ⟨ws,base,inc,positive,h⟩
  exact not_le.mpr c (best ys (mem_filter.mpr ⟨(mem ys).mpr a,b⟩))

end DSelection
