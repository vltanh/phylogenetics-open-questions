module
public import ShortTBR.Margin
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {y p z : ℝ} {r s : Route}

theorem nearest_floor (hy : 0 < y) (he : 1-2*p = corr y) (mz : Margin y z)
    {a b c : Fringe} (ha : within p p a) (hb : within p p b) (hc : within p p c)
    {d : ℝ} (ld : low y < d) (ud : d ≤ corr y) :
    z ≤ premium (advance (corr y) (msg a) (atEnd (msg b) (msg c))) d := by
  obtain ⟨hs,_,hl,ht,hh⟩ := limits hy
  obtain ⟨sa,la,ua⟩ := inner hy he ha
  obtain ⟨sb,lb,ub⟩ := inner hy he hb
  obtain ⟨sc,lc,uc⟩ := inner hy he hc
  have t := bracket_min hl hh le_rfl ⟨ld.le,ud⟩ ⟨la.le,ua⟩ ⟨lc.le,uc⟩ ⟨lb.le,ub⟩
  rw [msg_bias a (hs.trans sa),msg_bias b (hs.trans sb),msg_bias c (hs.trans sc),
    first_premium _ (hl.trans ht)]
  have m : 0 < minimum (low y) (corr y) := by
    have u := mz.pos.trans_le mz.nni
    unfold nniMargin at u
    exact pos_of_mul_pos_right (by linarith : 0 < base y^3*minimum (low y) (corr y)) (by positivity)
  apply mz.nni.trans
  unfold nniMargin
  rw [pow_succ,sq]
  have aa := hs.trans sa
  have bb := hs.trans sb
  have cc := hs.trans sc
  gcongr

theorem short_floor (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (mz : Margin y z)
    (r : Route) (v : r.valid p p) (m : r.branching) (l : 2 ≤ r.dist) (u : r.dist ≤ 5)
    (b : ℝ) (lb : low y ≤ b) (ub : b ≤ corr y) : z ≤ premium (traceOf r) b := by
  obtain ⟨e,h,g⟩ := endpoint (premium (traceOf r)) lb ub (by unfold premium scalar; ring)
  obtain ⟨t,ht,le⟩ := word_min y p hy he r v m (fun t => premium t e) (by
    intro w a c
    simp [mixTrace,Trace.final,premium,scalar,mix,mixR]
    ring)
  exact (mz.small _ t l u ht e h).trans (le.trans g)

theorem far_floor (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y) (mz : Margin y z)
    {r : Route} (v : r.valid p p) (m : r.moved) (k : 6 ≤ r.dist)
    {b : ℝ} (l : low y ≤ b) (u : b ≤ corr y) : z ≤ premium (traceOf r) b := by
  obtain ⟨_,_,x,d,h⟩ := limits hy
  have g := x.trans d
  obtain ⟨a,_,s⟩ := moved_bounds hy he test v m
  obtain ⟨e,ee,eb⟩ := endpoint (premium (traceOf r)) l u (by unfold premium scalar;ring)
  have ep : 0 < e := by rcases ee with rfl|rfl <;> assumption
  have mm : r.branching := by cases r <;> simp_all [Route.branching,Route.moved]
  obtain ⟨t,ht,tt⟩ := old_covered hy he v mm (fun t => -scalar t e)
    (by intro w i j;simp [scalar,mix,mixR];ring)
  have ub := s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.le h.le k)
    (show 0 ≤ 3-2*corr y by linarith))
  have far := mz.far t e ht ee
  unfold farMargin at far
  apply le_trans _ eb
  unfold premium scalar
  unfold scalar at tt far
  linarith only [a,mul_le_mul_of_nonneg_left ub ep.le,tt,far]

theorem move_floor (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y) (mz : Margin y z)
    {r : Route} (v : r.valid p p) (m : r.moved) {b : ℝ}
    (l : low y < b) (u : b ≤ corr y) : z ≤ premium (traceOf r) b := by
  by_cases h : 6 ≤ r.dist
  · exact far_floor hy he test mz v m h l.le u
  by_cases d : 2 ≤ r.dist
  · exact short_floor y p hy he mz r v (by cases r <;> simp_all [Route.moved,Route.branching])
      d (by omega) b l.le u
  cases r with
  | tip | pair => exact False.elim m
  | step t q r =>
    obtain ⟨a,x,z,g,f⟩ := v
    cases r with
    | tip => exact False.elim g
    | pair =>
      rw [traceOf,traceOf,le_antisymm z x,he]
      exact nearest_floor hy he mz a f.1 f.2 l u
    | step => simp [Route.dist] at d

theorem both_floor (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y) (mz : Margin y z)
    (v : r.valid p p) (w : s.valid p p) (m : r.moved) (n : s.moved)
    (a : effective y (traceOf r).final ≤ low y) (b : effective y (traceOf s).final ≤ low y) :
    cost (corr y) (traceOf r).old (traceOf s).old + z ≤
    cost (corr y) (traceOf r).final (traceOf s).final := by
  have i := old_covered hy he v (by cases r <;> simp_all [Route.moved,Route.branching])
  have j := old_covered hy he w (by cases s <;> simp_all [Route.moved,Route.branching])
  obtain ⟨u,hu,tu⟩ := i (fun u => -cost (corr y) u (traceOf s).old)
    (by intro t g k;simp [cost,mix,mixR];ring)
  obtain ⟨b₀,hz,tz⟩ := j (fun z => -cost (corr y) u z)
    (by intro t g k;simp [cost,mix,mixR];ring)
  apply le_trans _ (show floorJ y ^ 2 * (1-low y^2 / corr y) ≤
      cost (corr y) (traceOf r).final (traceOf s).final from ?_)
  · have t := mz.pair _ _ hu hz
    unfold doubleMargin at t
    linarith only [t,tu,tz]
  obtain ⟨_,_,x,d,h⟩ := limits hy
  have g := x.trans d
  obtain ⟨f,l,_⟩ := new_limits hy he test v m
  obtain ⟨e,k,_⟩ := new_limits hy he test w n
  have j₀ := pos_floor hy
  have z₀ : 0 ≤ 1-low y^2/corr y := by
    rw [sub_nonneg,div_le_iff₀ g];nlinarith
  have u₀ := mul_le_mul a b k x.le
  have o := mul_le_mul (moved_bounds hy he test v m).1 (moved_bounds hy he test w n).1 j₀.le f.le
  rw [sq]
  apply le_trans (mul_le_mul_of_nonneg_right o z₀)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (show effective y (traceOf r).final * effective y (traceOf s).final ≤ (low y)^2 by rw [sq];exact u₀) g.le) 1) (mul_nonneg f.le e.le))
  apply le_of_eq
  unfold cost effective
  field_simp

theorem initial_floor (hy : 0 < y) (he : 1-2*p = corr y)
    (test : Tests y) (mz : Margin y z) (v : r.valid p p) (m : r.moved) (w : s.valid p p) :
    cost (corr y) (traceOf r).old (traceOf s).old + base y*z ≤
      cost (corr y) (traceOf r).final (traceOf s).old := by
  obtain ⟨a,l,u⟩ := old_limits hy he w
  have f := (limits hy).1.trans a
  rw [cost_bias _ _ _ f,cost_bias _ _ _ f]
  have h := move_floor hy he test mz v m l u
  unfold premium at h
  linarith only [mul_le_mul_of_nonneg_right h f.le,mul_le_mul_of_nonneg_right a.le mz.pos.le]

theorem whole_floor (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y) (test : Tests y) (mz : Margin y z)
    (v : r.valid p p) (w : s.valid p p) (m : r.moved) :
    cost (corr y) (traceOf r).old (traceOf s).old + base y*z ≤
    cost (corr y) (traceOf r).final (traceOf s).final := by
  have a := initial_floor hy he test mz v m w
  by_cases n : s.moved
  · by_cases g : low y < effective y (traceOf r).final
    · obtain ⟨b,_,d⟩ := new_limits hy he test v m
      apply a.trans
      rw [cost_symm,cost_symm _ (traceOf r).final]
      exact (improve hy he ok test w n _ b g d).le
    by_cases j : low y < effective y (traceOf s).final
    · obtain ⟨f',l',u'⟩ := old_limits hy he v
      obtain ⟨b,_,d⟩ := new_limits hy he test w n
      apply le_trans _ (improve hy he ok test v m _ b j d).le
      rw [cost_symm,cost_symm _ (traceOf r).old]
      exact initial_floor hy he test mz w n v
    have i := both_floor hy he test mz v w m n (le_of_not_gt g) (le_of_not_gt j)
    linarith only [i,mul_le_mul_of_nonneg_right (limits hy).2.1.le mz.pos.le]
  rw [fixed_end s n]
  exact a

theorem cut_floor (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (mz : Margin y z) (c : Cut) (v : c.valid p p) : base y*z/2 ≤ E (scores c) id := by
  obtain ⟨_,_,x,d,_⟩ := limits hy
  have h := path_identity p (by linarith) c v
  rw [he] at h
  obtain ⟨_,_,l,r,m|n⟩ := v
  · linarith [whole_floor hy he ok test mz l r m]
  rw [cost_symm,cost_symm _ (traceOf c.left).old] at h
  linarith [whole_floor hy he ok test mz r l n]

theorem uniform_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    (h : (corr y)^2 < 2*low y-(low y)^2) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
      (∀ c : Cut, c.valid p p → μ ≤ E (scores c) id ∧
        ∀ m, risk c m ≤ Real.exp (-(m:ℝ)*(μ^2/2))) ∧
      (∀ n m : ℕ, 4 ≤ n → ∀ g, Neighborhood (siteMass (n := n) p g) g p p →
        lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2))) := by
  obtain ⟨z,mz⟩ := margin_exists y hy test h
  obtain ⟨s,_,x,d,b⟩ := limits hy
  have a := mz.pos
  let μ := min (1/2) (base y*z/2)
  have g (c : Cut) (v : c.valid p p) : μ ≤ E (scores c) id :=
    (min_le_right _ _).trans (cut_floor y p hy he h.le test mz c v)
  have l : 0 < μ := lt_min (by norm_num) (by positivity)
  have u : μ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hp : 0 < p := by linarith
  have t : p < 1/2 := by linarith
  exact ⟨μ,l,u,fun c v => ⟨g c v,site_tail p μ hp t l u c v (g c v)⟩,
    fun n m hn g' v => graph_tail p μ hp t l u g n m hn g' v⟩

theorem counterexample (p : ℝ) (hp : 0 < p) (h : p < 1/2) (bad : ¬ Region p) :
    ∃ n, (witness p n).valid p p ∧ E (scores (witness p n)) id < 0 := by
  by_contra! all
  exact bad (necessary hp h (fun n => all n (witness_rates p n)))

end ShortTBR
