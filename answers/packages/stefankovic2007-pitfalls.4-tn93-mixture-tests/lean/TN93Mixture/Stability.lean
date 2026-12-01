import TN93Mixture.Mixture

noncomputable section
open scoped BigOperators
open Filter Topology

namespace TN93Mixture

theorem u_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hne : ∀ s, π s ≠ 0) (s : State) :
    Tendsto (fun n => u (πn n) s) atTop (𝓝 (u π s)) := by
  have hi (j : State) : Tendsto (fun n => (1 : ℝ) / πn n j) atTop (𝓝 (1 / π j)) :=
    tendsto_const_nhds.div (hπ j) (hne j)
  fin_cases s
  · simpa [u] using hi 0
  · simpa [u] using (hi 1).neg
  · simpa [u] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simpa [u] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem v_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hne : ∀ s, π s ≠ 0) (s : State) :
    Tendsto (fun n => v (πn n) s) atTop (𝓝 (v π s)) := by
  have hi (j : State) : Tendsto (fun n => (1 : ℝ) / πn n j) atTop (𝓝 (1 / π j)) :=
    tendsto_const_nhds.div (hπ j) (hne j)
  fin_cases s
  · simpa [v] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simpa [v] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simpa [v] using hi 2
  · simpa [v] using (hi 3).neg

theorem contrasts_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hne : ∀ s, π s ≠ 0) (q : Quartet) (l : Leaf) (s : State) :
    Tendsto (fun n => contrasts (πn n) q l s) atTop (𝓝 (contrasts π q l s)) := by
  fin_cases q <;> fin_cases l
  all_goals first
    | simpa [contrasts] using u_tendsto hπ hne s
    | simpa [contrasts] using v_tendsto hπ hne s

theorem score_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    {Pn : ℕ → Law} {P : Law}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, π s ≠ 0) (q : Quartet) :
    Tendsto (fun n => score (πn n) (Pn n) q) atTop (𝓝 (score π P q)) := by
  unfold score expectation product
  apply tendsto_finsetSum Finset.univ
  intro p hp
  exact (hP p).mul ((((contrasts_tendsto hπ hne q 0 p.1).mul
    (contrasts_tendsto hπ hne q 1 p.2.1)).mul
    (contrasts_tendsto hπ hne q 2 p.2.2.1)).mul
    (contrasts_tendsto hπ hne q 3 p.2.2.2))

theorem marginal_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p))) (l : Leaf) (s : State) :
    Tendsto (fun n => marginal (Pn n) l s) atTop (𝓝 (marginal P l s)) := by
  unfold marginal
  apply tendsto_finsetSum Finset.univ
  intro p hp
  by_cases h : entry p l = s
  · simpa [h] using hP p
  · simp only [h, if_false]
    exact tendsto_const_nhds

theorem pooled_stationary_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p))) (s : State) :
    Tendsto (fun n => pooledStationary (Pn n) s) atTop (𝓝 (pooledStationary P s)) := by
  unfold pooledStationary
  exact (tendsto_finsetSum Finset.univ (fun l hl => marginal_tendsto hP l s)).div
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4)) (by norm_num)

theorem smoothed_stationary_tendsto {Pn : ℕ → Law} {P : Law} {εn : ℕ → ℝ}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hε : Tendsto εn atTop (𝓝 0)) (s : State) :
    Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop (𝓝 (pooledStationary P s)) := by
  have hn := (pooled_stationary_tendsto hP s).add hε
  have hd : Tendsto (fun n => (1 : ℝ) + 4 * εn n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4)).mul hε))
  have hdiv := hn.div hd (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop
    (𝓝 ((pooledStationary P s + 0) / 1)) at hdiv
  simpa only [add_zero, div_one] using hdiv

theorem plugin_score_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, pooledStationary P s ≠ 0) (q : Quartet) :
    Tendsto (fun n => pluginScore (Pn n) q) atTop (𝓝 (pluginScore P q)) := by
  exact score_tendsto (pooled_stationary_tendsto hP) hP hne q

theorem score_eventual_argmax {Sn : ℕ → Quartet → ℝ} {S : Quartet → ℝ}
    (q : Quartet) (hpos : 0 < S q) (hzero : ∀ t, t ≠ q → S t = 0)
    (hconv : ∀ t, Tendsto (fun n => Sn n t) atTop (𝓝 (S t))) :
    ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q → Sn n t < Sn n q := by
  have hg : ∀ᶠ n in atTop, S q / 2 < Sn n q :=
    (tendsto_order.1 (hconv q)).1 _ (by linarith)
  have ho : ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q → Sn n t < S q / 2 := by
    apply Filter.eventually_all.2
    intro t
    by_cases ht : t = q
    · exact Filter.Eventually.of_forall (fun n h => (h ht).elim)
    · have hlim : S t < S q / 2 := by rw [hzero t ht]; linarith
      exact ((tendsto_order.1 (hconv t)).2 _ hlim).mono (fun n hn _ => hn)
  filter_upwards [hg, ho] with n hn ho
  intro t ht
  exact (ho t ht).trans hn

set_option maxRecDepth 2048 in
/-- A deterministic pathwise statement. No probabilistic law of large numbers is assumed or proved. -/
theorem mixture_empirical_eventually {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k)) (q : Quartet)
    (Pn : ℕ → Law) (εn : ℕ → ℝ)
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop
      (𝓝 (mixture w (fun k => quartetProbability π (e k) (b k) q) p)))
    (hε : Tendsto εn atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q →
      smoothedScore (Pn n) (εn n) t < smoothedScore (Pn n) (εn n) q := by
  let P : Law := mixture w (fun k => quartetProbability π (e k) (b k) q)
  have hpool : pooledStationary P = π := mixture_pooled_stationary hπ w hw e b q
  have hπn (s : State) :
      Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop (𝓝 (π s)) := by
    have hh : Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop
        (𝓝 (pooledStationary P s)) := smoothed_stationary_tendsto hP hε s
    simpa only [hpool] using hh
  have hc (t : Quartet) : Tendsto (fun n => smoothedScore (Pn n) (εn n) t) atTop
      (𝓝 (score π P t)) :=
    score_tendsto hπn hP (fun s => ne_of_gt (hπ.1 s)) t
  have hd := mixture_detects hπ w hw e b he hb q
  exact score_eventual_argmax q hd.1 hd.2 hc

end TN93Mixture
