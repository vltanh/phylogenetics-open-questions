module
public import IndelMoments.Defs
public import IndelMoments.TreeUniform
public import IndelMoments.TreeMarginal

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

/- Actual two-leaf observed moment after an arbitrary ancestral path and two
independent arbitrary descendant paths. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

theorem rooted_sign_mean (trunk : List Parameters) (m : ℕ) :
    mean (rootedPath trunk m) signStat = 0 := by
  rw [uniform_along]
  simp only [uniform_mean_sign, mean_zero]

theorem rooted_sign_second (trunk : List Parameters) (m : ℕ) :
    mean (rootedPath trunk m) (fun x => signStat x ^ 2) = nodeMean trunk m := by
  unfold nodeMean
  rw [uniform_along, uniform_along]
  simp only [uniform_mean_sign_sq, uniform_mean_length]

theorem rooted_length_sign_second (trunk : List Parameters) (m : ℕ) :
    mean (rootedPath trunk m) (fun x => lengthStat x * signStat x ^ 2) =
      nodeSecond trunk m := by
  unfold nodeSecond
  rw [uniform_along, uniform_along]
  simp only [uniform_mean_length_sign_sq, uniform_mean_length_sq]

theorem rooted_pair_mean (trunk : List Parameters) (m : ℕ) :
    mean (rootedPath trunk m) pairStat = 0 := by
  rw [uniform_along]
  simp only [uniform_mean_pair, mean_zero]

theorem rooted_pair_second (trunk : List Parameters) (m : ℕ) :
    mean (rootedPath trunk m) (fun x => pairStat x ^ 2) =
      (nodeSecond trunk m - nodeMean trunk m) / 2 := by
  unfold nodeSecond nodeMean
  rw [uniform_along, uniform_along, uniform_along]
  simp only [uniform_mean_pair_sq, uniform_mean_length_sq, uniform_mean_length,
    mean_div, mean_sub]

/-- Conditional independence is derived from the explicit finite fork law. -/
theorem fork_factorization (trunk left right : List Parameters) (m : ℕ)
    (f g : List Bool → ℝ) :
    forkMoment trunk left right m f g =
      mean (rootedPath trunk m) (fun z =>
        mean (along left z) f * mean (along right z) g) := by
  simp only [forkMoment, forkLaw, rootedPath, mean_bind, mean_mapped,
    mean_const_mul, mean_mul_const]

/-- Formal part of `prop:tree-fork`. -/
theorem fork_sign_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m signStat signStat =
      nodeMean trunk m * pathAttenuation left * pathAttenuation right := by
  rw [fork_factorization]
  simp only [along_mean_sign]
  have he (x : List Bool) :
      (pathAttenuation left * signStat x) * (pathAttenuation right * signStat x) =
      (pathAttenuation left * pathAttenuation right) * signStat x ^ 2 := by ring
  rw [mean_congr _ he, mean_const_mul, rooted_sign_second]
  ring

/-- Formal part of `prop:tree-fork`. -/
theorem fork_pair_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m pairStat pairStat =
      ((nodeSecond trunk m - nodeMean trunk m) / 2) *
        pathAttenuation left ^ 2 * pathAttenuation right ^ 2 := by
  rw [fork_factorization]
  simp only [along_mean_pair]
  have he (x : List Bool) :
      (pathAttenuation left ^ 2 * pairStat x) *
        (pathAttenuation right ^ 2 * pairStat x) =
      (pathAttenuation left ^ 2 * pathAttenuation right ^ 2) * pairStat x ^ 2 := by ring
  rw [mean_congr _ he, mean_const_mul, rooted_pair_second]
  ring

/-- Formal part of `prop:tree-fork`. -/
theorem fork_length_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m lengthStat lengthStat =
      nodeSecond trunk m * pathGrowth left * pathGrowth right := by
  rw [fork_factorization]
  simp only [along_mean_length]
  have he (x : List Bool) :
      (pathGrowth left * lengthStat x) * (pathGrowth right * lengthStat x) =
      (pathGrowth left * pathGrowth right) * lengthStat x ^ 2 := by ring
  rw [mean_congr _ he, mean_const_mul]
  change (pathGrowth left * pathGrowth right) * nodeSecond trunk m = _
  ring

/-- Formal part of `prop:tree-fork`. -/
theorem fork_mixed_moment (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m mixedStat signStat =
      pathAttenuation left * pathAttenuation right *
        (pathGrowth left * nodeSecond trunk m + pathIntercept left * nodeMean trunk m) := by
  rw [fork_factorization]
  simp only [along_mean_mixed, along_mean_sign]
  have he (x : List Bool) :
      (pathAttenuation left *
        (pathGrowth left * mixedStat x + pathIntercept left * signStat x)) *
        (pathAttenuation right * signStat x) =
      (pathAttenuation left * pathAttenuation right) *
        (pathGrowth left * (lengthStat x * signStat x ^ 2) +
          pathIntercept left * signStat x ^ 2) := by
    unfold mixedStat
    ring
  rw [mean_congr _ he]
  simp only [mean_const_mul, mean_add, rooted_length_sign_second, rooted_sign_second]

theorem fork_left_length (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m lengthStat (fun _ => 1) =
      pathGrowth left * nodeMean trunk m := by
  rw [fork_factorization]
  simp only [along_mass, mul_one, along_mean_length, mean_const_mul, nodeMean]

theorem fork_right_length (trunk left right : List Parameters) (m : ℕ) :
    forkMoment trunk left right m (fun _ => 1) lengthStat =
      pathGrowth right * nodeMean trunk m := by
  rw [fork_factorization]
  simp only [along_mass, one_mul, along_mean_length, mean_const_mul, nodeMean]

/-- The fork laws above are actual leaf observables in every finite generated
tree, with every unused branch integrated out by the marginal theorem. Formal part of `prop:tree-fork`. -/
theorem tree_observed_fork_moment (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (m : ℕ)
    (f g : List Bool → ℝ) :
    mean (bind (uniformString m) (generate (plug context (.fork t u))))
      (fun observed =>
        let focused := focusValue context observed
        f (tipValue left focused.1) * g (tipValue right focused.2)) =
      forkMoment (contextPath context) (tipPath left) (tipPath right) m f g := by
  exact tree_pair_random_root context left right ht (uniformString m)
    (fun x y => f x * g y)

theorem along_append (first second : List Parameters) (x : List Bool)
    (f : List Bool → ℝ) :
    mean (along (first ++ second) x) f =
      mean (along first x) (fun y => mean (along second y) f) := by
  induction first generalizing x with
  | nil => simp [along, mean_point]
  | cons θ rest ih =>
      simp only [List.cons_append, along, mean_bind]
      apply mean_congr
      intro y
      exact ih y

theorem node_mean_formula (trunk : List Parameters) (m : ℕ) :
    nodeMean trunk m = (m : ℝ) * pathGrowth trunk := by
  unfold nodeMean rootedPath
  rw [mean_bind]
  simp only [along_mean_length, mean_const_mul, uniform_mean_length]
  ring

theorem node_mean_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeMean (trunk ++ [θ]) m = growth θ * nodeMean trunk m := by
  unfold nodeMean rootedPath
  simp only [mean_bind, along_append, along, mean_bind, mean_point,
    channel_mean_length, mean_const_mul]

theorem node_second_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeSecond (trunk ++ [θ]) m =
      growth θ ^ 2 * nodeSecond trunk m + offspringVariance θ * nodeMean trunk m := by
  unfold nodeSecond nodeMean rootedPath
  simp only [mean_bind, along_append, along, mean_bind, mean_point,
    channel_mean_length_sq, mean_add, mean_const_mul]

/-- Formal part of `thm:tree-inverse`. -/
theorem node_variance_step (trunk : List Parameters) (θ : Parameters) (m : ℕ) :
    nodeVariance (trunk ++ [θ]) m =
      growth θ ^ 2 * nodeVariance trunk m + offspringVariance θ * nodeMean trunk m := by
  unfold nodeVariance
  rw [node_second_step, node_mean_step]
  ring

end

end IndelMoments.Tree
