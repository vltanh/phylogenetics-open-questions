import IndelMoments.TreeChannel

namespace IndelMoments.Tree

noncomputable section

def offspringLaw (θ : Parameters) : Law ℕ :=
  bind (bernoulliLaw θ.survival) fun d =>
    mapped (bernoulliLaw θ.insertion) fun b =>
      (if d then 1 else 0) + (if b then 1 else 0)

def lengthChannel (θ : Parameters) : ℕ → Law ℕ
  | 0 => point 0
  | n + 1 => bind (offspringLaw θ) fun a =>
      mapped (lengthChannel θ n) fun b => a + b

def lengthAlong : List Parameters → ℕ → Law ℕ
  | [], n => point n
  | θ :: rest, n => bind (lengthChannel θ n) (lengthAlong rest)

def rootedPath (path : List Parameters) (m : ℕ) : Law (List Bool) :=
  bind (uniformString m) (along path)

theorem uniform_mass (n : ℕ) : mean (uniformString n) (fun _ => 1) = 1 := by
  induction n with
  | zero => exact mean_point _ _
  | succ n ih =>
      simp [uniformString, mean_bind, mean_mapped, ih, mean_bernoulli]

theorem uniform_append (n m : ℕ) (f : List Bool → ℝ) :
    mean (uniformString n) (fun x => mean (uniformString m) (fun y => f (x ++ y))) =
      mean (uniformString (n + m)) f := by
  induction n generalizing f with
  | zero => simp [uniformString, mean_point]
  | succ n ih =>
      rw [Nat.succ_add]
      simp only [uniformString, mean_bind, mean_mapped, List.cons_append]
      apply mean_congr
      intro x
      exact ih (fun xs => f (x :: xs))

/-- Uniform input letters remain uniform conditional on the emitted length.
The one-site identity is a direct sum of all actual emitted chunks. -/
theorem uniform_site (θ : Parameters) (f : List Bool → ℝ) :
    mean (bernoulliLaw (1 / 2)) (fun x => mean (siteLaw θ x) f) =
      mean (offspringLaw θ) (fun n => mean (uniformString n) f) := by
  simp [siteLaw, offspringLaw, uniformString, mean_bind, mean_mapped,
    mean_point, mean_bernoulli]
  ring

theorem uniform_channel (θ : Parameters) (n : ℕ) (f : List Bool → ℝ) :
    mean (uniformString n) (fun x => mean (channel θ x) f) =
      mean (lengthChannel θ n) (fun m => mean (uniformString m) f) := by
  induction n generalizing f with
  | zero => simp [uniformString, channel, lengthChannel, mean_point]
  | succ n ih =>
      simp only [uniformString, mean_bind, mean_mapped, channel]
      have hinner (x : Bool) :
          mean (uniformString n) (fun xs => mean (siteLaw θ x) (fun a =>
            mean (channel θ xs) (fun b => f (a ++ b)))) =
          mean (siteLaw θ x) (fun a => mean (lengthChannel θ n) (fun m =>
            mean (uniformString m) (fun b => f (a ++ b)))) := by
        rw [mean_swap]
        apply mean_congr
        intro a
        exact ih (fun b => f (a ++ b))
      simp_rw [hinner]
      calc
        mean (bernoulliLaw (1 / 2)) (fun x =>
            mean (siteLaw θ x) (fun a => mean (lengthChannel θ n) (fun m =>
              mean (uniformString m) (fun b => f (a ++ b))))) =
          mean (lengthChannel θ n) (fun m =>
            mean (bernoulliLaw (1 / 2)) (fun x =>
              mean (siteLaw θ x) (fun a =>
                mean (uniformString m) (fun b => f (a ++ b))))) := by
          simp_rw [mean_swap (siteLaw θ _) (lengthChannel θ n)]
          exact mean_swap _ _ _
        _ = mean (lengthChannel θ n) (fun m =>
            mean (offspringLaw θ) (fun a =>
              mean (uniformString (a + m)) f)) := by
          apply mean_congr
          intro m
          rw [uniform_site]
          apply mean_congr
          intro a
          exact uniform_append a m f
        _ = mean (lengthChannel θ (n + 1)) (fun m => mean (uniformString m) f) := by
          rw [mean_swap]
          simp only [lengthChannel, mean_bind, mean_mapped]

theorem uniform_along (path : List Parameters) (n : ℕ) (f : List Bool → ℝ) :
    mean (rootedPath path n) f =
      mean (lengthAlong path n) (fun m => mean (uniformString m) f) := by
  unfold rootedPath
  rw [mean_bind]
  induction path generalizing n with
  | nil => simp [along, lengthAlong, mean_point]
  | cons θ rest ih =>
      simp only [along, mean_bind]
      rw [uniform_channel]
      simp_rw [ih]
      simp only [lengthAlong, mean_bind]

theorem sign_cons (x : Bool) (xs : List Bool) :
    signStat (x :: xs) = IndelMoments.sign x + signStat xs := by
  simp [signStat]

theorem uniform_sign_step (n : ℕ) (f : ℝ → ℝ) :
    mean (uniformString (n + 1)) (fun x => f (signStat x)) =
      mean (uniformString n) (fun x =>
        (f (1 + signStat x) + f (-1 + signStat x)) / 2) := by
  simp only [uniformString, mean_bind, mean_mapped, sign_cons]
  rw [mean_swap]
  apply mean_congr
  intro x
  simp [mean_bernoulli, IndelMoments.sign]
  ring

theorem uniform_mean_sign (n : ℕ) : mean (uniformString n) signStat = 0 := by
  induction n with
  | zero => simp [uniformString, mean_point, signStat]
  | succ n ih =>
      rw [uniform_sign_step n (fun t => t)]
      have he (x : List Bool) : ((1 + signStat x) + (-1 + signStat x)) / 2 =
          signStat x := by ring
      rw [mean_congr _ he, ih]

theorem uniform_mean_sign_sq (n : ℕ) :
    mean (uniformString n) (fun x => signStat x ^ 2) = n := by
  induction n with
  | zero => simp [uniformString, mean_point, signStat]
  | succ n ih =>
      rw [uniform_sign_step]
      have he (x : List Bool) : ((1 + signStat x) ^ 2 + (-1 + signStat x) ^ 2) / 2 =
          signStat x ^ 2 + 1 := by ring
      rw [mean_congr _ he, mean_add, ih, mean_const _ (uniform_mass n)]
      norm_num

theorem uniform_mean_sign_fourth (n : ℕ) :
    mean (uniformString n) (fun x => signStat x ^ 4) = 3 * (n : ℝ) ^ 2 - 2 * n := by
  induction n with
  | zero => simp [uniformString, mean_point, signStat]
  | succ n ih =>
      rw [uniform_sign_step]
      have he (x : List Bool) : ((1 + signStat x) ^ 4 + (-1 + signStat x) ^ 4) / 2 =
          signStat x ^ 4 + 6 * signStat x ^ 2 + 1 := by ring
      rw [mean_congr _ he]
      simp only [mean_add, mean_const_mul, ih, uniform_mean_sign_sq,
        mean_const _ (uniform_mass n)]
      push_cast
      ring

theorem uniform_length_pull (n : ℕ) (f : List Bool → ℝ) :
    mean (uniformString n) (fun x => lengthStat x * f x) =
      (n : ℝ) * mean (uniformString n) f := by
  induction n generalizing f with
  | zero => simp [uniformString, mean_point, lengthStat]
  | succ n ih =>
      simp only [uniformString, mean_bind, mean_mapped]
      have he (x : Bool) (xs : List Bool) :
          lengthStat (x :: xs) * f (x :: xs) =
            lengthStat xs * f (x :: xs) + f (x :: xs) := by
        simp [lengthStat] <;> ring
      simp_rw [he, mean_add, ih]
      simp only [mean_add, mean_const_mul]
      push_cast
      ring

theorem uniform_mean_length (n : ℕ) : mean (uniformString n) lengthStat = n := by
  simpa [uniform_mass] using uniform_length_pull n (fun _ => 1)

theorem uniform_mean_length_sq (n : ℕ) :
    mean (uniformString n) (fun x => lengthStat x ^ 2) = (n : ℝ) ^ 2 := by
  simpa [pow_two, uniform_mean_length] using uniform_length_pull n lengthStat

theorem uniform_mean_length_sign_sq (n : ℕ) :
    mean (uniformString n) (fun x => lengthStat x * signStat x ^ 2) = (n : ℝ) ^ 2 := by
  rw [uniform_length_pull, uniform_mean_sign_sq]
  ring

theorem uniform_mean_pair (n : ℕ) : mean (uniformString n) pairStat = 0 := by
  unfold pairStat
  rw [mean_div, mean_sub, uniform_mean_sign_sq, uniform_mean_length]
  ring

theorem uniform_mean_pair_sq (n : ℕ) :
    mean (uniformString n) (fun x => pairStat x ^ 2) =
      ((n : ℝ) ^ 2 - n) / 2 := by
  have he (x : List Bool) : pairStat x ^ 2 =
      (signStat x ^ 4 - 2 * (lengthStat x * signStat x ^ 2) + lengthStat x ^ 2) / 4 := by
    unfold pairStat
    ring
  rw [mean_congr _ he]
  simp only [mean_div, mean_add, mean_sub, mean_const_mul,
    uniform_mean_sign_fourth, uniform_mean_length_sign_sq, uniform_mean_length_sq]
  ring

end

end IndelMoments.Tree
