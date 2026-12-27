module

public import JointGall.Triples
public import JointGall.Bounds

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

lemma average_step {a b x y z w d t : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (near : |a - b| ≤ d)
    (left : x - z ≤ t) (right : y - w ≤ t) :
    a*x + (1-a)*y - (b*z + (1-b)*w) ≤ t + d := by
  have u := mul_le_mul_of_nonneg_left left ha.1
  have v := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ha.2)
  have e : |z-w| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,hw.1,hw.2]
  have h : (a-b)*(z-w) ≤ d :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans (by simpa using near)))
  linarith only [u,v,h]

lemma average_distance {I : Type*} (p s : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (coins : List I) (d : ℝ) (near : ∀ i, |p i - s i| ≤ d)
    (f : List Bool → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    average p coins f - average s coins f ≤ coins.length*d := by
  induction coins generalizing f with
  | nil => simp [average]
  | cons i l ih =>
    rw [average,average,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact average_step (hp i)
      (average_unit s hs l _ (fun b => hf (true :: b)))
      (average_unit s hs l _ (fun b => hf (false :: b)))
      (near i) (ih _ (fun b => hf (true :: b))) (ih _ (fun b => hf (false :: b)))

theorem triplet_distance {I E : Type*} (p s : I → ℝ) (q : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (d : ℝ) (near : ∀ i, |p i - s i| ≤ d)
    (coins : List I) (paths : List Bool → List (Encounter E)) (u : Fin 3) :
    |triplet p q coins paths u - triplet s q coins paths u| ≤ coins.length*d := by
  have hf (b) := routed_unit q hq u (paths b)
  rw [abs_sub_le_iff]
  exact ⟨average_distance p s hp hs coins d near _ hf,
    average_distance s p hs hp coins d (fun i => by rw [abs_sub_comm]; exact near i) _ hf⟩

theorem grid_log_score {T I E : Type*} [Fintype T] (c : T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (p s : I → ℝ) (q : E → ℝ) (eps d : ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (hε : eps ∈ Set.Ioc (0:ℝ) 1)
    (hd : 0 ≤ d) (near : ∀ i, |p i - s i| ≤ d) (coins : List I)
    (paths : T → List Bool → List (Encounter E)) (out : T → Fin 3) :
    |logScore c (fun t => smooth eps (triplet p q coins (paths t) (out t))) -
      logScore c (fun t => smooth eps (triplet s q coins (paths t) (out t)))| ≤
      (∑ t, c t) * ((1-eps)*(3*(coins.length*d))/eps) := by
  apply total_smoothed_log_gap _ _ _ _ hc
  intro t
  have x := ((triplet_distribution p q hp hq coins (paths t)).1 (out t)).1
  have y := ((triplet_distribution s q hs hq coins (paths t)).1 (out t)).1
  have diff := abs_sub_le_iff.mp (triplet_distance p s q hp hs hq d near coins (paths t) (out t))
  have m : 0 ≤ 3*(coins.length*d) := by positivity
  rw [abs_sub_le_iff]
  exact ⟨log_smoothing x y m hε (by linarith only [diff.1]),
    log_smoothing y x m hε (by linarith only [diff.2])⟩

end JointGallProof
