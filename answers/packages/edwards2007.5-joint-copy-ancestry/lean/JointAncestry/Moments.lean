module

public import JointAncestry.Laws

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem transmit_spin {S : Type*} (g : Genome S) (u : Routing S)
    (b : S → Bool) (i : S) :
    spin (transmit g u b i) = spin ((u i).bind g) * signBit (b i) := by
  unfold transmit
  cases (u i).bind g with
  | none => simp [spin]
  | some z => cases z <;> cases h : b i <;> norm_num [spin,signBit]

private theorem unmutated {S : Type*} [Fintype S] (p : Law (Genome S)) (x y : Option S) :
    avg p (fun g => spin (x.bind g) * spin (y.bind g)) = extendPair (pair p) x y := by
  cases x <;> cases y <;> simp [spin,avg,pair,extendPair]

theorem pair_step {S : Type*} [Fintype S] (p : Law (Genome S))
    (r : Law (Routing S)) (m : Law (S → Bool)) (q : ℝ) (h : mutation m q)
    (i j : S) :
    pair (offspring p r m) i j = update q r (pair p) i j := by
  have aux : ∀ (g : Genome S) (u : Routing S),
      avg m (fun b => spin (transmit g u b i) * spin (transmit g u b j)) =
      attenuation q i j * (spin ((u i).bind g) * spin ((u j).bind g)) := by
    intro g u
    rw [← h,mul_comm _ (spin _ * spin _),← avg_scale]
    exact avg_eq m (fun b _ => by rw [transmit_spin,transmit_spin]; ring)
  unfold pair offspring update
  simp only [avg_bind,avg_push,aux,avg_scale]
  rw [avg_swap p r (fun g u => spin ((u i).bind g) * spin ((u j).bind g))]
  simp only [unmutated]
  rfl

theorem pair_recursion {S : Type*} [Fintype S] (p : Law (Genome S))
    (m : Law (S → Bool)) (q : ℝ) (h : mutation m q)
    (t : List (Law (Routing S))) :
    pair (census p m t) = moments q (pair p) t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    funext i j
    rw [census,pair_step _ r m q h,ih,moments]

private theorem atten_ok {S : Type*} {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (i j : S) :
    0 ≤ attenuation q i j ∧ attenuation q i j ≤ 1 := by
  unfold attenuation
  split <;> simp_all

theorem moments_bounded {S : Type*} [Fintype S] (q : ℝ) (h : 0 ≤ q) (u : q ≤ 1)
    (M : S → S → ℝ) (hm : bounded M) (t : List (Law (Routing S))) :
    bounded (moments q M t) := by
  induction t with
  | nil => exact hm
  | cons r t ih =>
    intro i j
    let f := fun v : Routing S => extendPair (moments q M t) (v i) (v j)
    have hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1 := by
      intro v
      dsimp [f]
      cases v i <;> cases v j <;> simp [extendPair,ih _ _]
    have lo : 0 ≤ avg r f :=
      (avg_const r 0).symm.le.trans (avg_mono r fun v _ => (hf v).1)
    have hi : avg r f ≤ 1 :=
      le_trans (avg_mono r fun v _ => (hf v).2) (avg_const r 1).le
    obtain ⟨a,b⟩ := atten_ok h u i j
    exact ⟨mul_nonneg a lo,(mul_le_of_le_one_left lo b).trans hi⟩


end JointAncestry
end
