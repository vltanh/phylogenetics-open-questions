module

public import IndependentSwitching.Local
public import IndependentSwitching.QuartetDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem uniformMean_prod (v : I × J → ℝ) :
    uniformMean v = uniformMean (fun i => uniformMean (fun j => v (i,j))) := by
  simp only [uniformMean,uniformWeight_prod,Fintype.sum_prod_type,← Finset.mul_sum,mul_assoc]

theorem strict_sign_average [Nonempty I] (f : I → ℝ)
    (hp : ∃ i, 0 < f i) (hn : ∃ i, f i < 0) :
    |uniformMean f| < uniformMean (fun i => |f i|) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  apply abs_lt.mpr
  constructor
  · have h := uniformMean_lt (fun t => -f t) (fun t => |f t|) (fun t => neg_le_abs _)
      ⟨i,by rw [abs_of_pos hi]; linarith⟩
    simpa only [uniformMean,Finset.sum_neg_distrib,mul_neg,neg_lt] using h
  · exact uniformMean_lt f _ (fun t => le_abs_self _) ⟨j,by rw [abs_of_neg hj]; linarith⟩

theorem shared_ascent (f g : Bool → ℝ) (u v : Bool → ℝ)
    (h : (∃ x y, ∀ b, u b = x ∧ v b = y) ∨
      (∃ l, ∀ b, u b = l * f b ∧ v b = l * g b)) :
    uniformMean f * uniformMean v - uniformMean g * uniformMean u =
      uniformMean (fun b => f b * v b - g b * u b) := by
  rcases h with ⟨x,y,h⟩|⟨l,h⟩
  · have hu : u = fun _ => x := funext (fun b => (h b).1)
    have hv : v = fun _ => y := funext (fun b => (h b).2)
    rw [hu,hv,uniformMean_const,uniformMean_const,uniformMean_sub]
    simp only [mul_comm _ y,mul_comm _ x,uniformMean_mul]
  · have hu : u = fun b => l*f b := funext (fun b => (h b).1)
    have hv : v = fun b => l*g b := funext (fun b => (h b).2)
    have hz (b : Bool) : f b * (l*g b) - g b * (l*f b) = 0 := by ring
    rw [hu,hv,uniformMean_mul,uniformMean_mul]
    simp only [hz,uniformMean_const]
    ring

theorem determinant_average [Nonempty I] (f g : Bool → ℝ) (u v : I × Bool → ℝ)
    (h : ∀ j, (∃ x y, ∀ b, u (j,b) = x ∧ v (j,b) = y) ∨
      (∃ l, ∀ b, u (j,b) = l * f b ∧ v (j,b) = l * g b)) :
    uniformMean (fun i : I × Bool => f i.2) * uniformMean v -
      uniformMean (fun i : I × Bool => g i.2) * uniformMean u =
      uniformMean (fun i => f i.2 * v i - g i.2 * u i) := by
  rw [uniformMean_prod,uniformMean_prod v,uniformMean_prod (fun i : I × Bool => g i.2),
    uniformMean_prod u,uniformMean_prod (fun i : I × Bool => f i.2 * v i - g i.2 * u i)]
  simp only [uniformMean_const]
  rw [← uniformMean_mul,← uniformMean_mul,← uniformMean_sub]
  exact congrArg uniformMean (funext (fun j =>
    shared_ascent f g (fun b => u (j,b)) (fun b => v (j,b)) (h j)))

end

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

/-- `lem:quartet` The binary four-leaf moment is the sum of a pair product and an absolute difference. -/
theorem quartet_identity (a : A) (Q : Quartet S) (P : (X → A) → ℝ)
    (h : quartetPaths a Q P) :
    quartetScore a Q P = pairScore a Q.xz P * pairScore a Q.yw P + |crossDifference a Q P| := by
  obtain ⟨u,v,s,t,d,hu,hv,hs,ht,hd,hd',hQ,h⟩ := h
  have hlt : 0 ≤ u*v*s*t * (1-d*d) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]))
  rw [hQ,crossDifference]
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩|⟨h₁,h₂,h₃,h₄,h₅,h₆⟩|⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ <;>
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
  · rw [abs_of_nonneg (by linarith)]
    ring
  · rw [show u*d*v*(s*d*t) - v*d*s*(u*d*t) = 0 by ring, abs_zero]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring

/-- `lem:quartet` A crossing gives a strict four-leaf inequality. -/
theorem crossing_quartet (a : A) (P : (X → A) → ℝ) (h : crossing (S := S) a P) :
    ∃ Q : Quartet S, pairScore a Q.xz P * pairScore a Q.yw P + |crossDifference a Q P| <
      quartetScore a Q P := by
  obtain ⟨Q,n,hn,R,hP,hR,⟨f,g,c,hf,hj⟩,hp,hm⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r := fun i => (R i).mass
  have hv (k : ActivePair S) : pairScore a k P =
      uniformMean (fun i => pairScore a k (r i)) := by
    rw [funext hP]
    exact averaged_score k r
  have hx (i : Fin n × Bool) : pairScore a Q.xy (r i) = f i.2 := (hf i).1
  have hy (i : Fin n × Bool) : pairScore a Q.yz (r i) = g i.2 := (hf i).2.1
  have hz (i : Fin n × Bool) : pairScore a Q.xz (r i) = c := (hf i).2.2
  have hd : crossDifference a Q P = uniformMean (fun i => crossDifference a Q (r i)) := by
    simp only [crossDifference,hv,hx,hy]
    exact determinant_average f g (fun i => pairScore a Q.xw (r i))
      (fun i => pairScore a Q.zw (r i)) hj
  have hq : quartetScore a Q P = uniformMean (fun i => quartetScore a Q (r i)) := by
    rw [funext hP]
    exact uniformMean_test r _
  have hq' (i : Fin n × Bool) := quartet_identity a Q (r i) (hR i)
  refine ⟨Q,?_⟩
  rw [hv,hv,hd,hq]
  simp only [hq',hz,uniformMean_const,uniformMean_add,uniformMean_mul]
  exact add_lt_add_right (strict_sign_average _ hp hm) _

/-- `thm:binaryfamily` The binary local and crossing alternatives exclude a half-rate competitor. -/
theorem binary_identification (hk : Fintype.card A = 2) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (ht : quartetLaw (D θ.1) θ.2.1) (hu : binaryGeometry (D φ.1) φ.2.1 φ.2.2)
    (n : ℕ) (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  have hk' : 1 < Fintype.card A := by omega
  obtain ⟨hw,e,he⟩ := pure_comparison hk' D θ φ hp n hb h
  apply nonhalf_equality hk' D pick m hd θ φ hp _ hw
  intro i hi
  rcases hu ⟨i,hi⟩ with ⟨hs,hl⟩|⟨x,hx⟩
  · obtain ⟨_,hn,ho⟩ := hd.2 θ.1
    exact local_obstruction hk' _ _ _ _ _ pick hn ho hs hl e he
  obtain ⟨b,rfl⟩ := e.surjective x
  rw [← he] at hx
  obtain ⟨Q,hQ⟩ := crossing_quartet a _ hx
  exact hQ.ne (quartet_identity a Q _ (ht b Q)).symm

theorem spinStar_value (u v w x y z : ℝ) :
    spinStar u v w x y z = (1 + u*v*x*y + v*w*y*z + u*w*x*z) / 8 := by
  unfold spinStar
  ring

/-- `lem:collapse` Averaging a short binary attachment gives a single positive tripod. -/
theorem spin_collapse (u v w r : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (hr : 0 < r) (hr' : r < 1) (hv : 0 < v) (hv' : v ≤ r^2) :
    0 < u*r ∧ u*r < 1 ∧ 0 < w*r ∧ w*r < 1 ∧
    0 < v * (1+r^2)/(2*r) ∧ v * (1+r^2)/(2*r) < 1 ∧
    ∀ x y z, (spinStar u v (w*r^2) x y z + spinStar (u*r^2) v w x y z)/2 =
      spinStar (u*r) (v*(1+r^2)/(2*r)) (w*r) x y z := by
  have hr₂ : r^2 < 1 := pow_lt_one₀ hr.le hr' (by decide)
  have hl : r^2 < r := by nlinarith
  refine ⟨by positivity,(mul_le_of_le_one_left hr.le hu').trans_lt hr',
    by positivity,(mul_le_of_le_one_left hr.le hw').trans_lt hr',by positivity,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 2*r)).mpr
    linarith [mul_lt_mul_of_pos_left (show 1+r^2 < 2 by linarith) hv]
  · intro x y z
    simp only [spinStar_value]
    field_simp
    ring

end IndependentSwitching
