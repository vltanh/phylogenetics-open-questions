import Mathlib

/-! Finite linear observations and proper equidistant cluster weights. -/
namespace TripleGainAllOrders
variable {Row Par : Type*} [Fintype Par]

noncomputable def observe (coeff : Row → Par → ℝ)
    (w : Par → ℝ) (a : Row) : ℝ := by
  classical
  exact ∑ p : Par, coeff a p * w p

def AllPositive (w : Par → ℝ) : Prop :=
  ∀ p, 0 < w p

def Rich (Admissible : (Par → ℝ) → Prop) : Prop :=
  ∀ d : Par → ℝ, ∃ w : Par → ℝ,
    Admissible w ∧ Admissible (fun p => w p + d p)

theorem observe_add (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p + d p) a =
      observe coeff w a + observe coeff d a := by
  classical
  change (∑ p : Par, coeff a p * (w p + d p)) =
    (∑ p : Par, coeff a p * w p) +
      (∑ p : Par, coeff a p * d p)
  simp only [mul_add, Finset.sum_add_distrib]

theorem observe_sub (coeff : Row → Par → ℝ)
    (w d : Par → ℝ) (a : Row) :
    observe coeff (fun p => w p - d p) a =
      observe coeff w a - observe coeff d a := by
  classical
  change (∑ p : Par, coeff a p * (w p - d p)) =
    (∑ p : Par, coeff a p * w p) -
      (∑ p : Par, coeff a p * d p)
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row)
    (Admissible : (Par → ℝ) → Prop) (hrich : Rich Admissible) :
    (∀ w z, Admissible w → Admissible z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  constructor
  · intro h d hd
    obtain ⟨w, hw, hz⟩ := hrich d
    have heq : ∀ a ∈ observed,
        observe coeff w a = observe coeff (fun p => w p + d p) a := by
      intro a ha
      rw [observe_add, hd a ha, add_zero]
    have hsame := h w (fun p => w p + d p) hw hz heq
    funext p
    have hp := congrFun hsame p
    change w p = w p + d p at hp
    change d p = 0
    linarith
  · intro h w z hw hz heq
    have hnull : ∀ a ∈ observed,
        observe coeff (fun p => z p - w p) a = 0 := by
      intro a ha
      rw [observe_sub]
      exact sub_eq_zero.mpr (heq a ha).symm
    have hh := h (fun p => z p - w p) hnull
    funext p
    have hp := congrFun hh p
    change z p - w p = 0 at hp
    linarith

theorem positive_pair :
    Rich (AllPositive (Par := Par)) := by
  intro d
  refine ⟨(fun p => |d p| + 1), ?_, ?_⟩
  · intro p
    positivity
  · intro p
    have hbound : -|d p| ≤ d p := neg_abs_le (d p)
    dsimp [AllPositive]
    linarith

theorem positive_lasso_iff_nullspace
    (coeff : Row → Par → ℝ) (observed : Finset Row) :
    (∀ w z, AllPositive w → AllPositive z →
      (∀ a ∈ observed, observe coeff w a = observe coeff z a) →
      w = z) ↔
    (∀ d : Par → ℝ,
      (∀ a ∈ observed, observe coeff d a = 0) → d = 0) := by
  exact lasso_iff_nullspace coeff observed AllPositive positive_pair

open Finset
noncomputable section
variable {X O : Type*} [Fintype X] [DecidableEq X]

def hierarchy (T : Set (Finset X)) : Prop :=
  (∀ C ∈ T, 2 ≤ C.card ∧ C ≠ univ) ∧
  ∀ C ∈ T, ∀ D ∈ T, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def pattern (T : Set (Finset X)) (x : Finset X → ℝ) : Prop :=
  (∀ C, 0 ≤ x C) ∧ ∀ C, C ∈ T ↔ 0 < x C

def pendant (h : ℝ) (x : Finset X → ℝ) (i : X) :=
  h - ∑ C, if i ∈ C then x C else 0

def feasible (T : Set (Finset X)) (h : ℝ) (x : Finset X → ℝ) : Prop :=
  pattern T x ∧ ∀ i, 0 ≤ pendant h x i

def crossesRow (s C : Finset X) : ℝ :=
  if (s ∩ C).Nonempty ∧ (s \ C).Nonempty then 1 else 0

def cutLength (s : Finset X) (h : ℝ) (x : Finset X → ℝ) :=
  (∑ i ∈ s, pendant h x i) + ∑ C, crossesRow s C * x C

def lossRow (s C : Finset X) : ℝ :=
  ((∑ i ∈ s, if i ∈ C then (1 : ℝ) else 0) - crossesRow s C) / s.card

def slope (A : O → Finset X) (d : Finset X → ℝ) (c : ℝ) : Prop :=
  ∀ o, observe (fun j => lossRow (A j)) d o = c

def agreeAt (A : O → Finset X) (h g : ℝ) (x y : Finset X → ℝ) : Prop :=
  ∀ o, cutLength (A o) h x = cutLength (A o) g y

def collides (A : O → Finset X) (T U : Set (Finset X)) : Prop :=
  ∃ h g x y, feasible T h x ∧ feasible U g y ∧ agreeAt A h g x y

def corrals (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ U, hierarchy U → collides A T U → T ⊆ U

def determines (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ U, hierarchy U → collides A T U → U = T

def weightsUnique (A : O → Finset X) (T : Set (Finset X)) : Prop :=
  ∀ h g x y, feasible T h x → feasible T g y → agreeAt A h g x y → h = g ∧ x = y

def competitor (T : Set (Finset X)) (d : Finset X → ℝ) : Set (Finset X) :=
  {C | d C < 0 ∨ (d C = 0 ∧ C ∈ T)}

def allowed (T : Set (Finset X)) (d : Finset X → ℝ) : Prop :=
  (∀ C, 0 < d C → C ∈ T) ∧ hierarchy (competitor T d)

def realize (T : Set (Finset X)) (d : Finset X → ℝ) (C : Finset X) : ℝ :=
  by classical exact if C ∈ T then (if 0 < d C then d C else 1) else 0

omit [DecidableEq X] in
theorem hierarchy_sub (T U : Set (Finset X)) (h : hierarchy U) (hs : T ⊆ U) :
    hierarchy T := by
  exact ⟨fun C hc => h.1 C (hs hc),fun C hc D hd => h.2 C (hs hc) D (hs hd)⟩

theorem cut_formula (s : Finset X) (hs : s.Nonempty) (h : ℝ) (x : Finset X → ℝ) :
    cutLength s h x = s.card * (h - observe lossRow x s) := by
  classical
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  unfold cutLength pendant observe
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s:=s),Finset.sum_const,nsmul_eq_mul,
    mul_sub,Finset.mul_sum]
  have he : (∑ C : Finset X, (s.card:ℝ)*(lossRow s C*x C)) =
      (∑ C : Finset X, ∑ i ∈ s, if i ∈ C then x C else 0) -
      ∑ C, crossesRow s C*x C := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C _
    unfold lossRow
    rw [← mul_assoc,mul_div_cancel₀ _ hc,sub_mul,Finset.sum_mul]
    simp [ite_mul]
  rw [he]
  ring

theorem rows_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (h g : ℝ) (x y : Finset X → ℝ) :
    agreeAt A h g x y ↔ slope A (x-y) (h-g) := by
  unfold agreeAt slope
  apply forall_congr'
  intro o
  rw [cut_formula _ (hn o),cut_formula _ (hn o)]
  have hc : ((A o).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hn o)).ne'
  rw [mul_right_inj' hc]
  change h - observe lossRow x (A o) = g - observe lossRow y (A o) ↔
    observe lossRow (fun C => x C - y C) (A o) = h-g
  rw [observe_sub]
  constructor <;> intro <;> linarith

theorem lift_pair (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T U : Set (Finset X)) (x y : Finset X → ℝ) (hx : pattern T x) (hy : pattern U y)
    (c : ℝ) (hd : slope A (x-y) c) :
    ∃ h g, feasible T h x ∧ feasible U g y ∧ agreeAt A h g x y ∧ h-g=c := by
  let L := ∑ C, |x C|
  let R := ∑ C, |y C|
  have hL : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hi (z : Finset X → ℝ) (i : X) :
      (∑ C, if i ∈ C then z C else 0) ≤ ∑ C, |z C| :=
    sum_le_sum fun C _ => by split; exact le_abs_self _; exact abs_nonneg _
  refine ⟨L+R+|c|+c,L+R+|c|,⟨hx,?_⟩,⟨hy,?_⟩,?_,by ring⟩
  · intro i
    unfold pendant
    have h : (∑ C, if i ∈ C then x C else 0) ≤ L := hi x i
    linarith [neg_abs_le c]
  · intro i
    unfold pendant
    have h : (∑ C, if i ∈ C then y C else 0) ≤ R := hi y i
    linarith [abs_nonneg c]
  · rw [rows_iff A hn,show L+R+|c|+c-(L+R+|c|)=c by ring]
    exact hd

omit [DecidableEq X] in
theorem extract_sign (T U : Set (Finset X)) (hu : hierarchy U)
    (x y : Finset X → ℝ) (hx : pattern T x) (hy : pattern U y) :
    allowed T (x-y) ∧ competitor T (x-y) ⊆ U := by
  have hs : competitor T (x-y) ⊆ U := by
    intro C hC
    apply (hy.2 C).mpr
    rcases hC with h | ⟨h,hT⟩
    · simp only [Pi.sub_apply] at h
      linarith [hx.1 C]
    · simp only [Pi.sub_apply] at h
      linarith [(hx.2 C).mp hT]
  refine ⟨⟨?_,hierarchy_sub _ _ hu hs⟩,hs⟩
  intro C h
  apply (hx.2 C).mpr
  simp only [Pi.sub_apply] at h
  linarith [hy.1 C]

omit [DecidableEq X] in
theorem realize_sign (T : Set (Finset X)) (d : Finset X → ℝ) (ha : allowed T d) :
    pattern T (realize T d) ∧ pattern (competitor T d) (realize T d - d) := by
  classical
  have hz (C : Finset X) (h : C ∉ T) := not_lt.mp (mt (ha.1 C) h)
  constructor
  · constructor <;> intro C <;> by_cases h : C ∈ T <;> simp [realize,h]
    all_goals split <;> linarith
  · constructor <;> intro C <;> by_cases h : C ∈ T <;> simp [realize,competitor,h]
    · split <;> linarith
    · exact hz C h
    · rw [← le_iff_lt_or_eq]
      split <;> constructor <;> intro <;> linarith

theorem sign_collision (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (d : Finset X → ℝ) (c : ℝ) (ha : allowed T d)
    (he : slope A d c) : collides A T (competitor T d) := by
  obtain ⟨hx,hy⟩ := realize_sign T d ha
  have hd : slope A (realize T d - (realize T d - d)) c := by
    rw [sub_sub_cancel]
    exact he
  obtain ⟨h,g,hu,hv,hg,_⟩ := lift_pair A hn T _ _ _ hx hy c hd
  exact ⟨h,g,_,_,hu,hv,hg⟩

theorem corral_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) :
    corrals A T ↔ ∀ d c, allowed T d → slope A d c → ∀ C, d C ≤ 0 := by
  constructor
  · intro h d c ha he C
    by_contra! hp
    have hmem := h _ ha.2 (sign_collision A hn T d c ha he) (ha.1 C hp)
    rcases hmem with hu|⟨hu,_⟩ <;> linarith
  · rintro h U hu ⟨f,g,x,y,hx,hy,he⟩ C hC
    have hb := (extract_sign T U hu x y hx.1 hy.1).1
    have hd := h _ _ hb ((rows_iff A hn f g x y).mp he) C
    apply (hy.1.2 C).mpr
    simp only [Pi.sub_apply] at hd
    linarith [(hx.1.2 C).mp hC]

theorem corral_weights [Nonempty O] (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) (h : corrals A T) : weightsUnique A T := by
  intro f g x y hx hy he
  have hs := (rows_iff A hn f g x y).mp he
  have hr := (rows_iff A hn g f y x).mp (fun o => (he o).symm)
  have hl := (corral_iff A hn T).mp h _ _ (extract_sign T T ht x y hx.1 hy.1).1 hs
  have hu := (corral_iff A hn T).mp h _ _ (extract_sign T T ht y x hy.1 hx.1).1 hr
  have hxy : x=y := by
    funext C
    exact le_antisymm (sub_nonpos.mp (hl C)) (sub_nonpos.mp (hu C))
  obtain ⟨o⟩ := ‹Nonempty O›
  have hc := hs o
  rw [hxy,sub_self] at hc
  simp [observe] at hc
  exact ⟨by linarith,hxy⟩

theorem topology_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) :
    determines A T ↔ ∀ d c, allowed T d → slope A d c → d = 0 := by
  constructor
  · intro h d c ha he
    have hw : corrals A T := fun U hu hcol => (h U hu hcol).symm.subset
    have hle := (corral_iff A hn T).mp hw d c ha he
    have hc := h _ ha.2 (sign_collision A hn T d c ha he)
    have hneg : allowed T (-d) := by
      constructor
      · intro C hC
        rw [← hc]
        exact Or.inl (neg_pos.mp hC)
      · apply hierarchy_sub _ _ ht
        intro C hC
        rcases hC with hC|⟨_,hT⟩
        · exact (not_lt.mpr (hle C) (neg_neg_iff_pos.mp hC)).elim
        · exact hT
    have hs : slope A (-d) (-c) := by
      intro o
      rw [← he o]
      simp [observe,Finset.sum_neg_distrib]
    have hge := (corral_iff A hn T).mp hw _ _ hneg hs
    funext C
    exact le_antisymm (hle C) (neg_nonpos.mp (hge C))
  · rintro h U hu ⟨f,g,x,y,hx,hy,he⟩
    have heq := sub_eq_zero.mp (h _ _ (extract_sign T U hu x y hx.1 hy.1).1
      ((rows_iff A hn f g x y).mp he))
    ext C
    rw [hx.1.2 C,hy.1.2 C,heq]

theorem strong_iff [Nonempty O] (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) (ht : hierarchy T) :
    (determines A T ∧ weightsUnique A T) ↔ determines A T := by
  exact ⟨And.left,fun h => ⟨h,corral_weights A hn T ht
    (fun U hu hcol => (h U hu hcol).symm.subset)⟩⟩

theorem weights_iff (A : O → Finset X) (hn : ∀ o, (A o).Nonempty)
    (T : Set (Finset X)) :
    weightsUnique A T ↔ ∀ d c, (∀ C ∉ T, d C = 0) → slope A d c → d = 0 ∧ c = 0 := by
  classical
  constructor
  · intro h d c hs he
    let x : Finset X → ℝ := fun C => if C ∈ T then |d C| + 1 else 0
    have hx : pattern T x := by
      constructor <;> intro C <;> by_cases hC : C ∈ T <;> simp [x,hC] <;> positivity
    have hy : pattern T (x-d) := by
      have hi (C : Finset X) (hc : C ∈ T) : 0 < (x-d) C := by
        simp only [Pi.sub_apply,x,ite_eq_left hc]
        linarith [le_abs_self (d C)]
      constructor
      · intro C
        by_cases hC : C ∈ T
        · exact (hi C hC).le
        · simp [x,hC,hs C hC]
      · intro C
        constructor
        · exact hi C
        · intro h₁
          by_contra hC
          simp [x,hC,hs C hC] at h₁
    have hh : slope A (x-(x-d)) c := by rw [sub_sub_cancel]; exact he
    obtain ⟨f,g,hu,hv,hg,hc⟩ := lift_pair A hn T T x (x-d) hx hy c hh
    obtain ⟨e,f'⟩ := h f g x (x-d) hu hv hg
    rw [← hc,e,sub_self]
    exact ⟨by rw [← sub_sub_cancel x d,← f',sub_self],rfl⟩
  · intro h f g x y hx hy he
    have h₀ (C : Finset X) (hc : C ∉ T) : (x-y) C = 0 := by
      have h₁ := not_lt.mp (mt (hx.1.2 C).mpr hc)
      have h₂ := not_lt.mp (mt (hy.1.2 C).mpr hc)
      simp only [Pi.sub_apply]
      linarith [hx.1.1 C,hy.1.1 C]
    obtain ⟨e,f'⟩ := h _ _ h₀ ((rows_iff A hn f g x y).mp he)
    exact ⟨sub_eq_zero.mp f',sub_eq_zero.mp e⟩

end

end TripleGainAllOrders
