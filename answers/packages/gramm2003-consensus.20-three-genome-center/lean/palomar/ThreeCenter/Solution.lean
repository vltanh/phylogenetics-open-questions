import ThreeCenter.Defs

open ThreeCenter
open scoped BigOperators
namespace ThreeCenterChallenge

set_option maxHeartbeats 2000000

theorem edge_identity (w : ℤ) (x : Bool) (h0 : 0 ≤ w) (h3 : w ≤ 3) :
    loss w x = 2 * chosen x - bonus w + slack w x := by
  interval_cases w <;> cases x <;> norm_num [loss, chosen, bonus, slack]

theorem slack_nonneg (w : ℤ) (x : Bool) (h0 : 0 ≤ w) (h3 : w ≤ 3) :
    0 ≤ slack w x := by
  interval_cases w <;> cases x <;> norm_num [slack, bonus]

theorem slack_zero_iff (w : ℤ) (x : Bool) (h0 : 0 ≤ w) (h3 : w ≤ 3) :
    slack w x = 0 ↔ (x = true → 0 < w) ∧ (1 < w → x = true) := by
  interval_cases w <;> cases x <;> norm_num [slack, bonus]

theorem total_identity {E : Type*} (U : Finset E) (w : E → ℤ) (x : E → Bool)
    (h0 : ∀ e, 0 ≤ w e) (h3 : ∀ e, w e ≤ 3) :
    (∑ e ∈ U, loss (w e) (x e)) =
      2 * (∑ e ∈ U, chosen (x e)) - (∑ e ∈ U, bonus (w e)) +
        (∑ e ∈ U, slack (w e) (x e)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    simp only [Finset.sum_insert ha]
    have he := edge_identity (w a) (x a) (h0 a) (h3 a)
    linarith

theorem saturation_iff {E : Type*} (U : Finset E) (w : E → ℤ) (x : E → Bool)
    (h0 : ∀ e, 0 ≤ w e) (h3 : ∀ e, w e ≤ 3) :
    ((∑ e ∈ U, loss (w e) (x e)) ≤
      2 * (∑ e ∈ U, chosen (x e)) - (∑ e ∈ U, bonus (w e))) ↔
      ∀ e ∈ U, (x e = true → 0 < w e) ∧ (1 < w e → x e = true) := by
  classical
  rw [total_identity U w x h0 h3]
  constructor
  · intro h e he
    have hl : slack (w e) (x e) ≤ ∑ b ∈ U, slack (w b) (x b) :=
      Finset.single_le_sum
        (f := fun b => slack (w b) (x b))
        (fun b _ => slack_nonneg (w b) (x b) (h0 b) (h3 b)) he
    have hn := slack_nonneg (w e) (x e) (h0 e) (h3 e)
    exact (slack_zero_iff (w e) (x e) (h0 e) (h3 e)).mp (by linarith)
  · intro h
    have hz : (∑ e ∈ U, slack (w e) (x e)) = 0 :=
      Finset.sum_eq_zero (fun e he =>
        (slack_zero_iff (w e) (x e) (h0 e) (h3 e)).mpr (h e he))
    linarith

theorem all_positive {V : Type*} {s t : V} {P : V → V → Prop}
    (hp : DirectedPath s t P) (sgn : V → Bool) (hs : sgn s = true)
    (hE : ∀ u v, P u v → sgn u = sgn v) :
    ∀ v, sgn v = true := by
  obtain ⟨r, b, hr, hm⟩ := hp.ranked
  have key : ∀ n : ℕ, ∀ v : V, r v = n → sgn v = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases hvs : v = s
      · subst v
        exact hs
      · obtain ⟨u, hu⟩ := hp.prev v hvs
        have hlt : r u < n := by simpa [hv] using hm u v hu
        exact (hE u v hu).symm.trans (ih (r u) hlt u rfl)
  intro v
  exact key (r v) v rfl

theorem glue_mono {V : Type*} {s t : V} {R S : V → V → Prop}
    (h : ∀ u v, R u v → S u v) :
    ∀ a b, glue s t R a b → glue s t S a b := by
  intro a b hh
  rcases hh with ⟨he, hR⟩ | hb
  · exact Or.inl ⟨he, h _ _ hR⟩
  · exact Or.inr hb

theorem restrict_first {V : Type*} {s t : V} {R : V → V → Prop}
    {Q : (Fin 3 × V) → (Fin 3 × V) → Prop}
    (hp : DirectedPath (0,s) (2,t) Q)
    (hS : ∀ a b, Q a b → glue s t R a b)
    (hb : Q (0,t) (1,s)) :
    DirectedPath s t (fun u v => Q (0,u) (0,v)) := by
  classical
  constructor
  · exact fun u => hp.noIn (0,u)
  · intro v hv
    have he := hp.rightUnique (0,t) (0,v) (1,s) hv hb
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he)
  · intro u hu
    have hne : ((0 : Fin 3),u) ≠ (2,t) := by
      intro h
      exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)
    obtain ⟨⟨j,v⟩,h⟩ := hp.next (0,u) hne
    have hs := hS _ _ h
    fin_cases j
    · exact ⟨v,h⟩
    · simp [glue, bridge] at hs <;> aesop
    · simp [glue, bridge] at hs
  · intro v hv
    have hn : ((0 : Fin 3),v) ≠ (0,s) := by
      intro h
      exact hv (congrArg Prod.snd h)
    obtain ⟨⟨i,u⟩,h⟩ := hp.prev (0,v) hn
    have hs := hS _ _ h
    fin_cases i
    · exact ⟨u,h⟩
    · simp [glue, bridge] at hs
    · simp [glue, bridge] at hs
  · intro u v w hv hw
    exact congrArg Prod.snd (hp.rightUnique _ _ _ hv hw)
  · intro u v w hu hv
    exact congrArg Prod.snd (hp.leftUnique _ _ _ hu hv)
  · obtain ⟨r,b,hr,hm⟩ := hp.ranked
    exact ⟨fun u => r (0,u), b, fun u => hr (0,u), fun u v h => hm _ _ h⟩

theorem glue_path {V : Type*} {s t : V} {P : V → V → Prop}
    (hp : DirectedPath s t P) :
    DirectedPath (0,s) (2,t) (glue s t P) := by
  classical
  constructor
  · rintro ⟨i,u⟩ h
    have hn := hp.noIn u
    fin_cases i <;> simp_all [glue, bridge]
  · rintro ⟨i,v⟩ h
    have hn := hp.noOut v
    fin_cases i <;> simp_all [glue, bridge]
  · rintro ⟨i,u⟩ hu
    by_cases ht : u = t
    · subst u
      fin_cases i
      · exact ⟨(1,s), Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨(2,s), Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
      · exact (hu rfl).elim
    · obtain ⟨v,hv⟩ := hp.next u ht
      exact ⟨(i,v), Or.inl ⟨rfl,hv⟩⟩
  · rintro ⟨i,v⟩ hv
    by_cases hs : v = s
    · subst v
      fin_cases i
      · exact (hv rfl).elim
      · exact ⟨(0,t), Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨(1,t), Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · obtain ⟨u,hu⟩ := hp.prev v hs
      exact ⟨(i,u), Or.inl ⟨rfl,hu⟩⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ hv hw
    have hn := hp.noOut
    have hq := hp.rightUnique
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [glue, bridge] <;> aesop
  · rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ hu hv
    have hn := hp.noIn
    have hq := hp.leftUnique
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [glue, bridge] <;> aesop
  · obtain ⟨r,b,hr,hm⟩ := hp.ranked
    refine ⟨fun a => a.1.val * b + r a.2, 3*b, ?_, ?_⟩
    · rintro ⟨i,u⟩
      change i.val * b + r u < 3 * b
      calc
        i.val * b + r u < i.val * b + b := Nat.add_lt_add_left (hr u) _
        _ = (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 3 * b := Nat.mul_le_mul_right b i.isLt
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      rcases h with ⟨hij,hp'⟩ | hb
      · change i = j at hij
        subst j
        exact Nat.add_lt_add_left (hm u v hp') _
      · rcases hb with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
          simp only [Prod.mk.injEq] at ha hb
        · rcases ha with ⟨hi,hu⟩
          rcases hb with ⟨hj,hv⟩
          subst i; subst j; subst u; subst v
          have ht := hr t
          norm_num <;> omega
        · rcases ha with ⟨hi,hu⟩
          rcases hb with ⟨hj,hv⟩
          subst i; subst j; subst u; subst v
          have ht := hr t
          norm_num <;> omega

theorem saturated_glue_iff {V : Type*} (s t : V) (R M : V → V → Prop) :
    SaturatedPath (0,s) (2,t) (glue s t R) (glue s t M) ↔
      SaturatedPath s t R M := by
  constructor
  · rintro ⟨Q,hQ,hS,hM⟩
    have hb : Q (0,t) (1,s) := hM _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩))
    refine ⟨fun u v => Q (0,u) (0,v), restrict_first hQ hS hb, ?_, ?_⟩
    · intro u v h
      have he := hS _ _ h
      simpa [glue,bridge] using he
    · intro u v h
      exact hM _ _ (Or.inl ⟨rfl,h⟩)
  · rintro ⟨P,hP,hS,hM⟩
    exact ⟨glue s t P, glue_path hP, glue_mono hS, glue_mono hM⟩

theorem lower_scaled (m B : ℤ) :
    2 * (3*m+2) - (3*B+4) = 3 * (2*m-B) := by ring

theorem balanced_rows (a b c L : ℤ) (h : a+b+c=L) :
    a+b+c=L ∧ b+c+a=L ∧ c+a+b=L := by omega

theorem radius_total (a b c L : ℤ) (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L)
    (h : 3*L ≤ a+b+c) :
    a=L ∧ b=L ∧ c=L := by omega

end ThreeCenterChallenge
