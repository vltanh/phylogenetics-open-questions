module

public import SoftwiredCounting.Panel

@[expose] public section

namespace SoftwiredCounting

theorem side_code_injective {d m t q : ℕ} :
    Function.Injective (fun x : Bool × Pattern d m t × (Fin q → Bool) =>
      sideTape x.1 x.2.1 x.2.2) := by
  rintro ⟨b,⟨v,r⟩,z⟩ ⟨c,⟨w,s⟩,y⟩ h
  unfold sideTape at h
  obtain ⟨h₁, hy⟩ := Prod.mk.inj h
  obtain ⟨hb, h₂⟩ := Prod.mk.inj h₁
  obtain ⟨hv, hr⟩ := Prod.mk.inj h₂
  have hbc : b = c := by simpa [sideBit] using congrFun hb b
  subst c
  have hi : Function.Injective (sideBit b) := by
    intro x y
    cases x <;> cases y <;> cases b <;> decide
  have h₃ : v = w := funext fun i => hi (congrFun hv i)
  have h₄ : r = s := funext fun e => funext fun j => hi (congrFun (congrFun hr e) j)
  change z = y at hy
  rw [h₃, h₄, hy]

theorem local_tape_bound {d m t q : ℕ} (U : Finset (Tape d m t q))
    (h : ∀ c ∈ U, LocalTape c) :
    U.card ≤ 2 ^ (2 + d + m * t) + q := by
  classical
  let f : CoreTape d m t ⊕ Fin q → Tape d m t q
    | .inl v => (v, fun _ => false)
    | .inr i => (((fun _ => false), (fun _ => false), (fun _ _ => false)),
        fun j => decide (j = i))
  have sub : U ⊆ Finset.univ.image f := by
    intro c hc
    apply Finset.mem_image.mpr
    rcases h c hc with hm | ⟨i,rfl⟩
    · exact ⟨.inl c.1,Finset.mem_univ _,Prod.ext rfl (funext fun j => (hm j).symm)⟩
    · exact ⟨.inr i,Finset.mem_univ _,rfl⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  simp [CoreTape, Pattern, Lamps, pow_add, mul_comm m t, pow_mul, Nat.mul_assoc]

theorem spine_decode {n d m t q : ℕ} (G : Panel n d m)
    (F : Finset (Tape d m t q)) (hr : Routed G t q F) (hq : 2 + d + m * t ≤ q) :
    F.card / (2 * 2 ^ q) = (readings G t).card := by
  classical
  let S : Finset (Bool × Pattern d m t × (Fin q → Bool)) :=
    Finset.univ ×ˢ readings G t ×ˢ Finset.univ
  let f := fun x : Bool × Pattern d m t × (Fin q → Bool) => sideTape x.1 x.2.1 x.2.2
  have hf : Function.Injective f := side_code_injective
  have slo : S.image f ⊆ F := by
    intro c hc
    obtain ⟨⟨b,w,z⟩,hw,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a,p,r,rfl⟩ := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_product.mp hw).2).1).2
    exact hr.1 a p r b z
  have hbad := local_tape_bound (F \ S.image f) (by
    intro c hc
    obtain ⟨hm,hx⟩ := Finset.mem_sdiff.mp hc
    rcases hr.2 c hm with h|⟨a,p,r,b,z,rfl⟩
    · exact h
    · exact (hx (Finset.mem_image.mpr ⟨(b,panelRead G a p r,z), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,a,p,r,rfl⟩,Finset.mem_univ _⟩⟩,rfl⟩)).elim)
  have sm : (F \ S.image f).card < 2 * 2 ^ q := by
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have h₂ : q < 2 ^ q := Nat.lt_two_pow_self
    omega
  have hc := Finset.card_sdiff_add_card_eq_card slo
  have hS : (S.image f).card = (readings G t).card * (2 * 2 ^ q) := by
    rw [Finset.card_image_of_injective _ hf]
    simp [S, mul_left_comm]
  rw [hS] at hc
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul,one_mul]
    omega

theorem routed_decode {n d m t q : ℕ} (G : Panel n d m)
    (F : Finset (Tape d m t q)) (hr : Routed G t q F) (ht : n < t)
    (hq : 2 + d + m * t ≤ q) :
    F.card / (2 * 2 ^ q) / (2 ^ t) ^ m = (projections G).card := by
  rw [spine_decode G F hr hq, panel_decode G t ht]

end SoftwiredCounting
