module

public import BinetCounts.FibreDefs

@[expose] public section
namespace BinetCounts

open Finset

variable {α β γ : Type}

theorem Counted.add {P Q : α → Prop} {m n : ℕ} (hp : Counted P m)
    (hq : Counted Q n) (hd : ∀ x, P x → Q x → False) :
    Counted (fun x => P x ∨ Q x) (m+n) := by
  classical
  obtain ⟨s, rfl, hs⟩ := hp
  obtain ⟨t, rfl, ht⟩ := hq
  have h : Disjoint s t := disjoint_left.mpr
    (fun {x} hx hy => hd x ((hs x).mp hx) ((ht x).mp hy))
  exact ⟨s ∪ t, card_union_of_disjoint h, fun x => by rw [mem_union, hs, ht]⟩

theorem count_join (C : Finset Bipart) (P : Taxa → α → Prop) (Q : Taxa → β → Prop)
    (make : α → β → γ) (f g : Taxa → ℕ)
    (ha : ∀ p ∈ C, Counted (P p.1) (f p.1))
    (hb : ∀ p ∈ C, Counted (Q p.2) (g p.2))
    (hi : ∀ p ∈ C, ∀ q ∈ C, ∀ a b c d, P p.1 a → Q p.2 b → P q.1 c → Q q.2 d →
      make a b = make c d → p = q ∧ a = c ∧ b = d) :
    Counted (Join C P Q make) (convolve C f g) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅, by simp [convolve], by simp [Join]⟩
  | @insert p s hps ih =>
    have H : ∀ q, q ∈ s → q ∈ insert p s := fun _ h => mem_insert_of_mem h
    have hp : p ∈ insert p s := mem_insert_self _ _
    have hrec := ih (fun q hq => ha q (H _ hq)) (fun q hq => hb q (H _ hq))
      (fun q hq r hr => hi q (H _ hq) r (H _ hr))
    have hnew : Counted (fun x => ∃ a b, P p.1 a ∧ Q p.2 b ∧ make a b = x)
        (f p.1 * g p.2) := by
      obtain ⟨l, hl, ml⟩ := ha p hp
      obtain ⟨r, hr, mr⟩ := hb p hp
      refine ⟨(l ×ˢ r).image (Function.uncurry make), ?_, ?_⟩
      · rw [card_image_of_injOn, card_product, hl, hr]
        rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
        simp only [Finset.mem_coe, mem_product, ml, mr] at hab hcd
        obtain ⟨_, rfl, rfl⟩ := hi p hp p hp a b c d hab.1 hab.2 hcd.1 hcd.2 he
        rfl
      · intro x
        simp only [mem_image, Prod.exists, mem_product, ml, mr, Function.uncurry]
        constructor
        · rintro ⟨a,b,⟨u,v⟩,h⟩
          exact ⟨a,b,u,v,h⟩
        · rintro ⟨a,b,u,v,h⟩
          exact ⟨a,b,⟨u,v⟩,h⟩
    have hdis := hnew.add hrec (by
      rintro x ⟨a,b,u,v,rfl⟩ ⟨q,hq,c,d,hc,hd,he⟩
      exact hps ((hi q (H _ hq) p hp c d a b hc hd u v he).1 ▸ hq))
    unfold Join at *
    simpa only [exists_mem_insert, convolve, sum_insert hps] using hdis

theorem Counted.card {P : α → Prop} {m : ℕ} (h : Counted P m) :
    Finite {x // P x} ∧ Nat.card {x // P x} = m := by
  obtain ⟨s, rfl, hs⟩ := h
  let e : {x // P x} ≃ ↥s := Equiv.subtypeEquivRight (fun x => (hs x).symm)
  exact ⟨Finite.of_injective e e.injective, by rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]⟩

end BinetCounts
