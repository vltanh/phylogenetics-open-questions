module

public import CoopMinimumFaces.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {α β γ : Type}

theorem across {δ : α → β → ℤ} {p : α → ℤ} {q : β → ℤ} {H : β → ℤ} {G : α → ℤ}
    (left : Envelope δ p H) (right : Envelope (fun b a => δ a b) q G) (k : ℤ) :
    (∀ a b, δ a b ≤ p a + q b + k) ↔
      ∀ a, ∃ b, H b + G a ≤ δ a b + k := by
  constructor
  · intro safe a
    obtain ⟨b,r⟩ := right.2 a
    dsimp only at r
    obtain ⟨c,t⟩ := left.2 b
    exact ⟨b,by have := safe c b; omega⟩
  · intro test a b
    obtain ⟨c,r⟩ := test a
    have i := left.1 a c
    have j := right.1 b a
    dsimp only at j
    omega

variable [LinearOrder α] [LinearOrder β]

theorem Monge.profile {δ : α → β → ℤ} (h : Monge δ) {a z i : α}
    {b c : β} (ai : a ≤ i) (iz : i ≤ z)
    (eq : δ z b - δ a b = δ z c - δ a c) :
    δ i b - δ a b = δ i c - δ a c := by
  rcases le_total b c with u|u
  · have := h ai u
    have := h iz u
    omega
  have := h ai u
  have := h iz u
  omega

theorem Monge.classes {δ : α → β → ℤ} (h : Monge δ) (a z : α)
    (first : ∀ i, a ≤ i) (last : ∀ i, i ≤ z)
    (r : ℕ) (bound : ∀ i b, 0 ≤ δ i b ∧ δ i b ≤ (r : ℤ)) :
    ∃ tag : β → Fin (2*r + 1), ∀ b c, tag b = tag c →
      ∀ i, δ i b - δ a b = δ i c - δ a c := by
  have hx := fun b => bound a b
  have hz := fun b => bound z b
  let tag : β → Fin (2*r + 1) := fun b =>
    ⟨(δ z b - δ a b + r).toNat,by have := hx b; have := hz b; omega⟩
  refine ⟨tag,?_⟩
  intro b c hbc i
  apply h.profile (first i) (last i)
  have eq := congrArg Fin.val hbc
  dsimp [tag] at eq
  have := hx b
  have := hz b
  have := hx c
  have := hz c
  omega

theorem Monge.transport [LinearOrder γ] {δ : α → β → ℤ} (h : Monge δ)
    {p : γ → α → ℤ} (dist : Monge fun x a => -p x a)
    {H : γ → β → ℤ} (env : ∀ x, Envelope δ (p x) (H x)) : Monge H := by
  intro x y b c xy bc
  obtain ⟨a,ha⟩ := (env x).2 c
  obtain ⟨d,hd⟩ := (env y).2 b
  rcases le_total a d with u|u
  · have := h u bc
    have := (env x).1 a b
    have := (env y).1 d c
    omega
  have key := dist xy u
  dsimp only at key
  have := (env x).1 d b
  have := (env y).1 a c
  omega

theorem DoubleEnvelope.ordered {δ : α → α → ℤ} (symm : ∀ a b, δ a b = δ b a)
    {p : β → α → ℤ} (dist : Monge fun x a => -p x a)
    {Q : β → β → ℤ} (env : DoubleEnvelope δ p Q) {x y : β} (xy : x ≤ y) :
    ∃ a b, a ≤ b ∧ δ a b = p x a + p y b + Q x y := by
  obtain ⟨a,b,e⟩ := env.2 x y
  rcases le_total a b with ab | ab
  · exact ⟨a,b,ab,e⟩
  have t := dist xy ab
  dsimp only at t
  have u := env.1 x y b a
  rw [symm] at e
  exact ⟨b,a,ab,by omega⟩

theorem DoubleEnvelope.nested {δ : α → α → ℤ} (symm : ∀ a b, δ a b = δ b a)
    (nest : Nested δ) {p : β → α → ℤ} (dist : Monge fun x a => -p x a)
    {Q : β → β → ℤ} (env : DoubleEnvelope δ p Q) : Nested Q := by
  intro u v x y uv vx xy
  obtain ⟨a,b,_,e⟩ := env.ordered symm dist (uv.trans (vx.trans xy))
  obtain ⟨c,d,cd,t⟩ := env.ordered symm dist vx
  rcases le_total c a with ca|ac
  · have key := dist uv ca
    dsimp only at key
    have := env.1 u x c d
    have := env.1 v y a b
    omega
  rcases le_total b d with bd|db
  · have key := dist xy bd
    dsimp only at key
    have := env.1 u x a b
    have := env.1 v y c d
    omega
  have := nest ac cd db
  have := env.1 u x a d
  have := env.1 v y c b
  omega

end Filling

end
end CoopMinimumFaces
