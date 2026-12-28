module

public import ReticulateTargets.Pairs

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y W U V : Network} {x y : ℕ} {s c : Bool} {S I J O : List Pair}
    {m n : ℕ}

lemma fork_port (d : Double B x X y Y) (p : Couple B x y false)
    (a : Portfolio X m) (b : Portfolio Y n) :
    Portfolio (double B x X y Y) (max (m*n) (m+n)) := by
  have ma := a.pos
  have nb := b.pos
  have pos := Nat.add_pos_left ma n
  by_cases small : m = 1 ∨ n = 1
  · have le : m*n ≤ m+n := by rcases small with e|e <;> simp [e]
    rw [max_eq_right le]
    let i₀ : Fin m := ⟨0,ma⟩
    let j₀ : Fin n := ⟨0,nb⟩
    let f : Fin m ⊕ Fin n → Fin m := Sum.elim id (fun _ => i₀)
    let g : Fin m ⊕ Fin n → Fin n := Sum.elim (fun _ => j₀) id
    let l : Fin m ⊕ Fin n → Bool := Sum.elim (fun _ => true) (fun _ => false)
    refine portfolio_of d.binary pos (d.schedule (s := true) p a b f g l ?_)
      (d.singletons a b) (by simp) (by simp)
    intro i j T t
    by_cases e : x ∈ T.leaves
    · by_cases k : y ∈ T.leaves
      · rcases small with sm|sm
        · have eq : i₀ = i := Fin.ext (by omega)
          exact ⟨Sum.inr j,by simp [Fits,l,k],fun _ => eq,fun _ => rfl⟩
        have eq : j₀ = j := Fin.ext (by omega)
        exact ⟨Sum.inl i,by simp [Fits,l,e],fun _ => rfl,fun _ => eq⟩
      exact ⟨Sum.inl i,by simp [Fits,l,e],fun _ => rfl,by simp [k]⟩
    have k := (p.occupied t).resolve_left e
    exact ⟨Sum.inr j,by simp [Fits,l,k],by simp [e],fun _ => rfl⟩
  have h₁ : 1 < m := by omega
  have h₂ : 1 < n := by omega
  have le : m+n ≤ m*n := by nlinarith
  rw [max_eq_left le]
  let f : Fin m × Fin n → Bool := fun ij => decide (ij.1.val = 0 ↔ ij.2.val = 0)
  refine portfolio_of d.binary (Nat.mul_pos ma nb)
    (d.schedule (s := true) p a b Prod.fst Prod.snd f ?_) (d.mixed p a b) (by simp) (by simp)
  intro i j T t
  by_cases e : x ∈ T.leaves
  · by_cases k : y ∈ T.leaves
    · exact ⟨(i,j),by simp [Fits,e,k],fun _ => rfl,fun _ => rfl⟩
    let j' : Fin n := if i.val = 0 then ⟨0,nb⟩ else ⟨1,h₂⟩
    have eq : f (i,j') = true := by by_cases q : i.val = 0 <;> simp [f,j',q]
    exact ⟨(i,j'),by simp [Fits,eq,e],fun _ => rfl,by simp [k]⟩
  have k := (p.occupied t).resolve_left e
  let i' : Fin m := if j.val = 0 then ⟨1,h₁⟩ else ⟨0,ma⟩
  have eq : f (i',j) = false := by by_cases q : j.val = 0 <;> simp [f,i',q]
  exact ⟨(i',j),by simp [Fits,eq,k],by simp [e],fun _ => rfl⟩

lemma triangle_port (d : Double B x X y Y) (p : Couple B x y true)
    (a : Portfolio X m) (b : Portfolio Y n) :
    Portfolio (double B x X y Y) (m*n+n) := by
  let f : (Fin m × Fin n) ⊕ Fin n → Fin m := Sum.elim Prod.fst (fun _ => ⟨0,a.pos⟩)
  let g : (Fin m × Fin n) ⊕ Fin n → Fin n := Sum.elim Prod.snd id
  let l : (Fin m × Fin n) ⊕ Fin n → Bool := Sum.elim (fun _ => true) (fun _ => false)
  refine portfolio_of d.binary (Nat.add_pos_right _ b.pos)
    (d.schedule (s := true) p a b f g l ?_) (d.plus p a b rfl) (by simp) (by simp)
  intro i j T t
  by_cases e : x ∈ T.leaves
  · exact ⟨Sum.inl (i,j),by simp [Fits,l,e],fun _ => rfl,fun _ => rfl⟩
  have k := (p.occupied t).resolve_left e
  exact ⟨Sum.inr j,by simp [Fits,l,e,k],by simp [e],fun _ => rfl⟩

end
end ReticulateTargets
