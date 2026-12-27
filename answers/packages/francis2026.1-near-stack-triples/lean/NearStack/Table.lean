module

public import NearStack.RecRigidity

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset Recognition
namespace Table

variable {N : Network} {A : Finset Arc} {x y v : ℤ} {rank : ℤ → ℕ}

lemma ordered (ha : N.Switching A) (inc : ∀ i j, rel N.arcs i j → rank i < rank j)
    (h : R A x y) : rank x ≤ rank y := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (inc _ _ (ha.1 e)).le

lemma short (ha : N.Switching A) (inc : ∀ i j, rel N.arcs i j → rank i < rank j)
    (h : rank y < rank x) : ¬ R A x y :=
  fun reach => h.not_ge (ordered ha inc reach)

lemma avoid (ha : N.Switching A) (t : R A N.root y) (h : ¬ R A x y) :
    N.root ≠ x ∧ y ≠ x ∧
    R (N.arcs.filter fun e => e.1 ≠ x ∧ e.2 ≠ x) N.root y := by
  induction t with
  | refl => exact ⟨fun e => h (e ▸ .refl), fun e => h (e ▸ .refl),.refl⟩
  | tail _ e ih =>
    exact avoid_next (ih (fun k => h (k.tail e))) (ha.1 e) (fun eq => h (eq ▸ .refl))

end Table

theorem table_terminal (N : Network) (hN : N.Normal) (x y z : ℤ) (hz : z ∈ N.nodes) :
    ¬ NearStackProof.Recognition.Pair N x y x ∧ ¬ NearStackProof.Recognition.Pair N x y y ∧
    (NearStackProof.Recognition.Pair N x x z ↔
      N.root ≠ x ∧ z ≠ x ∧ ReflTransGen
        (rel (N.arcs.filter fun e => e.1 ≠ x ∧ e.2 ≠ x)) N.root z) := by
  refine ⟨fun t => t.diff rfl,fun t => t.swap.diff rfl,?_,?_⟩
  · rintro ⟨A,ha,v,vx,_,vz⟩
    exact Table.avoid ha (switch_root hN ha hz) (fun xz => vz (vx.trans xz))
  intro h
  obtain ⟨A,ha,k⟩ := avoid_switch hN (g:=x) (x:=z) h
  exact ⟨A,ha,x,.refl,.refl,k⟩

theorem table_paired (N : Network) (hN : N.Normal) (rank : ℤ → ℕ)
    (inc : ∀ i j, rel N.arcs i j → rank i < rank j) (x y z : ℤ)
    (hy : rank y < rank x) (hz : rank z < rank x) :
    NearStackProof.Recognition.Pair N x y z ↔
      ∃ p, rel N.arcs p x ∧ NearStackProof.Recognition.Pair N p y z := by
  constructor
  · rintro ⟨A,ha,v,vx,vy,vz⟩
    obtain ⟨p,vp,px⟩ := vx.cases_tail.resolve_left (fun e => Table.short ha inc hy (e ▸ vy))
    exact ⟨p,ha.1 px,A,ha,v,vp,vy,vz⟩
  rintro ⟨p,px,A,ha,v,vp,vy,vz⟩
  obtain ⟨B,hb,e,ch⟩ := switch_at hN ha px
  have k : Change A B x := ch
  exact ⟨B,hb,v,(k.outside (Table.short ha inc (inc _ _ px)) vp).tail e,
    k.outside (Table.short ha inc hy) vy,fun t => vz (k.rev.outside (Table.short hb inc hz) t)⟩

theorem table_outgroup (N : Network) (hN : N.Normal) (rank : ℤ → ℕ)
    (inc : ∀ i j, rel N.arcs i j → rank i < rank j) (x y z : ℤ)
    (hx : rank x < rank z) (hy : rank y < rank z) (hn : z ∈ N.nodes) (nz : z ≠ N.root) :
    NearStackProof.Recognition.Pair N x y z ↔
      ∃ p, rel N.arcs p z ∧ NearStackProof.Recognition.Pair N x y p := by
  constructor
  · rintro ⟨A,ha,v,vx,vy,vz⟩
    obtain ⟨p,pz⟩ := switched_step hN ha hn nz
    exact ⟨p,ha.1 pz,A,ha,v,vx,vy,fun t => vz (t.tail pz)⟩
  rintro ⟨p,pz,A,ha,v,vx,vy,vp⟩
  obtain ⟨B,hb,e,ch⟩ := switch_at hN ha pz
  have k : Change A B z := ch
  refine ⟨B,hb,v,k.outside (Table.short ha inc hx) vx,k.outside (Table.short ha inc hy) vy,?_⟩
  intro vz
  obtain ⟨i,vi,iz⟩ := vz.cases_tail.resolve_left (fun eq => Table.short ha inc hx (eq ▸ vx))
  have eq := switch_parent hN hb iz e
  exact vp (k.rev.outside (Table.short hb inc (inc _ _ pz)) (eq ▸ vi))

end NearStackProof
