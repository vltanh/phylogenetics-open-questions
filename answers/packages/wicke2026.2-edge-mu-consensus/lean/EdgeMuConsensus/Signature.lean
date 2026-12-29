module

public import EdgeMuConsensus.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

variable {X : Type*} {O : Finset (Vec X)} {u v a b h g : Vec X}
  {p : Tag → Vec X → ℚ} {s t : Table X}

lemma same_foot (h : agrees O u v) : foot u = foot v :=
  congrArg Prod.fst h

lemma same_zero (h : agrees O u v) (x : X) : u x = 0 ↔ v x = 0 := by
  have he : x ∈ foot u ↔ x ∈ foot v := by rw [same_foot h]
  simpa [foot] using not_congr he

lemma same_value (h : agrees O u v) (a : visible O u) : u = v := by
  have he := congrArg Prod.snd h
  by_cases b : visible O v <;> simp [signature,a,b] at he
  exact he

lemma same_symm (h : agrees O u v) : agrees O v u := Eq.symm h

lemma invisible (h : foot u = foot v) (f : ¬visible O u) (g : ¬visible O v) :
    agrees O u v := by simp [agrees,signature,h,f,g]

lemma first_visible (h : apart u v) (e : visible O (u + v)) : visible O u := by
  obtain ⟨z,hz,k,f⟩ := e
  refine ⟨z,hz,k,fun x hx => ?_⟩
  simpa only [Pi.add_apply,(h x).resolve_left hx,add_zero] using
    f x (by simp [hx,(h x).resolve_left hx])

lemma swap_apart (h : apart u v) : apart v u := fun x => (h x).symm

lemma apart_transfer (hu : agrees O u a) (hv : agrees O v b) (h : apart u v) :
    apart a b := fun x => (h x).imp (same_zero hu x).mp (same_zero hv x).mp

lemma sum_exact (hu : agrees O u a) (hv : agrees O v b)
    (h : apart u v) (f : visible O (u + v)) : u + v = a + b := by
  have h1 := same_value hu (first_visible h f)
  rw [add_comm] at f
  exact congrArg₂ (· + ·) h1 (same_value hv (first_visible (swap_apart h) f))

theorem disjoint_merge {X : Type*} (O : Finset (Vec X)) (u v a b : Vec X)
    (hu : agrees O u a) (hv : agrees O v b) (h : apart u v) :
    agrees O (u + v) (a + b) := by
  by_cases hf : visible O (u + v)
  · rw [sum_exact hu hv h hf]; exact rfl
  by_cases hg : visible O (a + b)
  · rw [sum_exact (same_symm hu) (same_symm hv) (apart_transfer hu hv h) hg]; exact rfl
  refine invisible ?_ hf hg
  ext x
  simp [foot, same_zero hu x, same_zero hv x]

lemma half_visible (h : visible O (u + u)) : visible O u := by
  obtain ⟨z,hz,k,f⟩ := h
  refine ⟨z,hz,k+1,fun x hx => ?_⟩
  rw [f x (by simp [hx]),Pi.add_apply,pow_succ]
  ring

theorem double_exit {X : Type*} (O : Finset (Vec X)) (u a : Vec X)
    (hu : agrees O u a) : agrees O (u + u) (a + a) := by
  by_cases hf : visible O (u + u)
  · rw [same_value hu (half_visible hf)]; exact rfl
  by_cases hg : visible O (a + a)
  · rw [same_value (same_symm hu) (half_visible hg)]; exact rfl
  refine invisible ?_ hf hg
  ext x
  simp [foot,same_zero hu x]

theorem tariff_local {X I : Type*} [Fintype I] (O : Finset (Vec X))
    (w : I → ℚ) (input : I → Tag → Vec X → ℕ) : LocalPrice O (tariff O w input) := by
  intro tag x y hx
  by_cases hm : x ∈ O
  · rw [same_value hx ⟨x,hm,0,fun i _ => by simp⟩]
  by_cases hn : y ∈ O
  · rw [same_value (same_symm hx) ⟨y,hn,0,fun i _ => by simp⟩]
  simp [tariff,hm,hn]

lemma compat_transfer (hh : agrees O h g) (hu : agrees O u a) (hv : agrees O v b)
    (e : compatible h u v) : compatible g a b :=
  ⟨apart_transfer hu hv e.1, apart_transfer hh (disjoint_merge O _ _ _ _ hu hv e.1) e.2⟩

lemma same_bill (pr : LocalPrice O p) (hh : agrees O h g) (hu : agrees O u a)
    (hv : agrees O v b) (e : compatible h u v) (k : Link) :
    bill p h k u v = bill p g k a b := by
  have he := disjoint_merge O _ _ _ _ hh (disjoint_merge O _ _ _ _ hu hv e.1) e.2
  cases k <;> simp [bill, pr .tree _ _ hu, pr .tree _ _ hv, pr .tree _ _ he]

end EdgeMuConsensusProof
