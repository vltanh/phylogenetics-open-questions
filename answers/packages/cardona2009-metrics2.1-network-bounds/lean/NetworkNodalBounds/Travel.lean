module

public import NetworkNodalBounds.Decoded
public import NetworkNodalBounds.Timetable

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Plan
variable {n : ℕ} (p : Plan n) {x y z : p.Port} {i j : Fin n}

theorem walks (allow : p.Port → Prop) (k : ℕ) (x y : p.Port) :
    p.travel allow k x y ↔
      ∃ r, p.net.IsPath x y r ∧ r.length ≤ k+1 ∧ ∀ v ∈ r, allow v := by
  induction k generalizing x with
  | zero =>
    rw [travel]
    constructor
    · rintro ⟨rfl,ha⟩
      exact ⟨[x],⟨rfl,rfl,by simp⟩,le_rfl,by simpa using ha⟩
    rintro ⟨r,hr,hl,ha⟩
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hr.1
    simp at hl
    subst t
    exact ⟨Option.some.inj hr.2.1,ha _ (by simp)⟩
  | succ k ih =>
    rw [travel]
    constructor
    · rintro (h|⟨ha,z,he,hh⟩)
      · obtain ⟨r,hr,hl,hv⟩ := (ih _).mp h
        exact ⟨r,hr,by omega,hv⟩
      obtain ⟨r,hr,hl,hv⟩ := (ih _).mp hh
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hr.1
      refine ⟨x::z::t,⟨rfl,?_,(chain_iff _).mp
        (List.isChain_cons_cons.mpr ⟨(p.edge _ _).mpr he,hr.chain⟩)⟩,
        by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hl,?_⟩
      · simpa using hr.2.1
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact ha
      exact hv _ h
    rintro ⟨r,hr,hl,hv⟩
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hr.1
    cases t with
    | nil => exact Or.inl ((ih _).mpr ⟨_,hr,by simp,hv⟩)
    | cons z t =>
      have hc := List.isChain_cons_cons.mp hr.chain
      refine Or.inr ⟨hv _ (by simp),z,(p.edge _ _).mp hc.1,(ih _).mpr
        ⟨z::t,⟨rfl,by simpa using hr.2.1,(chain_iff _).mp hc.2⟩,?_,?_⟩⟩
      · simp only [List.length_cons] at *
        omega
      exact fun v h => hv _ (List.mem_cons_of_mem _ h)

theorem bound {r : List p.Port} (hr : p.net.IsPath x y r) : r.length ≤ 2*n+1 := by
  have hl := length_weight p.height (fun _ _ => p.step) hr
  have hu := p.tip_le y
  have h₁ := (p.val.born (p.line y)).isLt
  unfold height at hl
  omega

theorem connect (x y : p.Port) : p.connected x y ↔ p.net.Reaches x y := by
  rw [connected,p.walks]
  exact ⟨fun ⟨r,h,_⟩ => ⟨_,h⟩,fun ⟨r,h⟩ => ⟨_,h,p.bound h,by simp⟩⟩

theorem strict (x : p.Port) (i : Fin n) :
    p.required x i ↔ p.net.dominates x (p.tip i) := by
  rw [required,p.walks]
  constructor
  · intro h r hr
    by_contra ht
    exact h ⟨_,hr,p.bound hr,fun v hv e => ht (e ▸ hv)⟩
  rintro h ⟨r,hr,_,hv⟩
  exact hv x (h _ hr) rfl

theorem common (i j : Fin n) (x : p.Port) :
    p.candidate i j x ↔ p.net.IsCommonSemistrict i j x := by
  rw [candidate,p.connect,p.connect,p.strict,p.strict]
  constructor
  · rintro ⟨a,b,c|c⟩
    · exact ⟨a,b,Or.inl ⟨a,c⟩⟩
    exact ⟨a,b,Or.inr ⟨b,c⟩⟩
  rintro ⟨a,b,c|c⟩
  · exact ⟨a,b,Or.inl c.2⟩
  exact ⟨a,b,Or.inr c.2⟩

theorem latest_iff (i j : Fin n) (x : p.Port) :
    p.latest i j x ↔ p.net.IsLCSA i j x := by
  simp only [latest,p.common,p.connect,IsLCSA]

theorem enough_iff (i j : Fin n) (t : ℕ) :
    p.enough i j t ↔ p.net.split i j ≤ t := by
  constructor
  · rintro ⟨v,hv,hp⟩
    obtain ⟨r,hr,hl,_⟩ := (p.walks _ _ _ _).mp hp
    apply le_trans (b:=r.length-1) _ (by omega)
    exact Nat.sInf_le (s:={d : ℕ | ∃ v r, p.net.IsLCSA i j v ∧
      p.net.IsPath v (p.net.label i) r ∧ d = r.length - 1})
      ⟨_,_,(p.latest_iff _ _ _).mp hv,hr,rfl⟩
  intro h
  obtain ⟨v,r,hv,hr,he⟩ := split_entry p.decoded.valid i j
  exact ⟨v,(p.latest_iff _ _ _).mpr hv,(p.walks _ _ _ _).mpr ⟨r,hr,by omega,by simp⟩⟩

theorem split_bound (i j : Fin n) : p.net.split i j ≤ 2*n := by
  obtain ⟨v,r,_,hr,he⟩ := split_entry p.decoded.valid i j
  have := p.bound hr
  omega

theorem length_eq (i j : Fin n) : p.entryLength i j = p.net.split i j := by
  have he : ((range (2*n)).filter fun t => ¬p.enough i j t) = range (p.net.split i j) := by
    ext t
    simp only [mem_filter,mem_range,p.enough_iff,not_le]
    exact ⟨fun h => h.2,fun h => ⟨h.trans_le (p.split_bound _ _),h⟩⟩
  rw [entryLength,he,card_range]

end Plan

end NetworkNodalBoundsChallenge
