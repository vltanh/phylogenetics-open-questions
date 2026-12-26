module
public import SparseQuest.Faults
public import SparseQuest.FaultLower
public import SparseQuest.Gadget

@[expose] public noncomputable section
namespace SparseQuest
open Finset

section
variable {H Q R B : Type*} (j : Q → R)

private def embed : Plan H Q B → Plan H R B
  | .guess g => .guess g
  | .ask q child => .ask (j q) (fun b => embed (child b))

private lemma embed_budget (p : Plan H Q B) (d : ℕ) (h : p.budget d) :
    (embed j p).budget d := by
  induction p generalizing d with
  | guess => simp [embed,Plan.budget]
  | ask q child ih =>
    cases d with
    | zero => simp [Plan.budget] at h
    | succ d =>
      rw [Plan.budget] at h
      rw [embed,Plan.budget]
      exact fun b => ih b d (h b)

private lemma embed_fixed (p : Plan H Q B) (qs : List Q) (h : p.fixed qs) :
    (embed j p).fixed (qs.map j) := by
  induction p generalizing qs with
  | guess => cases qs <;> simp_all [embed,Plan.fixed]
  | ask q child ih =>
    cases qs with
    | nil => simp [Plan.fixed] at h
    | cons a qs =>
      rw [Plan.fixed] at h
      rw [embed,List.map_cons,Plan.fixed,h.1]
      exact ⟨rfl,fun b => ih b qs (h.2 b)⟩

private lemma embed_fresh [DecidableEq Q] [DecidableEq R] (inj : Function.Injective j)
    (p : Plan H Q B) (S : Finset Q) (T : Finset R) (h : p.fresh S)
    (sub : ∀ q ∈ S, j q ∈ T) : (embed j p).fresh T := by
  induction p generalizing S T with
  | guess => simp [embed,Plan.fresh]
  | ask q child ih =>
    rw [Plan.fresh] at h
    rw [embed,Plan.fresh]
    refine ⟨sub _ h.1,fun b => ih b _ _ (h.2 b) ?_⟩
    intro a ha
    obtain ⟨diff,mem⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨fun eq => diff (inj eq),sub _ mem⟩

private lemma embed_resilient (label : H → R → B)
    (p : Plan H Q (Option B)) (f : H) (e z : ℕ)
    (h : p.resilient (fun x q => label x (j q)) f e z) :
    (embed j p).resilient label f e z := by
  induction p generalizing e z with
  | guess => exact h
  | ask q child ih =>
    rw [Plan.resilient] at h
    rw [embed,Plan.resilient]
    exact ⟨ih _ _ _ h.1,fun he b => ih _ _ _ (h.2.1 he b),fun hz => ih _ _ _ (h.2.2 hz)⟩
end

/-- Sharp costs and the exact feasibility threshold on the independent cherries. -/
theorem sharpFaultPlans (k e z : ℕ) (hk : 0 < k) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3*k+3 ∧
    ∃ (X : Finset (Split (GadgetTaxon k)))
      (label : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k)),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧
      (∃ T, BinarySystem V r T ∧ T ⊆ X) ∧
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : GadgetQuery k, Displays T (q.val,label T q)) ∧
      let solves := fun p : Plan (Finset (Split (GadgetTaxon k))) (GadgetQuery k)
          (Option (Resolution (GadgetTaxon k))) =>
        ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z
      (∀ p, solves p →
        (∀ N, p.budget N → k*(e+1)+e+z ≤ N) ∧
        (∀ qs, p.fixed qs → k*(2*e+z+1) ≤ qs.length) ∧
        (p.fresh univ → 2*e+z+1 ≤ 3*k)) ∧
      (2*e+z+1 ≤ 3*k →
        (∃ p, solves p ∧ p.fresh univ ∧ p.budget (k*(e+1)+e+z)) ∧
        (∃ p qs, solves p ∧ p.fixed qs ∧ qs.Nodup ∧ qs.length = k*(2*e+z+1))) := by
  intro V r
  let d := 2*e+z+1
  obtain ⟨nv,X,base,alt,label,S,nx,valid,bt,ht,alts,truth,one,cap,size,legal,rich⟩ :=
    faultGadget k (min d (3*k)) (min_le_right _ _)
  refine ⟨nv,X,label,nx,valid,⟨base,bt,ht⟩,truth,?_⟩
  intro solves
  have diff (i) := (alts i).2.2
  have lower (p) (h : solves p) (qs) (fix : p.fixed qs) : k*d ≤ qs.length :=
    fixedFaultLower label k e z base alt diff one qs p fix (h base bt ht)
      (fun i => h (alt i) (alts i).1 (alts i).2.1)
  constructor
  · intro p h
    have other (i) := h (alt i) (alts i).1 (alts i).2.1
    refine ⟨fun N bd => adaptiveFaultLower label k e z N hk base alt diff one p bd
      (h base bt ht) other,lower p h,?_⟩
    intro fresh
    let i : Fin k := ⟨0,hk⟩
    exact (adaptiveDistance label base (alt i) (diff i) e z p univ fresh
      (h base bt ht) (other i)).trans (cap i)
  intro room
  rw [min_eq_left (show d ≤ 3*k from room)] at rich size
  let j (q : ↥S) : GadgetQuery k := ⟨q.val,(legal q.val q.property).1⟩
  have inj : Function.Injective j := by
    intro q a h
    have eq := congrArg (fun p : GadgetQuery k => p.val) h
    exact Subtype.ext eq
  have enough : 4 ≤ V.card := by rw [nv]; omega
  let answer := fun T (q : ↥S) => label T (j q)
  have ok (T) (t : BinarySystem V r T) (u : T ⊆ X) (q : ↥S) :
      Displays T (q.val,answer T q) := truth T t u (j q)
  constructor
  · obtain ⟨p,fresh,budget,h⟩ :=
      faultPlan V r X S e z (mem_univ _) enough valid rich answer ok
    refine ⟨embed j p,fun T t u => embed_resilient j label p T e z (h T t u),
      embed_fresh j inj p _ univ fresh (fun _ _ => mem_univ _),?_⟩
    rw [nx,Nat.add_sub_cancel_left] at budget
    exact embed_budget j p _ budget
  · obtain ⟨qs,p,nodup,len,fix,h⟩ :=
      fixedFaultPlan V r X S e z (mem_univ _) enough valid rich answer ok
    have sol : solves (embed j p) := fun T t u => embed_resilient j label p T e z (h T t u)
    have fixed := embed_fixed j p qs fix
    refine ⟨embed j p,qs.map j,sol,fixed,nodup.map inj,
      Nat.le_antisymm ?_ (lower _ sol _ fixed)⟩
    rw [List.length_map,len]
    exact size

end SparseQuest
