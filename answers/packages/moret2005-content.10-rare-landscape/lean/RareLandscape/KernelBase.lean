module

public import RareLandscape.Tree
public import RareLandscape.KernelDefs

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

def nodeDepth (T : Tree X V) (v : V) : ℕ := (rootWalk T v).length

lemma depth_step (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) :
    nodeDepth T e.2 = nodeDepth T e.1 + 1 := arc_step T he

lemma distinct_arc (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) :
    e.1 ≠ e.2 := by
  intro h
  have hh := depth_step T e he
  rw [h] at hh
  omega

lemma child_not_root (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) : e.2 ≠ T.root := by
  intro h
  have hh : (e.1,e.2) ∈ T.arcs := he
  rw [h] at hh
  exact tree_no_parent T _ hh

lemma child_distinct (T : Tree X V) {e f : V × V} (he : e ∈ T.arcs) (hf : f ∈ T.arcs)
    (h : e.2 = f.2) : e = f := by
  exact Prod.ext ((arc_parent T he).trans ((congrArg (fun v => (rootWalk T v).penultimate) h).trans
    (arc_parent T hf).symm)) h

def stateSwap (v : V) : ((V → S) × S) ≃ ((V → S) × S) :=
  let f := fun p : (V → S) × S => (Function.update p.1 v p.2, p.1 v)
  have h : Function.Involutive f := by intro p; simp [f]
  ⟨f,f,h,h⟩

variable [Fintype S]

def maskedEntry (P : Truth S X V) (M : V × V → Matrix S S ℝ)
    (s : Finset (V × V)) (η : V → S) (e : V × V) : ℝ :=
  if e ∈ s then M e (η e.1) (η e.2) else P.pi (η e.2)

def stateMass (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (s : Finset (V × V)) (η : V → S) : ℝ :=
  P.pi (η T.root) * ∏ e ∈ T.arcs, maskedEntry P M s η e

lemma full_mass (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ) (η : V → S) :
    stateMass P T M T.arcs η = P.pi (η T.root) * ∏ e ∈ T.arcs, M e (η e.1) (η e.2) := by
  refine congrArg _ (prod_congr rfl fun e he => ?_)
  simp [maskedEntry,he]

lemma move_mass (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (s : Finset (V × V)) (e : V × V) (he : e ∈ s) (ht : e ∈ T.arcs)
    (last : ∀ f ∈ s, f.1 ≠ e.2) (η : V → S) (h : S) :
    stateMass P T M s η * P.pi h =
      stateMass P T M (s.erase e) (Function.update η e.2 h) * M e (η e.1) (η e.2) := by
  have heq : (∏ f ∈ T.arcs.erase e, maskedEntry P M s η f) =
      ∏ f ∈ T.arcs.erase e, maskedEntry P M (s.erase e) (Function.update η e.2 h) f := by
    refine prod_congr rfl fun f hf => ?_
    obtain ⟨hn,hf⟩ := mem_erase.mp hf
    have hd : f.2 ≠ e.2 := fun q => hn (child_distinct T hf ht q)
    by_cases hs : f ∈ s
    · simp [maskedEntry,hn,hs,Function.update_of_ne hd,Function.update_of_ne (last f hs)]
    · simp [maskedEntry,hs,Function.update_of_ne hd]
  unfold stateMass
  rw [← mul_prod_erase T.arcs _ ht,← mul_prod_erase T.arcs
    (maskedEntry P M (s.erase e) (Function.update η e.2 h)) ht,← heq]
  simp only [maskedEntry,he,ite_true,notMem_erase,ite_false,Function.update_self,
    Function.update_of_ne (child_not_root T _ ht).symm]
  ring

variable [Fintype V]

def stateAverage (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (s : Finset (V × V)) (F : (V → S) → ℝ) : ℝ :=
  ∑ η, stateMass P T M s η * F η

lemma eliminate_last (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (s : Finset (V × V)) (e : V × V) (he : e ∈ s) (ht : e ∈ T.arcs)
    (last : ∀ f ∈ s, f.1 ≠ e.2) (F : (V → S) → ℝ) :
    stateAverage P T M s F = stateAverage P T M (s.erase e)
      (fun η => ∑ h, M e (η e.1) h * F (Function.update η e.2 h)) := by
  have eq (η : V → S) :
      stateMass P T M s η * F η = ∑ h, stateMass P T M s η * P.pi h * F η := by
    rw [← sum_mul,← mul_sum,P.total,mul_one]
  unfold stateAverage
  simp_rw [eq,mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (stateSwap e.2) _ _ ?_
  rintro ⟨η,h⟩
  change _ = stateMass P T M (s.erase e) (Function.update η e.2 h) *
    (M e (Function.update η e.2 h e.1) (η e.2) *
    F (Function.update (Function.update η e.2 h) e.2 (η e.2)))
  simp only [Function.update_of_ne (distinct_arc T e ht),
    Function.update_idem,Function.update_eq_self]
  rw [move_mass P T M s e he ht last,mul_assoc]

end RareLandscapeProof
