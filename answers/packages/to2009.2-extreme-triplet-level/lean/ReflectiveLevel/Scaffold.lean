module

public import ReflectiveLevel.HardDefs
public import ReflectiveLevel.Amplify

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}

lemma split_base : ReflectCap (fun (_ _ _ : Bool) => False) 0 := by
  obtain ⟨T,r⟩ := tree_profile Bool
  have w := (show Reflective T from ⟨_,r⟩).data.2.1
  suffices T = fun _ _ _ => False by rw [← this];exact r
  funext a b c
  apply propext
  refine iff_false_intro (fun t => ?_)
  have p := w.2 _ _ _ t
  cases a <;> cases b <;> cases c <;> simp [DistinctTriple] at p

lemma product_tree [Fintype X] [Fintype Y] [DecidableEq X]
    {A : Profile X} {B : Profile Y} (a : ReflectCap A 0) (b : ReflectCap B 0) :
    ReflectCap (product A B) 0 := by
  obtain ⟨na,wa,_⟩ := (show Reflective A from ⟨_,a⟩).data
  obtain ⟨nb,wb,_⟩ := (show Reflective B from ⟨_,b⟩).data
  have w : WellFormed (product A B) := by
    have swap {i j l} (h : product A B i j l) : product A B j i l := by
      obtain ⟨⟨x,y,z⟩,h⟩ := h
      refine ⟨⟨x.symm,z,y⟩,?_⟩
      by_cases same : i.1 = j.1 ∧ i.1 = l.1
      · rw [ite_eq_left same] at h
        rw [ite_eq_left (And.intro same.1.symm (same.1.symm.trans same.2))]
        exact (wb.1 _ _ _).mp h
      rw [ite_eq_right same] at h
      rw [ite_eq_right (fun p => same ⟨p.1.symm,p.1.symm.trans p.2⟩)]
      exact h.imp Eq.symm (wa.1 _ _ _).mp
    exact ⟨fun _ _ _ => ⟨swap,swap⟩,fun _ _ _ t => t.1⟩
  let f : X × Y → X := Prod.fst
  have surj : Function.Surjective f := fun i => ⟨(i,Classical.choice nb),rfl⟩
  have cross : Across (product A B) A f := by
    intro i j l dt h
    exact (and_iff_right dt).trans (iff_of_eq (ite_eq_right h))
  refine Goal.reflect.mp (assemble w surj cross (Goal.reflect.mpr a) ?_)
  intro i
  obtain ⟨x,h⟩ := surj i
  have : Nonempty ↥(fiber f i) := ⟨⟨x,mem_fiber.mpr h⟩⟩
  let t : ↥(fiber f i) → Y := fun j => j.val.2
  have eq (a : ↥(fiber f i)) : a.val.1 = i := mem_fiber.mp a.property
  have inj : Function.Injective t := fun u v e => Subtype.ext (Prod.ext ((eq u).trans (eq v).symm) e)
  have id : Pull (product A B) (@Subtype.val _ (· ∈ fiber f i)) = Pull B t := by
    funext u v w
    simp only [Pull,product,eq,and_self,ite_true]
    apply propext
    refine and_iff_right_of_imp (fun h => ?_)
    obtain ⟨r,s,d⟩ := wb.2 _ _ _ h
    exact ⟨fun e => r (congrArg Prod.snd e),fun e => s (congrArg Prod.snd e),
      fun e => d (congrArg Prod.snd e)⟩
  rw [id]
  exact Goal.reflect.mpr (b.pull inj)

lemma wf_comb (n) : WellFormed (comb n) := by
  have swap {i j l} (t : comb n i j l) : comb n j i l :=
    ⟨⟨t.1.1.symm,t.1.2.2,t.1.2.1⟩,t.2.2,t.2.1⟩
  exact ⟨fun _ _ _ => ⟨swap,swap⟩,fun _ _ _ t => t.1⟩

lemma tree_comb (n) : ReflectCap (comb (n+1)) 0 := by
  induction n with
  | zero => exact subsingleton_reflect (wf_comb _) (by simp) _
  | succ n ih =>
    let f := fun i : Fin (n+2) => decide (i.val = 0)
    have surj : Function.Surjective f := by
      rintro (_|_)
      · exact ⟨1,rfl⟩
      exact ⟨0,rfl⟩
    have cross : Across (comb (n+2)) (fun (_ _ _ : Bool) => False) f := by
      intro i j l dt t
      simp only [f,comb,DistinctTriple,or_false,decide_eq_decide] at dt t ⊢
      omega
    refine Goal.reflect.mp (assemble (wf_comb _) surj cross (Goal.reflect.mpr split_base) ?_)
    intro i
    obtain ⟨x,h⟩ := surj i
    have : Nonempty ↥(fiber f i) := ⟨⟨x,mem_fiber.mpr h⟩⟩
    have eq (v : ↥(fiber f i)) : f v.val = i := mem_fiber.mp v.property
    let t := fun v : ↥(fiber f i) => (⟨v.val.val - 1,by omega⟩ : Fin (n+1))
    have inj : Function.Injective t := by
      intro a b e
      apply Subtype.ext
      have r := eq a
      have s := eq b
      have d := show a.val.val - 1 = b.val.val - 1 from congrArg Fin.val e
      have h := r.trans s.symm
      simp only [f,decide_eq_decide] at h
      omega
    have id : Pull (comb (n+2)) (@Subtype.val _ (· ∈ fiber f i)) = Pull (comb (n+1)) t := by
      funext a b c
      have r := eq a
      have s := eq b
      have p := eq c
      have a1 := r.trans s.symm
      have a2 := r.trans p.symm
      simp only [f,decide_eq_decide] at a1 a2
      apply propext
      simp only [Pull,comb,DistinctTriple,t,ne_eq,Fin.ext_iff,Fin.lt_def]
      omega
    rw [id]
    exact Goal.reflect.mpr (ih.pull inj)

lemma tree_skeleton [Fintype V] (h : ReflectCap U 0) (n) : ReflectCap (skeleton U n) 0 := by
  classical
  exact product_tree split_base (product_tree split_base (product_tree split_base
    (product_tree h (tree_comb n))))

end ReflectiveLevel.Hard
