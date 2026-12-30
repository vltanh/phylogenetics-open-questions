module

public import RootedEdgeSupport.Scope
public import RootedEdgeSupport.Support

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

lemma key_names {K : Type v} [DecidableEq K] (p : Renaming) (G : Graph A)
    (a a' : Token A → K) (compatible : ∀ t, a' (token p t) = a t) :
    keys (names p G) a' = keys G a := by
  rw [keys,keys,names,image_image]
  exact image_congr (fun x _ => compatible x)

lemma count_names {K : Type v} [DecidableEq K] (p : Renaming) (G : Graph A)
    (a a' : Token A → K) (compatible : ∀ t, a' (token p t) = a t) (k : K) :
    (copies (names p G) a' k).card = (copies G a k).card := by
  rw [copies,copies,names,filter_image,card_image_of_injective _ (token_inj p)]
  exact congrArg Finset.card (filter_congr (fun t _ => by rw [compatible]))

theorem agreement_invariance {A : Type u} [DecidableEq A] (G H : Graph A)
    (p q : Renaming) (r : ℕ) (s : Bool) :
    matched r s (names p G) (names q H) = matched r s G H := by
  classical
  have comp (U : Graph A) (a : Renaming) := fun t => context_invariance U t a r s
  unfold matched overlap
  rw [key_names _ _ _ _ (comp G p)]
  exact sum_congr rfl fun k _ => congrArg₂ min
    (count_names _ _ _ _ (comp G p) k) (count_names _ _ _ _ (comp H q) k)

open Classical in
theorem support_invariance {A : Type u} [DecidableEq A] {B : Type v} (G : Graph A)
    (S : B → Graph A) (I : Finset B) (w : B → ℚ) (p : Renaming) (q : B → Renaming)
    (r : ℕ) (s : Bool) (t : Token A) :
    support (names p G) (context r s (names p G)) I w (fun i => names (q i) (S i))
      (fun i => context r s (names (q i) (S i))) (token p t) =
      support G (context r s G) I w S (fun i => context r s (S i)) t := by
  classical
  have comp (U : Graph A) (a : Renaming) := fun t => context_invariance U t a r s
  unfold support share
  refine congrArg (fun n => n / (∑ i ∈ I, w i)) (sum_congr rfl ?_)
  intro i _
  rw [context_invariance G t p r s,count_names p G _ _ (comp G p),
    count_names _ _ _ _ (comp (S i) (q i))]

end Net

end RootedEdgeSupport
