module

public import DistanceMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}

lemma Cactus.joins.rev (m : N.joins e x y) : N.joins e y x := m.symm

lemma Cactus.joins.left (m : N.joins e x y) : N.incident e x := by
  rcases m with f|f <;> simp [incident,f]

lemma Cactus.joins.right (m : N.joins e x y) : N.incident e y := m.rev.left

lemma Cactus.joins.cases (m : N.joins e x y) (v : N.incident e z) : z = x ∨ z = y := by
  rcases m with f|f <;> simp [incident,f] at v <;> tauto

lemma Cactus.joins.unique (m : N.joins e x y) (v : N.joins e x z) : y = z := by
  unfold Cactus.joins at *
  grind

lemma Cactus.incident.join (v : N.incident e x) : ∃ y, N.joins e x y := by
  rcases v with f|f
  · exact ⟨(N.ends e).2,Or.inl (by rw [f])⟩
  exact ⟨(N.ends e).1,Or.inr (by rw [f])⟩

lemma both_join (N : Cactus X V E H) (e : E) : N.joins e (N.ends e).1 (N.ends e).2 :=
  Or.inl rfl

def Cactus.reach (N : Cactus X V E H) (P : E → Prop) :=
  Relation.ReflTransGen (fun a b => ∃ e, P e ∧ N.joins e a b)

lemma Cactus.reach.refl (N : Cactus X V E H) (P : E → Prop) (x : V) : N.reach P x x :=
  Relation.ReflTransGen.refl

lemma Cactus.joins.step (m : N.joins e x y) (g : P e) : N.reach P x y :=
  Relation.ReflTransGen.single ⟨e,g,m⟩

lemma Cactus.reach.comp (m : N.reach P x y) (n : N.reach P y z) : N.reach P x z :=
  Relation.ReflTransGen.trans m n

lemma Cactus.reach.rev (m : N.reach P x y) : N.reach P y x := by
  induction m with
  | refl => exact .refl _ _ _
  | tail _ u ih =>
    obtain ⟨e,k,g⟩ := u
    exact (g.rev.step k).comp ih

lemma Cactus.reach.mono (m : N.reach P x y) (v : ∀ e, P e → T e) : N.reach T x y := by
  induction m with
  | refl => exact .refl _ _ _
  | tail _ u ih =>
    obtain ⟨e,k,g⟩ := u
    exact ih.comp (g.step (v _ k))

lemma Cactus.reach.iff_of (m : N.reach P x y)
    (v : ∀ e a b, P e → N.joins e a b → (U a ↔ U b)) : U x ↔ U y := by
  induction m with
  | refl => exact Iff.rfl
  | tail _ u ih =>
    obtain ⟨e,k,g⟩ := u
    exact ih.trans (v e _ _ k g)

lemma Cactus.reach.witness (m : N.reach P x y) (v : ¬(U x ↔ U y)) :
    ∃ e a b, N.reach P x a ∧ P e ∧ N.joins e a b ∧ ¬(U a ↔ U b) := by
  induction m with
  | refl => exact False.elim (v Iff.rfl)
  | @tail c d m u ih =>
    obtain ⟨e,k,g⟩ := u
    by_cases n : U c ↔ U d
    · exact ih (fun b => v (b.trans n))
    exact ⟨e,c,d,m,k,g,n⟩

def Cactus.treeEdge (N : Cactus X V E H) (e : E) := ∀ h, e ∉ N.cycle h

def Cactus.tip (N : Cactus X V E H) (v : V) := ∃ x, N.leaf x = v

variable [Fintype E] [DecidableEq E]

lemma Cactus.valid.ne (n : N.valid) (m : N.joins e x y) : x ≠ y := by
  intro f
  obtain l|l := m <;> exact n.1 e (by simp [l,f])

lemma Cactus.valid.same (n : N.valid) (m : N.joins e x y) (b : N.joins f x y) :
    e = f := n.2.1 _ _ _ _ m b

lemma Cactus.valid.connected (n : N.valid) (x y : V) : ∃ es, N.simplePath x y es :=
  n.2.2.1 x y

lemma Cactus.valid.degree (n : N.valid) (v : V) :
    letI := Classical.propDecidable
    (univ.filter (fun e => N.incident e v)).card = if N.tip v then 1 else 3 := by
  classical
  exact n.2.2.2.1 v

lemma Cactus.valid.full (n : N.valid) (c : N.simpleCycle es) :
    ∃ h, es.toFinset = N.cycle h := n.2.2.2.2.1 _ c

lemma Cactus.valid.circular (n : N.valid) (h : H) :
    ∃ es, N.simpleCycle es ∧ 4 ≤ es.length ∧ es.toFinset = N.cycle h :=
  n.2.2.2.2.2.1 h

lemma Cactus.valid.only (n : N.valid) (i : N.cycleAt h x) (j₀ : N.cycleAt j x) : h = j := by
  by_contra l
  exact n.2.2.2.2.2.2.1 _ _ _ l i j₀

lemma Cactus.valid.one (n : N.valid) (m : e ∈ N.cycle h) (v : e ∈ N.cycle j) : h = j :=
  n.only (x := (N.ends e).1) ⟨e,m,Or.inl rfl⟩ ⟨e,v,Or.inl rfl⟩

lemma Cactus.valid.distinct (n : N.valid) (h : H) : N.incoming h false ≠ N.incoming h true :=
  n.2.2.2.2.2.2.2.1 h

lemma Cactus.valid.entrance (n : N.valid) (h : H) (u : Bool) :
    N.incoming h u ∈ N.cycle h ∧ N.incident (N.incoming h u) (N.hybrid h) :=
  n.2.2.2.2.2.2.2.2.1 h u

lemma Cactus.valid.out (n : N.valid) (h : H) :
    N.incident (N.bridge h) (N.hybrid h) ∧ N.treeEdge (N.bridge h) :=
  n.2.2.2.2.2.2.2.2.2 h

end
end DistanceMoments
