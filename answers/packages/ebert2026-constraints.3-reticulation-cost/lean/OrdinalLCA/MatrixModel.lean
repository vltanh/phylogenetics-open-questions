module

public import OrdinalLCA.Encode
public import OrdinalLCA.Ranking

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace MatrixModel

variable {r n : ℕ} {A B : Square r} {mode : Mode}

lemma no_reverse (A : Square r) (mode : Mode) (i j : Fin r) :
    ¬ Relation.TransGen (table A mode).required (.inl i) (.inr j) := by
  intro h
  cases h with
  | single he => obtain ⟨_, _, _, he, _⟩ := he; contradiction
  | tail _ he => obtain ⟨_, _, _, he, _⟩ := he; contradiction

lemma forced {i j : Fin r} (h : A i j = true) {E : Edges n} {l : Taxa r ↪ Fin n}
    (hm : network (table A mode) E l) :
    ∃ u v, LCA E (l none) (l (some (.inr j))) u ∧
      LCA E (l none) (l (some (.inl i))) v ∧ Below E u v ∧ u ≠ v := by
  obtain ⟨u, v, hu, hv, hlt⟩ := hm.2.2.2.1 (.inr j) (.inl i) ⟨i, j, rfl, rfl, h⟩
  rw [ite_eq_right (no_reverse A mode i j)] at hlt
  exact ⟨u, v, hu, hv, hlt⟩

lemma determines {i j : Fin r} {E : Edges n} {l : Taxa r ↪ Fin n}
    (ha : network (table A mode) E l) (hb : network (table B mode) E l)
    (h : A i j = true) : B i j = true := by
  obtain ⟨u, v, hu, hv, hlt, hn⟩ := forced h ha
  by_contra h'
  have hf : B i j = false := Bool.eq_false_iff.mpr h'
  exact hn ((hb.2.2.2.2 (.inr j) (.inl i) ⟨i, j, rfl, rfl, hf⟩).2 u v hu hv hlt).1

abbrev V (r : ℕ) := Taxa r ⊕ Taxa r

def stage : V r → ℕ
  | .inl none => 0
  | .inl (some (.inl _)) => 1
  | .inl (some (.inr _)) => 2
  | .inr _ => 3

def arc (A : Square r) : V r → V r → Prop
  | .inl none, .inl (some _) => True
  | .inl _, .inr none => True
  | .inl (some p), .inr (some q) => p = q
  | .inl (some (.inl i)), .inl (some (.inr j)) => A i j = true
  | _, _ => False

lemma inc {x y : V r} (h : arc A x y) : stage x < stage y := by
  rcases x with (_|(_|_))|_ <;> rcases y with (_|(_|_))|(_|_) <;>
    simp [arc, stage] at h ⊢

variable (A : Square r) (e : V r ≃ Fin n)

def graph : Edges n := fun u v => decide (arc A (e.symm u) (e.symm v))

lemma edge {x y : V r} : graph A e (e x) (e y) = true ↔ arc A x y := by simp [graph]

lemma ordered (h : ∀ a b, stage a < stage b → e a < e b) : Topological (graph A e) := by
  intro u v h'
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  exact h _ _ (inc ((edge A e).mp h'))

lemma tip (x : Taxa r) : outdegree (graph A e) (e (.inr x)) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  exact (edge A e).mp (mem_filter.mp hy).2

lemma paths (i j : Fin r) :
    Below (graph A e) (e (.inl (some (.inr j)))) (e (.inl (some (.inl i)))) ↔ A i j = true := by
  refine ⟨fun h => ?_, fun h => Below.edge ((edge A e).mpr h)⟩
  obtain ⟨u, he, hu⟩ := h.first (by simp)
  obtain ⟨x, rfl⟩ := e.surjective u
  have hw := (edge A e).mp he
  rcases x with (_|(_|k))|x
  · contradiction
  · contradiction
  · by_cases hk : k = j
    · exact hk ▸ (show A i k = true from hw)
    obtain ⟨v, hv, hv'⟩ := hu.first (by simp [hk])
    obtain ⟨z, rfl⟩ := e.surjective v
    have hz := (edge A e).mp hv
    cases z with
    | inl z => rcases z with _|(_|_) <;> contradiction
    | inr z => simpa using hv'.leaf (tip A e z)
  simpa using hu.leaf (tip A e x)

def labels : Taxa r ↪ Fin n :=
  ⟨fun x => e (.inr x), fun _ _ h => Sum.inr.inj (e.injective h)⟩

lemma lca (p : Side r) :
    LCA (graph A e) (labels e none) (labels e (some p)) (e (.inl (some p))) := by
  refine ⟨Below.edge ((edge A e).mpr trivial), Below.edge ((edge A e).mpr rfl), ?_⟩
  intro v hx hp
  have hn : labels e (some p) ≠ v := by
    rintro rfl
    exact (by simp : (none : Taxa r) ≠ some p) ((labels e).injective (hx.leaf (tip A e _)))
  obtain ⟨u, hu, he⟩ := hp.last hn
  obtain ⟨x, rfl⟩ := e.surjective u
  have hw := (edge A e).mp he
  rcases x with (_|q)|x
  · contradiction
  · exact (show q = p from hw) ▸ hu
  contradiction

end MatrixModel
end OrdinalLCA
