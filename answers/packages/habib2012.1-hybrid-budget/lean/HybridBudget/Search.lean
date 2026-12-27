module

public import HybridBudget.Normalize
public import HybridBudget.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {N : Network} {n : ℕ}
open scoped Classical

lemma leaf_card (h : BinaryOn N X) :
    (univ.filter (fun v => N.taxon v ≠ none)).card = X.card := by
  let tag := fun v => (N.taxon v).getD 0
  have eq : ∀ v, N.taxon v ≠ none → N.taxon v = some (tag v) := by
    intro v
    unfold tag
    cases N.taxon v <;> simp
  apply card_bij (fun v _ => tag v)
  · exact fun v e => (h.2.2.1 _).mpr ⟨v,eq v (mem_filter.mp e).2⟩
  · intro a ha b hb t
    exact h.2.2.2.1 _ _ _ (eq a (mem_filter.mp ha).2) (t.symm ▸ eq b (mem_filter.mp hb).2)
  intro y hy
  obtain ⟨v,e⟩ := (h.2.2.1 _).mp hy
  exact ⟨v,by simp [e],by simp [tag,e]⟩

theorem vertexCount {N : Network} {X : Finset ℕ} (h : BinaryOn N X) :
    N.size + 1 = 2 * X.card + 2 * count N := by
  have input : ∑ v, indeg N v = N.arcs.card := by
    simpa [indeg] using (sum_fiberwise N.arcs Prod.snd (fun _ => 1 : _ → ℕ))
  have output : ∑ v, outdeg N v = N.arcs.card := by
    simpa [outdeg] using (sum_fiberwise N.arcs Prod.fst (fun _ => 1 : _ → ℕ))
  have point (v : Fin N.size) :
      indeg N v + 1 + (if v = N.root then 1 else 0) =
      outdeg N v + (if N.taxon v ≠ none then 2 else 0) + (if Retic N v then 2 else 0) := by
    have p := h.2.2.2.2 v
    split at p
    next e =>
      subst v
      have z := p.1
      rcases p.2 with q|q
      · simp [Retic,z,q.2.1,q.2.2]
      simp [Retic,z,q.2,q.1]
    next e =>
      rcases p with q|q|q <;> simp [e,Retic,q.1,q.2.1,q.2.2]
  have eq := sum_congr (s₁:=univ) rfl (fun v _ => point v)
  simp only [sum_add_distrib,input,output,← sum_filter,sum_const,leaf_card h] at eq
  have root : (univ.filter (fun v => v = N.root)) = {N.root} := by ext;simp
  simp [root] at eq
  have cc : (univ.filter fun a => Retic N a).card = count N := rfl
  rw [cc] at eq
  omega

theorem codeCount (X : Finset ℕ) (n : ℕ) :
    Fintype.card (Code X n) = n * (((n+1)*(n+1)*(X.card+1))^n) := by
  simp [Code]

lemma enc_two {P : V → Prop} (h : Two P) :
    ∃ a b : Option V, ∀ v, a = some v ∨ b = some v ↔ P v := by
  by_cases one : One P
  · by_cases ex : ∃ v, P v
    · obtain ⟨v,hv⟩ := ex
      refine ⟨some v,none,?_⟩
      intro x
      simpa using show v = x ↔ P x from ⟨fun e => e ▸ hv,one hv⟩
    exact ⟨none,none,by push Not at ex;simp [ex]⟩
  obtain ⟨u,v,hu,hv,e⟩ := fail_one one
  refine ⟨some u,some v,?_⟩
  intro w
  simp only [Option.some.injEq]
  exact ⟨by rintro (rfl|rfl) <;> assumption,fun q => (h hu hv q e).imp Eq.symm Eq.symm⟩

lemma encodes (h : BinaryOn N X) : ∃ c : Code X N.size, decode c = N := by
  choose a b edge using (fun v => enc_two ((frame_of_binary h).pin v))
  have hm (v : Fin N.size) : ∃ o : Option X, o.map Subtype.val = N.taxon v := by
    cases e : N.taxon v with
    | none => exact ⟨none,rfl⟩
    | some x => exact ⟨some ⟨x,(h.2.2.1 x).mpr ⟨v,e⟩⟩,rfl⟩
  choose f hf using hm
  refine ⟨(N.root,fun v => ((a v,b v),f v)),?_⟩
  have edges :
      (univ.filter fun p : Fin N.size × Fin N.size =>
        a p.2 = some p.1 ∨ b p.2 = some p.1) = N.arcs := by
    ext ⟨u,v⟩
    simpa [Inp,Arc] using edge v u
  unfold decode
  dsimp only
  rw [edges,funext hf]

end HybridBudget
