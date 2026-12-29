import NelpPairs.CutTree
import NelpPairs.Pruned

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

lemma hasCut (P : Network n m) (h : ¬ FunnelFree P) : ∃ v w, Cut P v w := by
  by_contra bad
  apply h
  intro v _ nr
  by_cases sink : Sink P.graph v
  · exact Or.inl sink
  unfold Sink at sink
  push Not at sink
  obtain ⟨w,hw⟩ := sink
  right
  by_contra un
  exact bad ⟨v,w,nr,hw,fun j hj => by_contra fun ne => un ⟨j,w,ne,hj,hw⟩⟩

lemma normalize (P : Network n m) :
    ∃ Q : Network n m, FunnelFree Q ∧ Q.labels = P.labels ∧
      ReflTransGen Suppress P.graph Q.graph := by
  by_cases free : FunnelFree P
  · exact ⟨P,free,rfl,.refl⟩
  obtain ⟨v,w,c⟩ := hasCut P free
  obtain ⟨Q,h,l,t⟩ := normalize c.network
  exact ⟨Q,h,l,.head c.step t⟩
termination_by P.graph.vertices.card
decreasing_by exact Finset.card_erase_lt_of_mem (P.arcEndpoints _ _ c.edge).1

lemma replay (P : Network n m) (chain : ReflTransGen Suppress P.graph H) :
    ∃ Q : Network n m, Q.graph = H ∧ Q.labels = P.labels ∧
      (Nelp P → Nelp Q) ∧ (TreeTopology P → TreeTopology Q) ∧
      ∀ i j h a b, PairDisplay Q i j h a b ↔ PairDisplay P i j h a b := by
  induction chain with
  | refl => exact ⟨P,rfl,rfl,id,id,fun _ _ _ _ _ => Iff.rfl⟩
  | tail prev step ih =>
    obtain ⟨A,rfl,l,na,ta,oa⟩ := ih
    obtain ⟨v,w,_,nr,edge,out,rfl⟩ := step
    let c : Cut A v w := ⟨nr,edge,out⟩
    exact ⟨c.network,rfl,l,c.nelp ∘ na,c.tree ∘ ta,
      fun i j h a b => (c.obs i j h a b).trans (oa i j h a b)⟩

lemma net_eq (P Q : Network n 2) (e : P.graph = Q.graph)
    (l : P.labels 0 = Q.labels 0) (r : P.labels 1 = Q.labels 1) : P = Q := by
  have eq : P.labels = Q.labels := by
    ext i : 1
    fin_cases i
    · exact l
    exact r
  cases P
  cases Q
  congr

variable {N : Network n m} {a b : Fin m} {R : Network n 2}

lemma preserves (h : PairReduction N a b R) :
    (Nelp N → Nelp R) ∧ (TreeTopology N → TreeTopology R) ∧
    ∀ s t u, PairDisplay R 0 1 s t u ↔ PairDisplay N a b s t u := by
  obtain ⟨P,g,l,r,np,tp,op,_⟩ := Br.start N a b h.1
  obtain ⟨ne,ll,rr,_,steps⟩ := h
  rw [← g] at steps
  obtain ⟨Q,e,lq,nq,tq,oq⟩ := replay P steps
  have eq := net_eq Q R e (by rw [lq,l,ll]) (by rw [lq,r,rr])
  subst R
  exact ⟨nq ∘ np,tq ∘ tp,fun s t u => (oq 0 1 s t u).trans (op s t u)⟩

end NelpPairs.Trace

namespace NelpPairs
open Trace
variable {n m k : ℕ}

theorem restriction_observation (N : Network n m) (x y : Fin m) (hxy : x ≠ y) :
    (∃ R, PairReduction N x y R) ∧
    (∀ R, PairReduction N x y R →
      ∀ h p q, PairDisplay R 0 1 h p q ↔ PairDisplay N x y h p q) ∧
    ∀ h p q, PairDisplay N x y h p q ↔ ∃ D, Displays N D ∧
      h = D.2 x y ∧ p = D.1 x - h ∧ q = D.1 y - h := by
  refine ⟨?_,fun _ h => (preserves h).2.2,obs N x y⟩
  obtain ⟨P,g,l,r,_⟩ := Br.start N x y hxy
  obtain ⟨Q,f,e,steps⟩ := normalize P
  exact ⟨Q,hxy,by rw [e,l],by rw [e,r],f,g ▸ steps⟩

end NelpPairs
