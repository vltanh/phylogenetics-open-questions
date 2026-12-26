import NelpPairs.Depth
import NelpPairs.Branches

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

variable {N : Network n m} {t : ℝ}

lemma depthEnd (hp : follows N.graph u x p) (ne : u ≠ x) :
    depth p x t ↔ t = pathLength p := by
  induction p generalizing u t with
  | nil => exact (ne (nilPath.mp hp)).elim
  | cons e p ih =>
    obtain ⟨i,l,j⟩ := e
    obtain ⟨_,_,a⟩ := consPath.mp hp
    by_cases eq : j = x
    · subst j
      have z : p = [] := by_contra fun h => N.acyclic _ (reach a h)
      simp [z,depth]
    simp only [depth,Ne.symm eq,false_and,false_or,ih a eq,lengthCons]
    constructor <;> intro <;> linarith

lemma leafFrom (N : Network n m) (v : Vert n) (hv : v ∈ N.graph.vertices) :
    ∃ x p, follows N.graph v (N.labels x) p := by
  by_cases h : Sink N.graph v
  · obtain ⟨x,rfl⟩ := (N.leaves v).mp ⟨hv,h⟩
    exact ⟨x,[],by simp⟩
  unfold Sink at h
  push Not at h
  obtain ⟨w,a⟩ := h
  obtain ⟨x,p,hp⟩ := leafFrom N w (N.arcEndpoints v w a).2
  obtain ⟨l,hl⟩ := a
  exact ⟨x,_,consPath.mpr ⟨rfl,hl,hp⟩⟩
termination_by (Br.descendants N.graph v).card
decreasing_by exact Br.descendants_card_lt N a

lemma ends (h : TransGen (arc N.graph) u v) :
    u ∈ N.graph.vertices ∧ v ∈ N.graph.vertices := by
  induction h with
  | single e => exact N.arcEndpoints _ _ e
  | tail _ e ih => exact ⟨ih.1,(N.arcEndpoints _ _ e).2⟩

lemma rootClash (bad : ¬ Nelp N) :
    ∃ x p q, follows N.graph N.graph.root (N.labels x) p ∧
      follows N.graph N.graph.root (N.labels x) q ∧
      pathLength p = pathLength q ∧ p ≠ q := by
  unfold Nelp at bad
  push Not at bad
  obtain ⟨u,v,p,q,hp,hq,e,ne⟩ := bad
  have uv : TransGen (arc N.graph) u v := by
    by_cases z : p = []
    · exact reach hq fun h => ne (z.trans h.symm)
    exact reach hp z
  obtain ⟨hu,hv⟩ := ends uv
  obtain ⟨s,hs⟩ := N.rooted.2 u hu
  obtain ⟨x,r,hr⟩ := leafFrom N v hv
  exact ⟨x,_,_,appendPath hs (appendPath hp hr),appendPath hs (appendPath hq hr),
    by simp [e],by simpa⟩

lemma witness (hFree : FunnelFree N) (hp : follows N.graph N.graph.root x p)
    (hq : follows N.graph N.graph.root x q) (e : pathLength p = pathLength q)
    (ne : p ≠ q) :
    ∃ z t, (∃ a b, a ≠ b ∧ arc N.graph z a ∧ arc N.graph z b) ∧
      (∃ s, follows N.graph z x s) ∧ ¬ (depth p z t ↔ depth q z t) := by
  have nx : N.graph.root ≠ x := by
    intro eq
    subst x
    have z {s} (h : follows N.graph N.graph.root N.graph.root s) : s = [] :=
      by_contra fun ns => N.acyclic _ (reach h ns)
    exact ne ((z hp).trans (z hq).symm)
  have diff : ∃ z t, ¬ (depth p z t ↔ depth q z t) := by
    by_contra! same
    exact ne (identify hp hq same)
  obtain ⟨z,t,h⟩ := diff
  have nz : z ≠ x := by
    rintro rfl
    exact h (by rw [depthEnd hp nx,depthEnd hq nx,e])
  have hit : TransGen (arc N.graph) N.graph.root z ∧ ReflTransGen (arc N.graph) z x := by
    by_cases a : depth p z t
    · exact depthReach hp a
    exact depthReach hq (by_contra fun b => h (iff_of_false a b))
  have nr : z ≠ N.graph.root := by
    rintro rfl
    exact N.acyclic _ hit.1
  have zx : TransGen (arc N.graph) z x := (reflTransGen_iff_eq_or_transGen.mp hit.2).resolve_left (Ne.symm nz)
  obtain ⟨a,ha,_⟩ := TransGen.head'_iff.mp zx
  obtain ⟨s,hs,_⟩ := pathFrom zx
  exact ⟨z,t,(hFree z (ends hit.1).2 nr).resolve_left (fun sink => sink a ha),⟨s,hs⟩,h⟩

theorem survives (hFree : FunnelFree N) (x : Fin m)
    (hp : follows N.graph N.graph.root (N.labels x) p)
    (hq : follows N.graph N.graph.root (N.labels x) q)
    (e : pathLength p = pathLength q) (ne : p ≠ q) :
    ∃ y, x ≠ y ∧ ∀ R, PairReduction N x y R →
      ∃ a b, follows R.graph R.graph.root (R.labels 0) a ∧
        follows R.graph R.graph.root (R.labels 0) b ∧ pathLength a = pathLength p ∧
        pathLength b = pathLength q ∧ a ≠ b := by
  obtain ⟨z,t,h,d,k⟩ := witness hFree hp hq e ne
  obtain ⟨y,ny,_,kept⟩ := branch_retained N hFree z x h d
  refine ⟨y,Ne.symm ny,?_⟩
  intro R r
  obtain ⟨P,g,l,_,_,_,_,keep⟩ := Br.start N x y (Ne.symm ny)
  have steps := r.2.2.2.2
  have hx := (leaf R 0).1
  rw [← g] at steps
  have l0 := l.trans r.2.1.symm
  rw [← l0] at hx
  obtain ⟨a,ha,la,da⟩ := through steps hx (kept R r) (keep p hp) t
  obtain ⟨b,hb,lb,db⟩ := through steps hx (kept R r) (keep q hq) t
  rw [l0] at ha hb
  refine ⟨a,b,ha,hb,la.symm,lb.symm,?_⟩
  rintro rfl
  exact k (da.trans db.symm)

end NelpPairs.Trace

namespace NelpPairs
open Trace
variable {n m : ℕ}

theorem nelp_detected_by_pairs (N : Network n m) (hFree : FunnelFree N) :
    (Nelp N ↔ ∀ x y R, PairReduction N x y R → Nelp R) ∧
    (¬ Nelp N → ∃ x y, x ≠ y ∧
      ∀ R, PairReduction N x y R → ¬ Nelp R) := by
  have fail (h : ¬ Nelp N) : ∃ x y, x ≠ y ∧
      ∀ R, PairReduction N x y R → ¬ Nelp R := by
    obtain ⟨x,p,q,hp,hq,e,ne⟩ := rootClash h
    obtain ⟨y,nxy,s⟩ := survives hFree x hp hq e ne
    refine ⟨x,y,nxy,?_⟩
    intro R r good
    obtain ⟨a,b,ha,hb,la,lb,ab⟩ := s R r
    exact ab (good _ _ a b ha hb (by rw [la,lb,e]))
  refine ⟨⟨fun h _ _ _ r => (preserves r).1 h,?_⟩,fail⟩
  intro all
  by_contra bad
  obtain ⟨x,y,ne,f⟩ := fail bad
  obtain ⟨R,r⟩ := (restriction_observation N x y ne).1
  exact f R r (all x y R r)

end NelpPairs
