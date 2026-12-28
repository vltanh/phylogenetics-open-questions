module

public import NelpRecognition.Vocabulary
public import NelpRecognition.Arms
public import NelpRecognition.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open NelpRecognition.Metric NelpRecognition.Metric.Trace Finset
open scoped Classical

variable {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {u v : Vert n} {p q : Metric.WeightedPath n}

theorem displayed_code {p : Fin m → Metric.WeightedPath n} (hp : pathsMap N p) :
    Displays N (labelsCode p) := by
  exact ⟨p,hp.1,hp.2,fun _ => rfl,fun _ _ => rfl⟩

theorem exposes (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root v p) (hq : follows N.graph v (N.labels x) q)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b) :
    Metric.pathLength p ∈ forksAt S x := by
  obtain ⟨y,ne,a,b,P,Q,_,⟨l,hl⟩,⟨k,hk⟩,hP,hQ,dis⟩ :=
    Br.choose_arms N hf v x branch ⟨q,hq⟩
  have i : follows N.graph v (N.labels x) ((v,l,a)::P) := consPath.mpr ⟨rfl,hl,hP⟩
  have j : follows N.graph v (N.labels y) ((v,k,b)::Q) := consPath.mpr ⟨rfl,hk,hQ⟩
  have sep : ∀ e ∈ (v,l,a)::P, ∀ f ∈ (v,k,b)::Q, e.2.2 ≠ f.2.2 := by
    intro e he f h' eq
    apply dis e.2.2
    · rcases List.mem_cons.mp he with rfl|h
      · exact .inl rfl
      exact .inr ⟨_,h,rfl⟩
    · rw [eq]
      rcases List.mem_cons.mp h' with rfl|h
      · exact .inl rfl
      exact .inr ⟨_,h,rfl⟩
  obtain ⟨cp,eq⟩ := joinFork N.acyclic hp i j sep
  obtain ⟨f,paths,c,fx,fy⟩ := extend (N := N) (appendPath hp i) (appendPath hp j) cp
  have hm := (hs _).mp (displayed_code (N := N) (p := f) ⟨paths,c⟩)
  refine mem_biUnion.mpr ⟨_,hm,mem_image.mpr ⟨y,by simp [ne],?_⟩⟩
  change commonPrefixLength (f x) (f y) = _
  rwa [fx,fy]

lemma branch_of_suffix
    (hq : follows N.graph v (N.labels x) q) (hf : FunnelFree N)
    (ne : v ≠ N.graph.root) (tail : q ≠ []) :
    ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b := by
  cases q with
  | nil => contradiction
  | cons e q =>
    obtain ⟨a,w,b⟩ := e
    obtain ⟨eq,hw,_⟩ := consPath.mp hq
    subst v
    have hab : arc N.graph a b := ⟨w,hw⟩
    exact (hf a (N.arcEndpoints _ _ hab).1 ne).resolve_left (fun h => h b hab)

theorem prefix_observed (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root v p) (hq : follows N.graph v (N.labels x) q) :
    Metric.pathLength p ∈ catalogueDepths S := by
  rw [catalogueDepths]
  by_cases e : v = N.graph.root
  · subst v
    have : p = [] := by_contra fun h => N.acyclic _ (reach hp h)
    simp [this]
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨x,mem_univ _,?_⟩)
  by_cases z : q = []
  · subst q
    rw [nilPath] at hq
    subst v
    obtain ⟨f,h,c,fx,_⟩ := extend (N := N) hp hp (selfCompat N.acyclic hp)
    have hm := (hs _).mp (displayed_code (N := N) (p := f) ⟨h,c⟩)
    refine mem_biUnion.mpr ⟨_,hm,mem_image.mpr ⟨x,mem_univ _,?_⟩⟩
    change commonPrefixLength (f x) (f x) = _
    rw [fx,commonSelf]
  obtain ⟨d,hd,h⟩ := mem_biUnion.mp (exposes hf hs hp hq (branch_of_suffix hq hf e z))
  obtain ⟨y,_,he⟩ := mem_image.mp h
  exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨y,mem_univ _,he⟩⟩

theorem option_observed (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root (N.labels x) p) (e : Step n) (he : e ∈ p) :
    e.2.1 ∈ alphabet S := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨a,w,b⟩ := e
  obtain ⟨v,h,t⟩ := splitPath hp
  obtain ⟨eq,hw,hb⟩ := consPath.mp t
  subst v
  have first : follows N.graph a b [(a,w,b)] := consPath.mpr ⟨rfl,hw,nilPath.mpr rfl⟩
  apply option_difference _ w (Metric.pathLength l) (prefix_observed hf hs h t) _
    (N.positive _ _ _ hw)
  simpa using prefix_observed hf hs (appendPath h first) hb

end NelpRecognition
