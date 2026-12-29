module

public import NelpRecognition.Metric

set_option autoImplicit false

@[expose] public section

namespace NelpRecognition.Metric.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

@[simp] lemma nilPath : follows G u v [] ↔ u = v := by rw [follows]

@[simp] lemma consPath {a b : Vert n} {l : ℝ} :
    follows G u v ((a,l,b)::p) ↔ u = a ∧ l ∈ G.weights a b ∧ follows G b v p := by
  rw [follows]

lemma appendPath (hp : follows G u v p) (hq : follows G v w q) :
    follows G u w (p ++ q) := by
  induction p generalizing u with
  | nil => simpa [nilPath.mp hp]
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨h,e,t⟩ := consPath.mp hp
    exact consPath.mpr ⟨h,e,ih t⟩

lemma splitPath (hp : follows G u v (p ++ q)) :
    ∃ a, follows G u a p ∧ follows G a v q := by
  induction p generalizing u with
  | nil => exact ⟨u, by simp, hp⟩
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨h,e,t⟩ := consPath.mp hp
    obtain ⟨c,x,y⟩ := ih t
    exact ⟨c,consPath.mpr ⟨h,e,x⟩,y⟩

@[simp] lemma lengthAppend (p q : WeightedPath n) :
    pathLength (p ++ q) = pathLength p + pathLength q := by simp [pathLength]

@[simp] lemma lengthNil : pathLength ([] : WeightedPath n) = 0 := by simp [pathLength]

@[simp] lemma lengthCons (e : Step n) (p : WeightedPath n) :
    pathLength (e::p) = e.2.1 + pathLength p := by simp [pathLength]

lemma reach (hp : follows G u v p) (ne : p ≠ []) : TransGen (arc G) u v := by
  induction p generalizing u with
  | nil => contradiction
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    have ab : arc G u b := ⟨l,h⟩
    by_cases e : p = []
    · subst p
      rw [← nilPath.mp t]
      exact .single ab
    exact .head ab (ih t e)

lemma reachHead (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    TransGen (arc G) u e.2.2 := by
  induction p generalizing u with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    have ab : arc G u b := ⟨l,h⟩
    rcases List.mem_cons.mp he with rfl|m
    · exact .single ab
    exact .head ab (ih t m)

lemma headEnd (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    ReflTransGen (arc G) e.2.2 v := by
  induction p generalizing u with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨_,_,t⟩ := consPath.mp hp
    rcases List.mem_cons.mp he with rfl|m
    · by_cases g : p = []
      · subst p
        rw [← nilPath.mp t]
      exact (reach t g).to_reflTransGen
    exact ih t m

lemma distinct (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p)
    (hq : follows G v w q) : ∀ e ∈ p, ∀ f ∈ q, e.2.2 ≠ f.2.2 := by
  intro e he f hf eq
  have h := headEnd hp he
  rw [eq] at h
  exact acy v ((reachHead hq hf).trans_left h)

lemma selfCompat (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p) :
    compatible p p := by
  induction p generalizing u with
  | nil => intro e he; contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨_,_,t⟩ := consPath.mp hp
    have h : ∀ e ∈ p, e.2.2 ≠ b := by
      intro e he eq
      have r := reachHead t he
      rw [eq] at r
      exact acy _ r
    intro e he f hf eq
    rcases List.mem_cons.mp he with rfl|m <;> rcases List.mem_cons.mp hf with rfl|k
    · rfl
    · exact (h f k eq.symm).elim
    · exact (h e m eq).elim
    exact ih t e m f k eq

lemma symCompat (h : compatible p q) : compatible q p :=
  fun e he f hf eq => (h f hf e he eq.symm).symm

end NelpRecognition.Metric.Trace

namespace NelpRecognition.Metric.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

@[simp] lemma commonCons (e : Step n) (p q : WeightedPath n) :
    commonPrefixLength (e::p) (e::q) = e.2.1 + commonPrefixLength p q := by
  simp [commonPrefixLength]

lemma commonDiff {e f : Step n} (h : e ≠ f) (p q : WeightedPath n) :
    commonPrefixLength (e::p) (f::q) = 0 := by
  simp [commonPrefixLength,h]

@[simp] lemma commonSelf (p : WeightedPath n) :
    commonPrefixLength p p = pathLength p := by
  induction p with
  | nil => simp [commonPrefixLength]
  | cons a p ih => simp [ih]

lemma commonSymm (p q : WeightedPath n) :
    commonPrefixLength p q = commonPrefixLength q p := by
  induction p generalizing q with
  | nil => simp [commonPrefixLength]
  | cons a p ih =>
    cases q with
    | nil => simp [commonPrefixLength]
    | cons b q =>
      by_cases e : a = b
      · subst b; simp [ih q]
      rw [commonDiff e,commonDiff (Ne.symm e)]

lemma commonApp (p q r : WeightedPath n) :
    commonPrefixLength (p ++ q) (p ++ r) = pathLength p + commonPrefixLength q r := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih,add_assoc]

lemma joinFork (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p)
    (hq : follows G v x q) (hr : follows G v y r)
    (dis : ∀ e ∈ q, ∀ f ∈ r, e.2.2 ≠ f.2.2) :
    compatible (p ++ q) (p ++ r) ∧ commonPrefixLength (p ++ q) (p ++ r) = pathLength p := by
  constructor
  · intro e he f hf e'
    rcases List.mem_append.mp he with a|a <;> rcases List.mem_append.mp hf with b|b
    · exact selfCompat acy hp e a f b e'
    · exact (distinct acy hp hr e a f b e').elim
    · exact (distinct acy hp hq f b e a e'.symm).elim
    exact (dis e a f b e').elim
  rw [commonApp]
  have h : commonPrefixLength q r = 0 := by
    cases q with
    | nil => simp [commonPrefixLength]
    | cons a q =>
      cases r with
      | nil => simp [commonPrefixLength]
      | cons b r =>
        exact commonDiff (fun e => dis a (by simp) b (by simp) (by rw [e])) q r
  rw [h,add_zero]

lemma lastPath {e : Step n} (hp : follows G u v (p ++ [e])) :
    follows G u e.1 p ∧ e.2.1 ∈ G.weights e.1 e.2.2 ∧ e.2.2 = v := by
  obtain ⟨a,x,y⟩ := splitPath hp
  obtain ⟨i,l,j⟩ := e
  obtain ⟨rfl,h,t⟩ := consPath.mp y
  exact ⟨x,h,nilPath.mp t⟩

lemma sameEnd (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p)
    (hq : follows G u v q) (h : compatible p q) : p = q := by
  induction p using List.reverseRecOn generalizing v q with
  | nil =>
    have e := nilPath.mp hp
    subst v
    exact (by_contra fun he => acy _ (reach hq he) : q = []).symm
  | append_singleton p e ih =>
    induction q using List.reverseRecOn with
    | nil =>
      have a := nilPath.mp hq
      subst v
      exact (acy _ (reach hp (by simp))).elim
    | append_singleton q f _ =>
      obtain ⟨x,_,a⟩ := lastPath hp
      obtain ⟨y,_,b⟩ := lastPath hq
      have eq := h e (by simp) f (by simp) (a.trans b.symm)
      subst f
      have t := ih x y (fun i hi j hj => h i (by simp [hi]) j (by simp [hj]))
      rw [t]

end NelpRecognition.Metric.Trace

namespace NelpRecognition.Metric.Br

variable {n m : ℕ}

noncomputable def descendants (G : Graph n) (a : Vert n) : Finset (Vert n) := by
  classical
  exact Finset.univ.filter (Relation.TransGen (arc G) a)

theorem mem_descendants {G : Graph n} {a b : Vert n} :
    b ∈ descendants G a ↔ Relation.TransGen (arc G) a b := by
  classical
  simp [descendants]

theorem descendants_card_lt_of_path (N : Network n m) {a b : Vert n}
    (hab : Relation.TransGen (arc N.graph) a b) :
    (descendants N.graph b).card < (descendants N.graph a).card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro c hc
    exact mem_descendants.mpr (hab.trans (mem_descendants.mp hc))
  · intro h
    exact N.acyclic b (mem_descendants.mp (h (mem_descendants.mpr hab)))

theorem descendants_card_lt (N : Network n m) {a b : Vert n} (hab : arc N.graph a b) :
    (descendants N.graph b).card < (descendants N.graph a).card :=
  descendants_card_lt_of_path N (.single hab)

theorem visited_cons {a b w : Vert n} {l : ℝ} {p : WeightedPath n} :
    visited a ((a, l, b) :: p) w ↔ a = w ∨ visited b p w := by
  simp [visited]

private theorem visited_descendant {G : Graph n} {a b w : Vert n} {p : WeightedPath n}
    (hp : follows G a b p) (hw : visited a p w) (hne : a ≠ w) :
    Relation.TransGen (arc G) a w := by
  induction p generalizing a with
  | nil => simp [visited, hne] at hw
  | cons e p ih =>
    rcases e with ⟨s, l, t⟩
    rw [follows] at hp
    rcases hp with ⟨rfl, hl, hp⟩
    have hat : arc G a t := ⟨l, hl⟩
    by_cases h : t = w
    · exact .single (h ▸ hat)
    exact .head hat (ih hp ((visited_cons.mp hw).resolve_left hne) h)

private def Tails (N : Network n m) (a b : Vert n) : Prop :=
  ∃ (x y : Fin m) (P Q : WeightedPath n), x ≠ y ∧
    follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
    ∀ w, visited a P w → ¬ visited b Q w

private theorem Tails.symm {N : Network n m} {a b : Vert n} (h : Tails N a b) :
    Tails N b a := by
  obtain ⟨x, y, P, Q, hxy, hP, hQ, hd⟩ := h
  exact ⟨y, x, Q, P, hxy.symm, hQ, hP, fun w hw hw' => hd w hw' hw⟩

private theorem tails_step (N : Network n m) (hFree : FunnelFree N)
    {a b : Vert n} (ha : a ∈ N.graph.vertices) (hb : b ∈ N.graph.vertices)
    (har : a ≠ N.graph.root) (hne : a ≠ b)
    (hle : (descendants N.graph b).card ≤ (descendants N.graph a).card)
    (ih : ∀ c, arc N.graph a c → c ≠ b → Tails N c b) :
    Tails N a b := by
  rcases hFree a ha har with h | ⟨c, d, hcd, hac, had⟩
  · have hzero : (descendants N.graph a).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨t, hat, _⟩ := Relation.TransGen.head'_iff.mp (mem_descendants.mp hw)
      exact h t hat
    have hs : Sink N.graph b := by
      intro w hw
      have hlt := descendants_card_lt N hw
      omega
    obtain ⟨x, hx⟩ := (N.leaves a).mp ⟨ha, h⟩
    obtain ⟨y, hy⟩ := (N.leaves b).mp ⟨hb, hs⟩
    refine ⟨x, y, [], [], ?_, by simpa [follows] using hx.symm,
      by simpa [follows] using hy.symm, ?_⟩
    · rintro rfl
      exact hne (hx.symm.trans hy)
    · simpa [visited] using hne.symm
  · obtain ⟨t, hat, htb⟩ : ∃ t, arc N.graph a t ∧ t ≠ b := by
      by_cases hc : c = b
      · exact ⟨d, had, hc ▸ hcd.symm⟩
      exact ⟨c, hac, hc⟩
    obtain ⟨x, y, P, Q, hxy, hP, hQ, hd⟩ := ih t hat htb
    obtain ⟨l, hl⟩ := hat
    refine ⟨x, y, (a, l, t) :: P, Q, hxy, ?_, hQ, ?_⟩
    · rw [follows]
      exact ⟨rfl, hl, hP⟩
    · intro w hw hw'
      rcases visited_cons.mp hw with rfl | ht
      · exact (not_lt_of_ge hle)
          (descendants_card_lt_of_path N (visited_descendant hQ hw' hne.symm))
      exact hd w ht hw'

/-- S1 Text, Proposition 4. Induct on the sum of the numbers of proper descendants,
advancing from the vertex with the larger number to a child distinct from the other vertex. -/
theorem disjoint_paths (N : Network n m) (hFree : FunnelFree N)
    {a b : Vert n} (ha : a ∈ N.graph.vertices) (hb : b ∈ N.graph.vertices)
    (har : a ≠ N.graph.root) (hbr : b ≠ N.graph.root) (hne : a ≠ b) :
    ∃ (x y : Fin m) (P Q : WeightedPath n), x ≠ y ∧
      follows N.graph a (N.labels x) P ∧ follows N.graph b (N.labels y) Q ∧
      ∀ w, visited a P w → ¬ visited b Q w := by
  change Tails N a b
  induction eq : (descendants N.graph a).card + (descendants N.graph b).card
      using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    rcases le_total (descendants N.graph b).card (descendants N.graph a).card with h | h
    · apply tails_step N hFree ha hb har hne h
      intro c hac hcb
      have hcr : c ≠ N.graph.root := fun e => N.noIncomingRoot a (e ▸ hac)
      have hlt := descendants_card_lt N hac
      exact ih _ (by omega) (N.arcEndpoints _ _ hac).2 hb hcr hbr hcb rfl
    · apply Tails.symm
      apply tails_step N hFree hb ha hbr hne.symm h
      intro c hbc hca
      have hcr : c ≠ N.graph.root := fun e => N.noIncomingRoot b (e ▸ hbc)
      have hlt := descendants_card_lt N hbc
      exact ih _ (by omega) (N.arcEndpoints _ _ hbc).2 ha hcr har hca rfl

end NelpRecognition.Metric.Br

namespace NelpRecognition.Metric.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

variable {N : Network n m}

lemma leaf (N : Network n m) (i : Fin m) :
    N.labels i ∈ N.graph.vertices ∧ Sink N.graph (N.labels i) :=
  (N.leaves _).mpr ⟨i,rfl⟩

lemma edgeValid (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    e.2.1 ∈ G.weights e.1 e.2.2 := by
  induction p generalizing u with
  | nil => contradiction
  | cons e' p ih =>
    obtain ⟨a,l,b⟩ := e'
    obtain ⟨_,m,t⟩ := consPath.mp hp
    rcases List.mem_cons.mp he with rfl|h
    · exact m
    exact ih t h

lemma parent (N : Network n m) (hv : v ∈ N.graph.vertices) (ne : v ≠ N.graph.root) :
    ∃ e : Step n, e.2.2 = v ∧ e.2.1 ∈ N.graph.weights e.1 v := by
  obtain ⟨p,hp⟩ := N.rooted.2 v hv
  cases p using List.reverseRecOn with
  | nil => exact (ne (nilPath.mp hp).symm).elim
  | append_singleton p e =>
    obtain ⟨_,h,t⟩ := lastPath hp
    subst v
    exact ⟨e,rfl,h⟩

def chosen (f : Vert n → Step n) (p : WeightedPath n) : Prop :=
  ∀ e ∈ p, f e.2.2 = e

lemma selection {i j : Fin m} (hp : follows N.graph N.graph.root (N.labels i) p)
    (hq : follows N.graph N.graph.root (N.labels j) q) (h : compatible p q) :
    ∃ f : Vert n → Step n, chosen f p ∧ chosen f q ∧
      ∀ v ∈ N.graph.vertices, v ≠ N.graph.root →
        (f v).2.2 = v ∧ (f v).2.1 ∈ N.graph.weights (f v).1 v := by
  let S := fun e => e ∈ p ∨ e ∈ q
  have uniq : ∀ e, S e → ∀ d, S d → e.2.2 = d.2.2 → e = d := by
    rintro e (a|a) d (b|b) eq
    · exact selfCompat N.acyclic hp e a d b eq
    · exact h e a d b eq
    · exact symCompat h e a d b eq
    exact selfCompat N.acyclic hq e a d b eq
  have pick (v : Vert n) : ∃ d : Step n, (∀ e, S e → e.2.2 = v → d = e) ∧
      (v ∈ N.graph.vertices → v ≠ N.graph.root →
        d.2.2 = v ∧ d.2.1 ∈ N.graph.weights d.1 v) := by
    by_cases ex : ∃ e, S e ∧ e.2.2 = v
    · obtain ⟨d,hd,rfl⟩ := ex
      refine ⟨d, fun e he eq => uniq _ hd _ he eq.symm, fun _ _ => ⟨rfl,?_⟩⟩
      exact hd.elim (fun a => edgeValid hp a) (fun a => edgeValid hq a)
    have vac (d : Step n) : ∀ e, S e → e.2.2 = v → d = e :=
      fun e he eq => (ex ⟨e,he,eq⟩).elim
    by_cases b : v ∈ N.graph.vertices ∧ v ≠ N.graph.root
    · obtain ⟨d,hd⟩ := parent N b.1 b.2
      exact ⟨d,vac _,fun _ _ => hd⟩
    exact ⟨(v,0,v),vac _,fun a c => (b ⟨a,c⟩).elim⟩
  choose f hf hg using pick
  exact ⟨f,fun e he => hf _ _ (.inl he) rfl, fun e he => hf _ _ (.inr he) rfl,hg⟩

lemma pickedPath (N : Network n m) (f : Vert n → Step n)
    (h : ∀ v ∈ N.graph.vertices, v ≠ N.graph.root →
      (f v).2.2 = v ∧ (f v).2.1 ∈ N.graph.weights (f v).1 v)
    (v : Vert n) (hv : v ∈ N.graph.vertices) :
    ∃ p, follows N.graph N.graph.root v p ∧ chosen f p := by
  by_cases e : v = N.graph.root
  · exact ⟨[],nilPath.mpr e.symm,by simp [chosen]⟩
  obtain ⟨a,b⟩ := h v hv e
  have arc' : arc N.graph (f v).1 v := ⟨_,b⟩
  have dec := Br.descendants_card_lt N arc'
  have upper : (Br.descendants N.graph (f v).1).card ≤ n := by
    simpa [Vert] using Finset.card_le_univ (Br.descendants N.graph (f v).1)
  obtain ⟨p,hp,hc⟩ := pickedPath N f h _ (N.arcEndpoints _ _ arc').1
  refine ⟨p ++ [f v], appendPath hp ?_, ?_⟩
  · generalize he : f v = d at a b ⊢
    obtain ⟨i,l,j⟩ := d
    change j = v at a
    exact consPath.mpr ⟨rfl,by simpa [a] using b,nilPath.mpr a⟩
  intro d hd
  rcases List.mem_append.mp hd with g|g
  · exact hc d g
  rw [List.mem_singleton.mp g, a]
termination_by n - (Br.descendants N.graph v).card
decreasing_by omega

lemma choicesCompat {f : Vert n → Step n} (a : chosen f p) (b : chosen f q) :
    compatible p q := by
  intro i hi j hj e
  exact (a _ hi).symm.trans ((congrArg f e).trans (b _ hj))

lemma extend {i j : Fin m} (hp : follows N.graph N.graph.root (N.labels i) p)
    (hq : follows N.graph N.graph.root (N.labels j) q) (h : compatible p q) :
    ∃ a : Fin m → WeightedPath n, (∀ x, follows N.graph N.graph.root (N.labels x) (a x)) ∧
      (∀ x y, compatible (a x) (a y)) ∧ a i = p ∧ a j = q := by
  obtain ⟨f,fp,fq,hf⟩ := selection hp hq h
  choose a ha ca using fun x => pickedPath N f hf (N.labels x) (leaf N x).1
  exact ⟨a,ha,fun i j => choicesCompat (ca i) (ca j),
    sameEnd N.acyclic (ha i) hp (choicesCompat (ca i) fp),
    sameEnd N.acyclic (ha j) hq (choicesCompat (ca j) fq)⟩

end NelpRecognition.Metric.Trace

namespace NelpRecognition.Metric

open Trace

variable {n m : ℕ}

namespace Br

variable {G H : Graph n} {a b u v w s t : Vert n} {p q r : WeightedPath n}

def Arms (G : Graph n) (v s t : Vert n) : Prop :=
  ∃ a b, ∃ P Q : WeightedPath n,
    a ≠ b ∧ arc G v a ∧ arc G v b ∧ follows G a s P ∧ follows G b t Q ∧
    ∀ w, visited a P w → ¬ visited b Q w

private theorem arms_of_tails (ha : arc G v a) (hb : arc G v b)
    (hp : follows G a s p) (hq : follows G b t q)
    (hd : ∀ w, visited a p w → ¬ visited b q w) : Arms G v s t :=
  ⟨a, b, p, q, fun e => hd b (.inl e) (.inl rfl), ha, hb, hp, hq, hd⟩

private theorem last_intersection (R : Vert n → Prop) (hp : follows G a s p) :
    (∀ w, visited a p w → ¬ R w) ∨
    ∃ w r, R w ∧ follows G w s r ∧ ∀ e ∈ r, ¬ R e.2.2 := by
  induction p generalizing a with
  | nil =>
    by_cases ha : R a
    · exact .inr ⟨a, [], ha, hp, by simp⟩
    exact .inl (by simpa [visited] using ha)
  | cons e p ih =>
    obtain ⟨c, l, d⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hp
    rcases ih ht with h | h
    · by_cases ha : R a
      · refine .inr ⟨a, (a, l, d) :: p, ha, hp, ?_⟩
        intro f hf
        exact h _ (by
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact .inl rfl
          exact .inr ⟨f, hf', rfl⟩)
      · left
        intro w hw
        rcases visited_cons.mp hw with rfl | hm
        · exact ha
        exact h w hm
    exact .inr h

private theorem splice_arm (hp : follows G a s p)
    (hd : ∀ z, visited a p z → ¬ visited b q z)
    (hw : visited a p w) (hr : follows G w t r)
    (hs : ∀ e ∈ r, ¬ visited b q e.2.2) :
    ∃ p', follows G a t p' ∧ ∀ z, visited a p' z → ¬ visited b q z := by
  obtain ⟨i, j, rfl, hi⟩ : ∃ i j, p = i ++ j ∧ follows G a w i := by
    rcases hw with rfl | ⟨⟨u, l, c⟩, he, rfl⟩
    · exact ⟨[], p, rfl, by simp⟩
    obtain ⟨i, j, rfl⟩ := List.mem_iff_append.mp he
    obtain ⟨d, hi, ht⟩ := splitPath hp
    obtain ⟨rfl, hl, _⟩ := consPath.mp ht
    refine ⟨i ++ [(d, l, c)], j, by simp, appendPath hi ?_⟩
    exact consPath.mpr ⟨rfl, hl, by simp⟩
  refine ⟨i ++ r, appendPath hi hr, ?_⟩
  rintro z (h | ⟨e, he, rfl⟩)
  · exact hd _ (.inl h)
  rcases List.mem_append.mp he with h | h
  · exact hd _ (.inr ⟨e, List.mem_append_left _ h, rfl⟩)
  exact hs e h

theorem choose_arms (N : Network n m) (hFree : FunnelFree N)
    (v : Vert n) (x : Fin m)
    (branch : ∃ a b, a ≠ b ∧ arc N.graph v a ∧ arc N.graph v b)
    (descendant : ∃ p, follows N.graph v (N.labels x) p) :
    ∃ y, y ≠ x ∧ Arms N.graph v (N.labels x) (N.labels y) := by
  obtain ⟨a, b, hab, ha, hb⟩ := branch
  have har : a ≠ N.graph.root := fun e => N.noIncomingRoot v (e ▸ ha)
  have hbr : b ≠ N.graph.root := fun e => N.noIncomingRoot v (e ▸ hb)
  obtain ⟨i, j, P, Q, hij, hp, hq, hd⟩ := disjoint_paths N hFree
    (N.arcEndpoints _ _ ha).2 (N.arcEndpoints _ _ hb).2 har hbr hab
  have hd' : ∀ z, visited b Q z → ¬ visited a P z := fun z hb' ha' => hd z ha' hb'
  by_cases hi : i = x
  · subst i
    exact ⟨j, hij.symm, arms_of_tails ha hb hp hq hd⟩
  by_cases hj : j = x
  · subst j
    exact ⟨i, hij, arms_of_tails hb ha hq hp hd'⟩
  obtain ⟨path, hpath⟩ := descendant
  cases path with
  | nil =>
    have hv := nilPath.mp hpath
    exact ((N.leaves v).mpr ⟨x, hv.symm⟩).2 a ha |>.elim
  | cons e path =>
    obtain ⟨u, l, c⟩ := e
    obtain ⟨rfl, hl, ht⟩ := consPath.mp hpath
    rcases last_intersection (fun z => visited a P z ∨ visited b Q z) ht with
      h | ⟨w, r, hw, hr, hs⟩
    · exact ⟨j, hj, arms_of_tails ⟨l, hl⟩ hb ht hq (fun z hz hz' => h z hz (.inr hz'))⟩
    rcases hw with hw | hw
    · obtain ⟨P', hp', hd''⟩ := splice_arm hp hd hw hr (fun e he hz => hs e he (.inr hz))
      exact ⟨j, hj, arms_of_tails ha hb hp' hq hd''⟩
    · obtain ⟨Q', hq', hd''⟩ := splice_arm hq hd' hw hr (fun e he hz => hs e he (.inl hz))
      exact ⟨i, hi, arms_of_tails hb ha hq' hp hd''⟩

end Br
end NelpRecognition.Metric
