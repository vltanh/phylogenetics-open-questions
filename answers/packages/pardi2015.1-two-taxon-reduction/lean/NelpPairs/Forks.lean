import NelpPairs.Paths

namespace NelpPairs.Trace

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

lemma apart {a b : Step n} (acy : ∀ z, ¬ TransGen (arc G) z z)
    (hp : follows G u x (a::p)) (hq : follows G u y (b::q))
    (h : compatible (a::p) (b::q)) (ab : a ≠ b) :
    ∀ e ∈ a::p, ∀ f ∈ b::q, e.2.2 ≠ f.2.2 := by
  intro e he f hf eq
  obtain ⟨s,t,ep⟩ := List.mem_iff_append.mp he
  obtain ⟨l,r,fp⟩ := List.mem_iff_append.mp hf
  rw [show s ++ e::t = (s++[e])++t by simp] at ep
  rw [show l ++ f::r = (l++[f])++r by simp] at fp
  rw [ep] at hp
  rw [fp] at hq
  rw [ep,fp] at h
  obtain ⟨i,si,_⟩ := splitPath hp
  obtain ⟨j,lj,_⟩ := splitPath hq
  have ij := (lastPath si).2.2.symm.trans (eq.trans (lastPath lj).2.2)
  subst j
  have same := sameEnd acy si lj (fun e he f hf => h e (List.mem_append_left _ he)
    f (List.mem_append_left _ hf))
  have first : (s ++ [e]).head? = some a := by
    simpa [List.head?_append] using (congrArg List.head? ep).symm
  have second : (l ++ [f]).head? = some b := by
    simpa [List.head?_append] using (congrArg List.head? fp).symm
  exact ab (Option.some.inj (first.symm.trans ((congrArg List.head? same).trans second)))

lemma decompose (acy : ∀ a, ¬ TransGen (arc G) a a)
    (hp : follows G u x p) (hq : follows G u y q) (h : compatible p q) :
    ∃ v s a b, follows G u v s ∧ follows G v x a ∧ follows G v y b ∧
      p = s ++ a ∧ q = s ++ b ∧ ∀ e ∈ a, ∀ f ∈ b, e.2.2 ≠ f.2.2 := by
  induction p generalizing u q with
  | nil => exact ⟨u,[],[],q,by simp,hp,hq,rfl,rfl,by simp⟩
  | cons e p ih =>
    cases q with
    | nil => exact ⟨u,[],e::p,[],by simp,hp,hq,rfl,rfl,by simp⟩
    | cons f q =>
      by_cases eq : e = f
      · subst f
        obtain ⟨i,l,j⟩ := e
        obtain ⟨rfl,he,ht⟩ := consPath.mp hp
        obtain ⟨v,s,a,b,hs,ha,hb,pa,qb,d⟩ := ih ht (consPath.mp hq).2.2
          (fun i hi k hk => h i (by simp [hi]) k (by simp [hk]))
        exact ⟨v,(u,l,j)::s,a,b,consPath.mpr ⟨rfl,he,hs⟩,ha,hb,
          by simp [pa],by simp [qb],d⟩
      exact ⟨u,[],e::p,f::q,by simp,hp,hq,rfl,rfl,apart acy hp hq h eq⟩

end NelpPairs.Trace
