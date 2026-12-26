import NelpPairs.Reduce

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

def depth : WeightedPath n → Vert n → ℝ → Prop
  | [], _, _ => False
  | (_,a,b)::s, z, t => (z = b ∧ t = a) ∨ depth s z (t-a)

variable {N : Network n m} {t : ℝ}

lemma Fold.depth_iff (f : Fold v w p q) (ne : z ≠ v) :
    depth p z t ↔ depth q z t := by
  induction f generalizing t with
  | nil => rfl
  | keep _ _ ih => simp only [depth,ih]
  | @merge i a b s r _ _ ih =>
    simp only [depth,ne,false_and,false_or,ih,sub_sub]
    exact or_congr (and_congr Iff.rfl (by constructor <;> intro <;> linarith)) Iff.rfl

lemma through (steps : ReflTransGen Suppress G H) (hx : x ∈ H.vertices)
    (hz : z ∈ H.vertices) (hp : follows G G.root x p) (t : ℝ) :
    ∃ q, follows H H.root x q ∧ pathLength p = pathLength q ∧
      (depth p z t ↔ depth q z t) := by
  induction steps with
  | refl => exact ⟨p,hp,rfl,Iff.rfl⟩
  | tail prev step ih =>
    obtain ⟨v,w,_,nr,_,out,rfl⟩ := step
    obtain ⟨xv,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨zv,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨q,hq,l,d⟩ := ih hx hz
    obtain ⟨r,hr,f⟩ := compress out (Ne.symm nr) xv hq
    exact ⟨r,hr,l.trans f.len,d.trans (f.depth_iff zv)⟩

lemma depthReach (hp : follows G u x p) (hit : depth p z t) :
    TransGen (arc G) u z ∧ ReflTransGen (arc G) z x := by
  induction p generalizing u t with
  | nil => exact (show False from hit).elim
  | cons e p ih =>
    obtain ⟨i,l,j⟩ := e
    obtain ⟨rfl,hl,tp⟩ := consPath.mp hp
    rcases hit with ⟨rfl,_⟩|hit
    · exact ⟨.single ⟨_,hl⟩,headEnd hp List.mem_cons_self⟩
    obtain ⟨h,k⟩ := ih tp hit
    exact ⟨.head ⟨_,hl⟩ h,k⟩

lemma misses (hp : follows N.graph u x p) (t : ℝ) : ¬ depth p u t :=
  fun h => N.acyclic _ (depthReach hp h).1

lemma identify (hp : follows N.graph u x p) (hq : follows N.graph u x q)
    (same : ∀ z t, depth p z t ↔ depth q z t) : p = q := by
  induction p generalizing u q with
  | nil =>
    cases q with
    | nil => rfl
    | cons e q =>
      obtain ⟨i,l,j⟩ := e
      exact (show False from (same j l).mpr (Or.inl ⟨rfl,rfl⟩)).elim
  | cons e p ih =>
    obtain ⟨i,l,j⟩ := e
    obtain ⟨rfl,_,a⟩ := consPath.mp hp
    cases q with
    | nil => exact (show False from (same j l).mp (Or.inl ⟨rfl,rfl⟩)).elim
    | cons f q =>
      obtain ⟨i,k,b⟩ := f
      obtain ⟨rfl,_,c⟩ := consPath.mp hq
      have hj := (same j l).mp (Or.inl ⟨rfl,rfl⟩)
      have hb := (same b k).mpr (Or.inl ⟨rfl,rfl⟩)
      have eq : j = b := by
        rcases hj with ⟨r,_⟩|h
        · exact r
        rcases hb with ⟨r,_⟩|g
        · exact r.symm
        exact (N.acyclic b ((depthReach c h).1.trans (depthReach a g).1)).elim
      subst b
      have el : l = k := (Or.resolve_right hj (misses c _)).2
      subst k
      have tail : p = q := by
        apply ih a c
        intro z t
        by_cases h : z = j
        · subst z
          simp only [misses a,misses c]
        simpa [depth,h] using same z (t+l)
      rw [tail]

end NelpPairs.Trace
