module

public import CuttableEncoding.Orientation

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

variable {K : Kernel V I} {J : Kernel W I} {i j k : I} {a b c d u v : Bool}
  {flex : I → Prop} {w : I → Bool}

lemma conflict [Fintype V] [Fintype W] (p : K.Regular) (q : J.Regular)
    {x y z : Bool} (hj : Near K i x j y) (hk : Near K i x k z)
    (hi : Match K J i i u v) (mj : Match K J i j a b)
    (mk : Match K J i k c d) (m : Match K J j k b d) (ne : a ≠ c) : False := by
  apply same_side p.2.1 q.2.1 hj hk (hi.gap q x (Flip a x)) (m y z) (mj x y)
  · simpa only [flip_not] using mj (!x) y
  · simpa only [other ne,flip_neg] using mk x z
  have h := mk (!x) z
  rwa [negate_flip ne] at h

lemma compatible [Fintype V] [Fintype W] (p : K.Regular) (q : J.Regular)
    (hj : Active K i j) (hk : Active K i k)
    (hi : Match K J i i u v) (mj : Match K J i j a b)
    (mk : Match K J i k c d) (m : Match K J j k b d) : a = c := by
  by_contra ne
  obtain ⟨x,y,ej⟩ := hj
  obtain ⟨x',z,ek⟩ := hk
  by_cases g : x = x'
  · subst x'
    exact conflict p q ej ek hi mj mk m ne
  have e := mk.prefer ek
  rw [other g,negate_flip ne] at e
  exact conflict q p (mj.prefer ej) e hi.reverse mj.reverse mk.reverse m.reverse ne

def Leader (flex : I → Prop) (i : I) (A : I → Prop) :=
  A i ∧ ((∃ j, A j ∧ ¬flex j) → ¬flex i)

lemma leader_exists (flex : I → Prop) (A : I → Prop) (h : ∃ i, A i) :
    ∃ i, Leader flex i A := by
  by_cases e : ∃ j, A j ∧ ¬flex j
  · obtain ⟨j,hj,fj⟩ := e
    exact ⟨j,hj,fun _ => fj⟩
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj,fun g => (e g).elim⟩

noncomputable def leader (flex : I → Prop) (A : I → Prop) (h : ∃ i, A i) :=
  Classical.choose (leader_exists flex A h)

noncomputable def pivot (p : K.Regular) (flex : I → Prop) (i : I) :=
  leader flex (Active K i) ⟨i,Active.self p i⟩

lemma is_leader (p : K.Regular) (flex : I → Prop) (i : I) :
    Leader flex (pivot p flex i) (Active K i) :=
  Classical.choose_spec (leader_exists flex _ ⟨i,Active.self p i⟩)

lemma pivot_eq [Fintype V] (p : K.Regular) (m : Mirror K i j)
    (act : Active K i j) : pivot p flex i = pivot p flex j := by
  unfold pivot
  congr 1
  exact support_eq p m act

def Anchored (p : K.Regular) (J : Kernel W I) (flex : I → Prop)
    (w : I → Bool) (i : I) (b : Bool) :=
  (¬flex i → b = w i) ∧ (flex i → Match K J i (pivot p flex i) b (w (pivot p flex i)))

lemma choose_anchor (p : K.Regular) (d : Samples K J flex w)
    (mirror : ∀ i j, flex i → flex j → Mirror K i j) (i : I) :
    ∃ b, Anchored p J flex w i b := by
  by_cases fi : flex i
  · let j := pivot p flex i
    obtain ⟨a,b,_,hb,m⟩ := d.pair i j
    by_cases e : b = w j
    · exact ⟨a,fun g => (g fi).elim,fun _ => by rwa [e] at m⟩
    have fj : flex j := by_contradiction (fun f => e (hb f))
    have h := m.swap (mirror _ _ fi fj)
    rw [←other e] at h
    exact ⟨!a,fun g => (g fi).elim,fun _ => h⟩
  exact ⟨w i,fun _ => rfl,fun g => (fi g).elim⟩

lemma flex_fixed [Fintype V] [Fintype W] (p : K.Regular) (q : J.Regular)
    (d : Samples K J flex w) (fi : flex i) (fj : ¬flex j)
    (hi : Anchored p J flex w i a) : Match K J i j a (w j) := by
  obtain ⟨r,t,_,ht,m⟩ := d.pair i j
  rw [ht fj] at m
  by_cases act : Active K i j
  · let k := pivot p flex i
    have lk := is_leader p flex i
    have fk : ¬flex k := lk.2 ⟨j,act,fj⟩
    obtain ⟨u,v,_,_,m0⟩ := d.pair i i
    obtain ⟨x,y,hx,hy,m1⟩ := d.pair j k
    rw [hx fj,hy fk] at m1
    have e := compatible p q act lk.1 m0 m (hi.2 fi) m1
    rwa [e] at m
  exact m.left act a

lemma flex_flex [Fintype V] (p : K.Regular) (d : Samples K J flex w)
    (mirror : ∀ i j, flex i → flex j → Mirror K i j)
    (fi : flex i) (fj : flex j) (hi : Anchored p J flex w i a)
    (hj : Anchored p J flex w j b) : Match K J i j a b := by
  by_cases act : Active K i j
  · let k := pivot p flex i
    have ai : Active K i k := (is_leader p flex i).1
    have aj : Active K j k := support_le p (mirror _ _ fi fj) act k ai
    have hk : pivot p flex j = k := (pivot_eq p (mirror _ _ fi fj) act).symm
    have x := hi.2 fi
    have y := hj.2 fj
    rw [hk] at y
    obtain ⟨s,t,u,hu,mst,ms,mt⟩ := d.triple i j k fi fj
    by_cases e : u = w k
    · rw [e] at ms mt
      rwa [ms.unique x ai,mt.unique y aj] at mst
    have fk : flex k := by_contradiction (fun f => e (hu f))
    have ls := ms.swap (mirror _ _ fi fk)
    have lt := mt.swap (mirror _ _ fj fk)
    rw [←other e] at ls lt
    have eq := mst.swap (mirror _ _ fi fj)
    rwa [ls.unique x ai,lt.unique y aj] at eq
  have no : ¬Active K j i := fun g => act (g.symm (mirror _ _ fj fi))
  obtain ⟨s,t,_,_,m⟩ := d.pair i j
  exact (((m.left act a).symm).left no b).symm

lemma synchronize [Fintype V] [Fintype W] (p : K.Regular) (q : J.Regular)
    (d : Samples K J flex w) (mirror : ∀ i j, flex i → flex j → Mirror K i j) :
    ∃ f : I → Bool, (∀ i, ¬flex i → f i = w i) ∧ ∀ i j, Match K J i j (f i) (f j) := by
  choose f h using choose_anchor p d mirror
  refine ⟨f,fun i => (h i).1,fun i j => ?_⟩
  by_cases fi : flex i
  · by_cases fj : flex j
    · exact flex_flex p d mirror fi fj (h i) (h j)
    rw [(h j).1 fj]
    exact flex_fixed p q d fi fj (h i)
  rw [(h i).1 fi]
  by_cases fj : flex j
  · exact (flex_fixed p q d fj fi (h j)).symm
  obtain ⟨a,b,ha,hb,m⟩ := d.pair i j
  rw [ha fi,hb fj] at m
  rw [(h j).1 fj]
  exact m

end Probe

end CuttableEncodingProof
