module

public import CuttableEncoding.Survey

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {l : X ↪ V} {k : X ↪ W} {S : Finset X} {v u : V} {w r : W} {a b c x : X}

structure Between (G : SimpleGraph V) (v a b : V) : Prop where
  ra : G.Reachable v a
  rb : G.Reachable v b
  va : v ≠ a
  vb : v ≠ b
  ab : G.dist a b = G.dist v a + G.dist v b

lemma Between.test {i j : V} (h : Between G v i j) (acy : G.IsAcyclic)
    (ru : G.Reachable v u) :
    G.dist u i = G.dist v i + G.dist v u ∨ G.dist u j = G.dist v j + G.dist v u := by
  rw [dist_comm (u := u) (v := i),dist_comm (u := u) (v := j)]
  by_cases eq : G.dist i u = G.dist v i + G.dist v u
  · exact Or.inl eq
  by_cases e : v = u
  · subst u
    simp [dist_comm]
  obtain ⟨a,ha⟩ := exists_toward h.ra h.va
  obtain ⟨b,hb⟩ := exists_toward h.rb h.vb
  obtain ⟨c,hc⟩ := exists_toward ru e
  have ac : a = c := by_contradiction (fun n => eq (different_dirs acy ha hc n))
  exact Or.inr (different_dirs acy hb hc (by rw [← ac]; exact (dir_ne ha hb h.ab).symm))

lemma Fork.between {i j t : V} (h : Fork G v i j t) : Between G v i j :=
  ⟨h.ra,h.rb,h.va,h.vb,h.ab⟩

def Shadow (G : SimpleGraph V) (l : X ↪ V) (H : SimpleGraph W) (k : X ↪ W) (S : Finset X)
    (v : V) (w : W) : Prop :=
  ∀ a ∈ S, (G.Reachable v (l a) ↔ H.Reachable w (k a)) ∧
    G.dist v (l a) = H.dist w (k a)

lemma Shadow.flip (h : Shadow G l H k S v w) : Shadow H k G l S w v :=
  fun _ ha => ⟨(h _ ha).1.symm,(h _ ha).2.symm⟩

lemma Between.cross_le (m : Between G v (l a) (l b)) (_n : Between H w (k a) (k b))
    (acy : G.IsAcyclic) (rx : G.Reachable v (l x)) (sx : H.Reachable w (k x))
    (ex : G.dist (l x) (l a) = H.dist (k x) (k a))
    (ey : G.dist (l x) (l b) = H.dist (k x) (k b))
    (ea : G.dist v (l a) = H.dist w (k a)) (eb : G.dist v (l b) = H.dist w (k b)) :
    G.dist v (l x) ≤ H.dist w (k x) := by
  have t1 := sx.symm.dist_triangle_left (k a)
  have t2 := sx.symm.dist_triangle_left (k b)
  rw [dist_comm (G := H) (u := k x) (v := w)] at t1 t2
  rcases m.test acy rx with h|h <;> omega

lemma shadow_between (m : Between G v (l a) (l b)) (n : Between H w (k a) (k b))
    (acy : G.IsAcyclic) (acy' : H.IsAcyclic)
    (ha : a ∈ S) (hb : b ∈ S)
    (sa : ∀ x ∈ S, ∀ y ∈ S, G.Reachable (l x) (l y) → Seen G l H k x y)
    (sb : ∀ x ∈ S, ∀ y ∈ S, H.Reachable (k x) (k y) → Seen H k G l x y)
    (ea : G.dist v (l a) = H.dist w (k a)) (eb : G.dist v (l b) = H.dist w (k b)) :
    Shadow G l H k S v w := by
  intro x hx
  have iff : G.Reachable v (l x) ↔ H.Reachable w (k x) :=
    ⟨fun h => n.ra.trans (sa a ha x hx (m.ra.symm.trans h)).2.1,
      fun h => m.ra.trans (sb a ha x hx (n.ra.symm.trans h)).2.1⟩
  refine ⟨iff,?_⟩
  by_cases rx : G.Reachable v (l x)
  · have sx := iff.mp rx
    have xa := (sa x hx a ha (rx.symm.trans m.ra)).2.2
    have xb := (sa x hx b hb (rx.symm.trans m.rb)).2.2
    exact le_antisymm (m.cross_le n acy rx sx xa xb ea eb)
      (n.cross_le m acy' sx rx xa.symm xb.symm ea.symm eb.symm)
  rw [dist_eq_zero_of_not_reachable rx, dist_eq_zero_of_not_reachable (mt iff.mpr rx)]

lemma Shadow.bound (h : Shadow G l H k S v w) (p : Shadow G l H k S u r)
    (acy : H.IsAcyclic) (m : Between H w (k a) (k b)) (ha : a ∈ S) (hb : b ∈ S)
    (ru : G.Reachable v u) : H.dist w r ≤ G.dist v u := by
  have rw' := (p a ha).1.mp (ru.symm.trans ((h a ha).1.mpr m.ra))
  have pa := ru.symm.dist_triangle_left (l a)
  have pb := ru.symm.dist_triangle_left (l b)
  rw [dist_comm (G := G) (u := u) (v := v),(p a ha).2,(h a ha).2] at pa
  rw [dist_comm (G := G) (u := u) (v := v),(p b hb).2,(h b hb).2] at pb
  rcases m.test acy (m.ra.trans rw'.symm) with e|e <;> omega

end CuttableEncodingProof
