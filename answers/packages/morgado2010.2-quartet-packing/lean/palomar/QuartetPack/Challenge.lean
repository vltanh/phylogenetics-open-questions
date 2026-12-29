module
public import QuartetPack.Defs
public section

namespace QuartetPackChallenge
open QuartetPack Finset
open scoped Classical
open Zone
variable {X I : Type*} {r : X → X → X → Prop} {H K : Set (Set X)} {m : X → X → ℕ} {A B : Set X}

theorem encode (h : Binary H) : Local (Three H) := by
  sorry

theorem extend (h : Local r) (a b c d : X) (p : r a b c) :
    r a d c ∨ r a b d := by
  sorry

theorem internal (h : Local r) {A : Set X} (ha : A ∈ clusters r)
    {u v : X} (hu : u ∈ A) (hv : v ∈ A) : ball r u v ⊆ A := by
  sorry

theorem nested (h : Local r) : Nested (clusters r) := by
  sorry

theorem readback (h : Local r) (a b c : X) : Three (clusters r) a b c ↔ r a b c := by
  sorry

theorem decode (h : Local r) : Binary (clusters r) := by
  sorry

theorem sideTest (h : Nested H) (a b c d : X) :
    Side H a b c d ↔ Three H a b c ∧ Three H a b d := by
  sorry

theorem quartet (h : Local r) (a b c d : X) :
    Edge (clusters r) a b c d ↔ query r a b c d := by
  sorry

theorem anchorNested (h : Nested H) : Nested (anchored H) := by
  sorry

theorem anchorRead (H : Set (Set X)) (a b c : X) :
    Edge (anchored H) none (some c) (some a) (some b) ↔ Three H a b c := by
  sorry

theorem leafRead (H : Set (Set X)) (a b c d : X) :
    Edge (anchored H) (some a) (some b) (some c) (some d) ↔ Edge H a b c d := by
  sorry

theorem farther (h : MetricRanks m) (a b c : X) (e : m a b < m a c) :
    m a c = m b c := by
  sorry

theorem rankTable (h : MetricRanks m) : Local (compareRank m) := by
  sorry

theorem rankTest (h : MetricRanks m) (a b c d : X) :
    Edge (clusters (compareRank m)) a b c d ↔ eq20 m a b c d := by
  sorry

theorem countRank [Finite X] (h : Local r) (a b c : X) :
    r a b c ↔ (ball r a b).ncard < (ball r a c).ncard := by
  sorry

theorem exclude (h : Nested H) (a b c d : X) (p : Edge H a b c d) :
    ¬ Edge H a c b d := by
  sorry

theorem saturate (a b c d x : X) (p : Edge H a b c d) :
    Edge H a b c x ∨ Edge H a x c d := by
  sorry

theorem conflict (h : Nested H) (a b c d x : X) :
    ¬(Edge H a b c d ∧ (Edge H a c b x ∨ Edge H a x b c) ∧
      (Edge H a c x d ∨ Edge H a d x c)) := by
  sorry

theorem unitShift (a b c : Prop) (e : ¬(a ∧ b ∧ c)) :
    bit (¬a) + bit (¬b) + bit (¬c) = 1 + thresholds a b c := by
  sorry

theorem packed {hit : I → Prop} {s : Finset I} {k v : ℕ} (p : Pack hit s k v) :
    loss s hit = k + v := by
  sorry

theorem optimum {hit : X → I → Prop} {s : Finset I} {k : ℕ} {v : X → ℕ}
    (p : ∀ x, Pack (hit x) s k (v x)) (x : X) :
    (∀ y, loss s (hit x) ≤ loss s (hit y)) ↔ (∀ y, v x ≤ v y) := by
  sorry

theorem certificate {hit : X → I → Prop} {s : Finset I} {k : ℕ} {v : X → ℕ}
    (p : ∀ x, Pack (hit x) s k (v x)) (x : X) (e : loss s (hit x) = k) :
    ∀ y, loss s (hit x) ≤ loss s (hit y) := by
  sorry

theorem native (s : Finset I) (hit : I → Prop) :
    loss s hit + (∑ i ∈ s, bit (hit i)) = s.card := by
  sorry

theorem incident (a b c d : Zone) :
    bit (award a b c d) + 3 * bit (both a b c d) =
      incidence left right a b c d + incidence left right c d a b +
      incidence right left a b c d + incidence right left c d a b := by
  sorry

theorem extendSeen (ha : Subtree H A) (B : Set X) (z : X → Zone) (u v : Zone)
    (l : ∀ x, z x = u ↔ x ∈ A) (r : ∀ x, z x = v ↔ x ∈ B) (a b c d : X) :
    seen H (A ∪ B) a b c d ↔ seen H A a b c d ∨ crosses u v (z a) (z b) (z c) (z d) := by
  sorry

theorem joinSeen (H K : Set (Set X)) (S : Set X) (a b c d : X) :
    seen (insert S (H ∪ K)) S a b c d ↔ seen H S a b c d ∨ seen K S a b c d := by
  sorry

theorem earlier (ha : Subtree H A) (z : X → Zone) (u : Zone)
    (l : ∀ x, z x = u ↔ x ∈ A) (a b c d : X) (e : earns H A a b c d) :
    (z a = u ∧ z b = u ∧ (z c = u ∨ z d = u)) ∨
    (z c = u ∧ z d = u ∧ (z a = u ∨ z b = u)) := by
  sorry

theorem sumBit (p q r : Prop) (pq : p → ¬q) (pr : p → ¬r) (qr : q → ¬r) :
    bit (p ∨ q ∨ r) = bit p + bit q + bit r := by
  sorry

theorem scoring (ha : Subtree H A) (hb : Subtree K B) (dis : Disjoint A B) (a b c d : X) :
    bit (earns (insert (A ∪ B) (H ∪ K)) (A ∪ B) a b c d) =
      bit (earns H A a b c d) + bit (earns K B a b c d) +
      bit (award (atNode A B a) (atNode A B b) (atNode A B c) (atNode A B d)) := by
  sorry

end QuartetPackChallenge
