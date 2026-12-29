module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

lemma PathWeight.append {G : Graph} {s t u : Vertex} {p q : ℝ≥0}
    (a : PathWeight G s t p) (b : PathWeight G t u q) : PathWeight G s u (p + q) := by
  induction a with
  | nil => simpa using b
  | cons e _ ih =>
    rw [add_assoc]
    exact .cons e (ih b)

lemma PathWeight.reverse {G : Graph} {s t : Vertex} {p : ℝ≥0}
    (a : PathWeight G s t p) : PathWeight G t s p := by
  induction a with
  | nil => exact .nil _
  | @cons x y z w w' e _ ih =>
    obtain ⟨edge, hin, heq, horient⟩ := e
    have back : Link G y x w := ⟨edge, hin, heq, horient.symm⟩
    have step : PathWeight G y x w := by
      simpa using (PathWeight.cons back (.nil x))
    rw [add_comm]
    exact ih.append step

lemma strip_leaf {G : Graph} {t v a : Vertex} {e : Edge} {w : ℝ≥0}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (h : PathWeight G t a w) :
    ∃ r, w = e.length + r ∧ PathWeight G v a r := by
  cases h with
  | nil => exact (ha rfl).elim
  | @cons _ u _ r q hstep htail =>
    obtain ⟨f, hmem, hlen, horient⟩ := hstep
    have hft : f.left = t ∨ f.right = t := by tauto
    have hf : f ∈ G.edgesAt t := List.mem_filter.mpr ⟨hmem, decide_eq_true hft⟩
    rw [htv, List.mem_singleton] at hf
    subst f
    have huv : u = v := by rcases horient with h'|h' <;> grind
    subst u
    exact ⟨q, by rw [hlen], htail⟩

/-- Lemma 1, an outer terminal leaf uses at most the neighboring singleton coefficient. -/
lemma pendant (G : Graph) {t v a b : Vertex} {e : Edge}
    (htv : G.edgesAt t = [e]) (hEnds : e.left = t ∧ e.right = v)
    (ha : a ≠ t) (hb : b ≠ t) {x y z : ℝ≥0}
    (hX : IsDistance G t a x) (hY : IsDistance G t b y) (hZ : IsDistance G a b z) :
    z + 2 * e.length ≤ x + y := by
  obtain ⟨r, hr, h₁⟩ := strip_leaf htv hEnds ha hX.1
  obtain ⟨s, hs, h₂⟩ := strip_leaf htv hEnds hb hY.1
  have h : z ≤ r + s := hZ.2 (h₁.reverse.append h₂)
  rw [hr, hs, two_mul]
  exact (add_le_add_left h _).trans_eq (by ac_rfl)

/-- Lemma 1, the pre-suppression leaf count bounds the core via degree excess. -/
lemma kernel (G : Graph) (f h : ℕ)
    (hRank : G.length + 1 = (vertices G).card + f)
    (hDegree : ∀ v ∈ vertices G, degree G v = 1 ∨ 3 ≤ degree G v)
    (hLeaves : ((vertices G).filter (fun v => degree G v = 1)).card ≤ h) :
    (vertices G).card + 2 ≤ 2 * f + 2 * h ∧ G.length + 3 ≤ 3 * f + 2 * h := by
  have sumDegrees : ∀ (E : Graph), E ⊆ G → (∑ v ∈ vertices G, degree E v) = 2 * E.length := by
    intro E
    induction E with
    | nil => simp [degree]
    | cons e E ih =>
      intro sub
      have he : e ∈ G := sub (by simp)
      have hl : e.left ∈ vertices G := by
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      have hr : e.right ∈ vertices G := by
        exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      have h : ∀ v, degree (e :: E) v = degree E v +
          (if e.left = v then 1 else 0) + (if e.right = v then 1 else 0) := by
        intro v
        simp [degree, List.filter_cons]
        split_ifs <;> simp <;> omega
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih (fun x hx => sub (by simp [hx]))]
      simp [hl, hr]
      omega
  have h : ∑ _v ∈ vertices G, 3 ≤
      ∑ v ∈ vertices G, (degree G v + if degree G v = 1 then 2 else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    rcases hDegree v hv with h1|h3
    · simp [h1]
    · split <;> omega
  rw [Finset.sum_add_distrib, sumDegrees G (fun _ hx => hx), ← Finset.sum_filter] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

/-- The repelling constraint follows by switching at a shared vertex. -/
lemma repelling (G : Graph) (D : Vertex → Vertex → ℝ≥0)
    {s t u v z : Vertex} {p q r k : ℝ≥0}
    (h : Repels D s t u v)
    (hsu : IsDistance G s u (D s u)) (htv : IsDistance G t v (D t v))
    (hsv : IsDistance G s v (D s v)) (htu : IsDistance G t u (D t u))
    (h1 : PathWeight G s z p) (h2 : PathWeight G z t q)
    (h3 : PathWeight G u z r) (h4 : PathWeight G z v k)
    (hP : p + q = D s t) (hQ : r + k = D u v) :
    False := by
  apply (not_le_of_gt h)
  rw [← hP, ← hQ]
  apply max_le
  · have hsu' : D s u ≤ p + r := hsu.2 (h1.append h3.reverse)
    have htv' : D t v ≤ q + k := htv.2 (h2.reverse.append h4)
    exact (add_le_add hsu' htv').trans_eq (by ac_rfl)
  · have hsv' : D s v ≤ p + k := hsv.2 (h1.append h4)
    have htu' : D t u ≤ q + r := htu.2 (h2.reverse.append h3.reverse)
    exact (add_le_add hsv' htu').trans_eq (by ac_rfl)

end
end CoopVerify
