module

public import SampledNetwork.Tables

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Table
variable {n k : ℕ} (A : Table n k)

abbrev row_ok (s : Fin n → Fin n) (d : Fin n → Finset (Fin k)) :=
  ∀ v i, i ∈ d v ↔ v = A.leaf i ∨
    ∃ w, A.edge v w ∧ (A.input w = 2 → s w = v) ∧ i ∈ d w

def listed (d : Fin n → Finset (Fin k)) :=
  (univ.image d).filter fun C => C.Nonempty ∧ C ≠ univ

lemma row (a : A.good) (s : Fin n → Fin n) (d : Fin n → Finset (Fin k)) (cert : A.row_ok s d)
    (u : Fin n) (i : Fin k) : i ∈ d u ↔ A.net.Down s u (A.net.leaf i) := by
  induction u using (measure (fun v : Fin n => n - v.val)).wf.induction with
  | h u ih =>
    rw [cert]
    constructor
    · rintro (eq|⟨w,uw,b,r⟩)
      · exact eq ▸ ReflTransGen.refl
      have e : A.net.switchArcs s u w :=
        ⟨uw,fun t => b (by rw [← A.ins]; exact t)⟩
      have lt := a.1 _ _ uw
      exact .head e ((ih w (by change n - w.val < n - u.val; omega)).mp r)
    intro e
    rcases e.cases_head with eq|⟨w,b,r⟩
    · exact .inl eq
    have lt := a.1 _ _ b.1
    exact .inr ⟨w,b.1,fun t => b.2 (by rw [Network.retic,A.ins]; exact t),
      (ih w (by change n - w.val < n - u.val; omega)).mpr r⟩

lemma list_eq (a : A.good) (s : Fin n → Fin n) (d : Fin n → Finset (Fin k))
    (cert : A.row_ok s d) : A.net.projectedClusters s univ = listed d := by
  have e (u : Fin n) : A.net.desc s univ u = d u := by
    ext i
    simp [Network.mem_desc,A.row a s d cert]
  ext C
  simp only [Network.project_iff,listed,mem_filter,mem_image,mem_univ,true_and,e]
  tauto

lemma display_list {B : Type} [Fintype B] (a : A.good) (s : B → Fin n → Fin n)
    (d : B → Fin n → Finset (Fin k)) (cert : ∀ b, A.row_ok (s b) (d b))
    (legal : ∀ b w, A.input w = 2 → A.edge (s b w) w)
    (rep : ∀ t, A.net.legalSwitch t → ∃ b, ∀ w, A.input w = 2 → s b w = t w) :
    A.net.restrictions univ = univ.image (fun b => listed (d b)) := by
  ext C
  constructor
  · intro m
    obtain ⟨t,ht,rfl⟩ := mem_image.mp m
    obtain ⟨b,e⟩ := rep _ (mem_filter.mp ht).2
    have same : A.net.switchArcs t = A.net.switchArcs (s b) := by
      funext u v
      apply propext
      unfold Network.switchArcs Network.retic
      rw [A.ins]
      exact and_congr_right fun _ => forall_congr' fun h => by rw [e _ h]
    apply mem_image.mpr
    refine ⟨b,mem_univ _,?_⟩
    rw [← A.list_eq a _ _ (cert b)]
    unfold Network.projectedClusters
    simp only [same]
  intro m
  obtain ⟨b,_,rfl⟩ := mem_image.mp m
  have ok : A.net.legalSwitch (s b) := by
    intro v r
    rw [Network.retic,A.ins] at r
    exact legal _ _ r
  exact mem_image.mpr ⟨s b,mem_filter.mpr ⟨mem_univ _,ok⟩,A.list_eq a _ _ (cert b)⟩

end Table

end

end SampledNetwork
