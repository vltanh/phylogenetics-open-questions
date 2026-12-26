module
public import SparseQuest.GadgetDefs
import SparseQuest.Witness
import SparseQuest.Total

@[expose] public noncomputable section
namespace SparseQuest
open Finset
open scoped Classical

section
variable {k : ℕ}

private def cluster (p : Fin k × Fin 4) : Split (GadgetTaxon k) :=
  univ.filter fun t => match t with
    | .inl a => a.val = 2 ∧ p.2.val = 0
    | .inr (i, a) => (i < p.1 ∧ p.2.val = 0) ∨
        (i = p.1 ∧ (a.val = 0 ∨ p.2.val ≤ 1 ∨ a.val + 1 = p.2.val))

private lemma left_mem (p : Fin k × Fin 4) (a : Fin 3) :
    Sum.inl a ∈ cluster p ↔ a.val = 2 ∧ p.2.val = 0 := by
  simp [cluster]

private lemma right_mem (p : Fin k × Fin 4) (i : Fin k) (a : Fin 3) :
    Sum.inr (i, a) ∈ cluster p ↔ (i < p.1 ∧ p.2.val = 0) ∨
        (i = p.1 ∧ (a.val = 0 ∨ p.2.val ≤ 1 ∨ a.val + 1 = p.2.val)) := by
  simp [cluster]

private lemma cluster_inj : Function.Injective (cluster (k := k)) := by
  intro p q h
  have base (i : Fin k) := show Sum.inr (i, (0 : Fin 3)) ∈ cluster p ↔
      Sum.inr (i, (0 : Fin 3)) ∈ cluster q by rw [h]
  have same : p.1 = q.1 := by
    have a := (base p.1).mp (by simp [right_mem])
    have b := (base q.1).mpr (by simp [right_mem])
    simp only [right_mem] at a b
    omega
  have extra : Sum.inl (2 : Fin 3) ∈ cluster p ↔ Sum.inl (2 : Fin 3) ∈ cluster q := by rw [h]
  have rest (i : Fin 3) := show Sum.inr (p.1, i) ∈ cluster p ↔
      Sum.inr (p.1, i) ∈ cluster q by rw [h]
  have a := rest 1
  have b := rest 2
  simp only [left_mem, right_mem] at extra a b
  exact Prod.ext same (by grind)

private lemma cluster_valid (p : Fin k × Fin 4) :
    ValidSplit univ (Sum.inl 0) (cluster p) := by
  refine ⟨subset_univ _, by simp [left_mem], ?_, ?_⟩
  · let t : Fin 3 := if p.2.val = 3 then 2 else 1
    refine one_lt_card.mpr ⟨.inr (p.1, 0), by simp [right_mem], .inr (p.1, t), ?_, ?_⟩
    · rw [right_mem]
      dsimp [t]
      split <;> omega
    · simp [t]; split <;> decide
  · exact one_lt_card.mpr ⟨.inl 0, by simp [left_mem], .inl 1, by simp [left_mem], by simp⟩

private lemma cross_tags (p q : Fin k × Fin 4) (h : Conflict (cluster p) (cluster q)) :
    p.1 = q.1 ∧ p.2.val ≥ 2 ∧ q.2.val ≥ 2 ∧ p.2 ≠ q.2 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, z, hz⟩ := h
  rcases x with x | ⟨x, x'⟩ <;> rcases y with y | ⟨y, y'⟩ <;> rcases z with z | ⟨z, z'⟩ <;>
    simp only [mem_sdiff, mem_inter, left_mem, right_mem] at hx hy hz <;> omega

private lemma cherry_conflict (i : Fin k) : Conflict (cluster (i, 2)) (cluster (i, 3)) := by
  refine ⟨⟨.inr (i, 1), ?_⟩, ⟨.inr (i, 2), ?_⟩, .inr (i, 0), ?_⟩ <;>
    simp [right_mem]

private def allowed (k : ℕ) : Finset (Split (GadgetTaxon k)) :=
  univ.image cluster

private def excluded (f : Fin k → Bool) (i : Fin k) : Fin k × Fin 4 :=
  (i, if f i then 2 else 3)

private def system (f : Fin k → Bool) :=
  allowed k \ univ.image (fun i => cluster (excluded f i))

private lemma allowed_card (k : ℕ) : (allowed k).card = 4 * k := by
  rw [allowed, card_image_of_injective _ cluster_inj]
  simp [Nat.mul_comm]

private lemma taxa_card (k : ℕ) : (univ : Finset (GadgetTaxon k)).card = 3 * k + 3 := by
  simp [GadgetTaxon, Nat.mul_comm, Nat.add_comm]

private lemma cluster_allowed (p : Fin k × Fin 4) : cluster p ∈ allowed k :=
  mem_image_of_mem _ (mem_univ _)

private lemma system_mem (f : Fin k → Bool) (p : Fin k × Fin 4) :
    cluster p ∈ system f ↔ p.2 ≠ (excluded f p.1).2 := by
  constructor
  · intro hp he
    have ep : p = excluded f p.1 := Prod.ext rfl he
    exact (mem_sdiff.mp hp).2 (mem_image.mpr ⟨p.1, mem_univ _, congrArg cluster ep.symm⟩)
  · intro ne
    refine mem_sdiff.mpr ⟨cluster_allowed p, ?_⟩
    intro hp
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    rw [← cluster_inj hi] at ne
    exact ne rfl

private lemma system_inj : Function.Injective (system (k := k)) := by
  intro f g h
  funext i
  have eq : cluster (i, 2) ∈ system f ↔ cluster (i, 2) ∈ system g := by rw [h]
  simp only [system_mem, excluded] at eq
  cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at eq ⊢

private lemma system_card (f : Fin k → Bool) : (system f).card = 3 * k := by
  have inj : Function.Injective (fun i => cluster (excluded f i)) := by
    intro i j h
    exact congrArg Prod.fst (cluster_inj h)
  have sub : (univ.image fun i => cluster (excluded f i)) ⊆ allowed k := by
    intro A ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact cluster_allowed _
  rw [system, card_sdiff_of_subset sub, allowed_card, card_image_of_injective _ inj,
    card_univ, Fintype.card_fin]
  omega

private lemma allowed_valid (A : Split (GadgetTaxon k)) (h : A ∈ allowed k) :
    ValidSplit univ (Sum.inl 0) A := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact cluster_valid p

private lemma system_binary (f : Fin k → Bool) :
    BinarySystem univ (Sum.inl 0) (system f) := by
  refine ⟨fun A h => allowed_valid A (mem_sdiff.mp h).1, ?_, ?_⟩
  · intro A ha B hb cross
    obtain ⟨p, _, rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
    obtain ⟨q, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hb).1
    obtain ⟨eq, left, right, ne⟩ := cross_tags p q cross
    have la := (system_mem f p).mp ha
    have lb := (system_mem f q).mp hb
    rw [eq] at la
    simp only [excluded] at la lb
    cases z : f q.1 <;> rw [z] at la lb <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at la lb <;> omega
  · rw [system_card, taxa_card]
    omega

private lemma system_complete (T : Finset (Split (GadgetTaxon k)))
    (tree : BinarySystem univ (Sum.inl 0) T) (sub : T ⊆ allowed k) :
    ∃ f, system f = T := by
  let f (i : Fin k) := decide (cluster (i, 2) ∉ T)
  have out (i : Fin k) : cluster (excluded f i) ∉ T := by
    by_cases h : cluster (i, 2) ∈ T
    · have h' : cluster (i, 3) ∉ T := fun he => tree.2.1 _ h _ he (cherry_conflict i)
      simpa [excluded, f, h] using h'
    · simp [excluded, f, h]
  have inc : T ⊆ system f := by
    intro A h
    refine mem_sdiff.mpr ⟨sub h, ?_⟩
    rintro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact out i h
  exact ⟨f, (eq_of_subset_of_card_le inc
    (by rw [tree.2.2, (system_binary f).2.2])).symm⟩


private lemma allowed_triangle (A B D : Split (GadgetTaxon k)) (ha : A ∈ allowed k)
    (hb : B ∈ allowed k) (hd : D ∈ allowed k)
    (ab : Conflict A B) (ad : Conflict A D) (bd : Conflict B D) : False := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp ha
  obtain ⟨q, _, rfl⟩ := mem_image.mp hb
  obtain ⟨r, _, rfl⟩ := mem_image.mp hd
  have x := cross_tags p q ab
  have y := cross_tags p r ad
  have z := cross_tags q r bd
  omega

private lemma labels_bound (q : Finset (GadgetTaxon k)) (L : Finset (Resolution (GadgetTaxon k)))
    (supported : ∀ u ∈ L, ∃ A ∈ allowed k, restrictSplit A q = some u) :
    L.card ≤ 2 := by
  by_contra! big
  obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ := two_lt_card.mp big
  obtain ⟨A, a, ha⟩ := supported _ hu
  obtain ⟨B, b, hb⟩ := supported _ hv
  obtain ⟨D, d, hd⟩ := supported _ hw
  apply allowed_triangle A B D a b d
  · exact by_contra fun h => uv (compatible_restrictions A B q u v h ha hb)
  · exact by_contra fun h => uw (compatible_restrictions A D q u w h ha hd)
  · exact by_contra fun h => vw (compatible_restrictions B D q v w h hb hd)

end

theorem gadget (k : ℕ) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3 * k + 3 ∧
    ∃ (X : Finset (Split (GadgetTaxon k))) (C : Finset (Finset (Split (GadgetTaxon k))))
      (answer : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k)),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧ C.card = 2 ^ k ∧
      (∀ T, T ∈ C ↔ BinarySystem V r T ∧ T ⊆ X) ∧
      (∀ T ∈ C, ∀ q : GadgetQuery k, Displays T (q.val, answer T q)) ∧
      (∀ q, (C.image fun T => answer T q).card ≤ 2) := by
  intro V r
  let C := univ.image (system (k := k))
  have feasible (T : Finset (Split (GadgetTaxon k))) :
      T ∈ C ↔ BinarySystem V r T ∧ T ⊆ allowed k := by
    constructor
    · intro h
      obtain ⟨f, _, rfl⟩ := mem_image.mp h
      exact ⟨system_binary f, sdiff_subset⟩
    · rintro ⟨h, sub⟩
      obtain ⟨f, rfl⟩ := system_complete T h sub
      exact mem_image_of_mem _ (mem_univ _)
  have ok (T : Finset (Split (GadgetTaxon k))) (q : GadgetQuery k) :
      ∃ u, T ∈ C → Displays T (q.val, u) := by
    by_cases ht : T ∈ C
    · obtain ⟨u, hu⟩ := totalResolution V r T (mem_univ r) ((feasible T).mp ht).1 q.val
        (subset_univ _) q.property
      exact ⟨u, fun _ => hu⟩
    · exact ⟨∅, fun h => (ht h).elim⟩
  choose answer law using ok
  refine ⟨taxa_card k, allowed k, C, answer, ?_, allowed_valid, ?_, feasible,
    fun T h q => law T q h, ?_⟩
  · rw [allowed_card, show V.card = 3 * k + 3 from taxa_card k]
    omega
  · rw [show C = univ.image (system (k := k)) from rfl, card_image_of_injective _ system_inj]
    simp
  intro q
  refine labels_bound q.val _ ?_
  intro u h
  obtain ⟨T, ht, rfl⟩ := mem_image.mp h
  obtain ⟨A, ha, eq⟩ := law T q ht
  exact ⟨A, ((feasible T).mp ht).2 ha, eq⟩

end SparseQuest
