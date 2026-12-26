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

section
variable {k : ℕ}

private def triple (i : Fin k) : Finset (GadgetTaxon k) :=
  {.inr (i,0), .inr (i,1), .inr (i,2)}

private lemma triple_size (i : Fin k) : (triple i).card = 3 := by
  simp [triple,card_insert_of_notMem]

private lemma tag_two (i : Fin k) :
    cluster (i,2) = {.inr (i,0), .inr (i,1)} := by
  ext p
  rcases p with a|⟨j,b⟩
  · simp [left_mem]
  · fin_cases b <;> simp [right_mem]

private lemma tag_three (i : Fin k) :
    cluster (i,3) = {.inr (i,0), .inr (i,2)} := by
  ext p
  rcases p with a|⟨j,b⟩
  · simp [left_mem]
  · fin_cases b <;> simp [right_mem]

private lemma cherry_size (i : Fin k) (b : Fin 4) (hb : 2 ≤ b.val) :
    (cluster (i,b)).card = 2 := by
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl <;> simp [tag_two,tag_three]

private lemma force_cherry (i : Fin k) (b : Fin 4) (hb : 2 ≤ b.val)
    (q : Finset (GadgetTaxon k)) (hq : q.card = 4) (ht : triple i ⊆ q) :
    restrictSplit (cluster (i,b)) q = some {cluster (i,b), q \ cluster (i,b)} := by
  have sub : cluster (i,b) ⊆ q := by
    apply Subset.trans _ ht
    rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl <;> simp [tag_two,tag_three,triple]
  simp [restrictSplit,inter_eq_left.mpr sub,card_sdiff_of_subset sub,hq,cherry_size i b hb]

private lemma crossed_cherries (i : Fin k) (b c : Fin 4)
    (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (ne : b ≠ c) :
    cluster (i,b) ∪ cluster (i,c) = triple i := by
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl <;>
    rcases (show c = 2 ∨ c = 3 by omega) with rfl|rfl <;> try contradiction
  all_goals ext x; simp [tag_two,tag_three,triple,or_comm]

private lemma triple_hit (i : Fin k) (q : Finset (GadgetTaxon k)) (hq : q.card = 4)
    (ht : triple i ⊆ q) (b c : Fin 4) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (ne : b ≠ c) :
    Witnesses q (cluster (i,b)) (cluster (i,c)) := by
  unfold Witnesses
  rw [force_cherry i b hb q hq ht,force_cherry i c hc q hq ht]
  intro h
  have mem : cluster (i,b) ∈ ({cluster (i,c), q \ cluster (i,c)} : Resolution (GadgetTaxon k)) :=
    h ▸ mem_insert_self _ _
  rcases mem_insert.mp mem with e|e
  · exact ne (congrArg Prod.snd (cluster_inj e))
  · have hm : Sum.inr (i,(0:Fin 3)) ∈ cluster (i,b) := by simp [right_mem]
    rw [mem_singleton.mp e] at hm
    exact (mem_sdiff.mp hm).2 (by simp [right_mem])

private lemma hits_triple (i : Fin k) (q : Finset (GadgetTaxon k))
    (b c : Fin 4) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (ne : b ≠ c)
    (hit : Witnesses q (cluster (i,b)) (cluster (i,c))) :
    triple i ⊆ q := by
  have inside (a : Fin 4) (ha : 2 ≤ a.val) (u : Resolution (GadgetTaxon k))
      (e : restrictSplit (cluster (i,a)) q = some u) : cluster (i,a) ⊆ q := by
    unfold restrictSplit at e
    split at e
    · rename_i h
      have he := eq_of_subset_of_card_le inter_subset_left
        (show (cluster (i,a)).card ≤ (cluster (i,a) ∩ q).card by rw [cherry_size i _ ha,h.1])
      exact he ▸ inter_subset_right
    · contradiction
  unfold Witnesses at hit
  cases x : restrictSplit (cluster (i,b)) q <;>
    cases y : restrictSplit (cluster (i,c)) q <;> simp [x,y] at hit
  rw [← crossed_cherries i b c hb hc ne]
  exact union_subset (inside b hb _ x) (inside c hc _ y)


private lemma at_most_one (q : GadgetQuery k) (i j : Fin k)
    (a : triple i ⊆ q.val) (b : triple j ⊆ q.val) : i = j := by
  by_contra hne
  have hd : Disjoint (triple i) (triple j) := by
    simp [triple,Ne.symm hne]
  have sz := card_le_card (union_subset a b)
  rw [card_union_of_disjoint hd,triple_size,triple_size,q.property] at sz
  omega

private lemma known_bit (label : Finset (Split (GadgetTaxon k)) → GadgetQuery k →
    Resolution (GadgetTaxon k))
    (truth : ∀ f q, Displays (system f) (q.val,label (system f) q))
    (i : Fin k) (q : GadgetQuery k)
    (diff : label (system (fun j => decide (j=i))) q ≠ label (system (fun _ => false)) q) :
    triple i ⊆ q.val := by
  let f : Fin k → Bool := fun j => decide (j=i)
  let g : Fin k → Bool := fun _ => false
  obtain ⟨A,hA,ha⟩ := truth f q
  obtain ⟨B,hB,hb⟩ := truth g q
  obtain ⟨⟨a,c⟩,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hA).1
  obtain ⟨⟨b,d⟩,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hB).1
  have cross : Conflict (cluster (a,c)) (cluster (b,d)) := by
    exact by_contra fun h => diff (compatible_restrictions _ _ _ _ _ h ha hb)
  obtain ⟨e,hc,hd,ne⟩ := cross_tags _ _ cross
  simp only at e hc hd ne
  subst b
  have bit : a = i := by
    by_contra no
    have hf := (system_mem _ _).mp hA
    have hg := (system_mem _ _).mp hB
    simp [excluded,f,g,no] at hf hg
    omega
  subst a
  apply hits_triple i q.val c d hc hd ne
  unfold Witnesses
  change restrictSplit (cluster (i,c)) q.val = some (label (system f) q) at ha
  change restrictSplit (cluster (i,d)) q.val = some (label (system g) q) at hb
  rw [ha,hb]
  exact diff

private lemma triple_limit (i : Fin k) (P : Finset (GadgetQuery k))
    (inside : ∀ q ∈ P, triple i ⊆ q.val) : P.card ≤ 3*k := by
  let U := (univ : Finset (GadgetTaxon k)) \ triple i
  have size : U.card = 3*k := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),taxa_card,triple_size]
    omega
  have sub : P.image Subtype.val ⊆ U.image (fun x => insert x (triple i)) := by
    intro q hq
    obtain ⟨q,hp,rfl⟩ := mem_image.mp hq
    have t := inside q hp
    have one : (q.val \ triple i).card = 1 := by
      rw [card_sdiff_of_subset t,q.property,triple_size]
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have e := mem_sdiff.mp (hx.symm ▸ mem_singleton_self x : x ∈ q.val \ triple i)
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,e.2⟩,?_⟩
    apply eq_of_subset_of_card_le (insert_subset e.1 t)
    rw [card_insert_of_notMem e.2,triple_size,q.property]
  rw [← size,← card_image_of_injective P (Subtype.val_injective)]
  exact (card_le_card sub).trans card_image_le

private lemma outsiders (i : Fin k) (d : ℕ) (hd : d ≤ 3*k) :
    ∃ R : Finset (Finset (GadgetTaxon k)), R.card = d ∧
      ∀ q ∈ R, q.card = 4 ∧ triple i ⊆ q := by
  let U := (univ : Finset (GadgetTaxon k)) \ triple i
  have hu : U.card = 3*k := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),taxa_card,triple_size]
    omega
  obtain ⟨A,hA,sz⟩ := exists_subset_card_eq (s := U) (n := d) (hu.symm ▸ hd)
  refine ⟨A.image (fun x => insert x (triple i)),?_,?_⟩
  · rw [card_image_iff.mpr _,sz]
    intro a ha b hb e
    change insert a (triple i) = insert b (triple i) at e
    have h : a ∈ insert b (triple i) := by rw [← e]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp (hA ha)).2
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact ⟨by rw [card_insert_of_notMem (mem_sdiff.mp (hA ha)).2,triple_size],subset_insert _ _⟩
end

/-- Each alternative changes a single cherry. No query can distinguish the
base from different single-cherry alternatives at once. -/
theorem faultGadget (k d : ℕ) (hd : d ≤ 3*k) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3*k+3 ∧
    ∃ (X base : Finset (Split (GadgetTaxon k)))
      (alt : Fin k → Finset (Split (GadgetTaxon k)))
      (label : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k))
      (S : Finset (Finset (GadgetTaxon k))),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧
      BinarySystem V r base ∧ base ⊆ X ∧
      (∀ i, BinarySystem V r (alt i) ∧ alt i ⊆ X ∧ alt i ≠ base) ∧
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : GadgetQuery k, Displays T (q.val,label T q)) ∧
      (∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j) ∧
      (∀ i, (univ.filter (fun q => label (alt i) q ≠ label base q)).card ≤ 3*k) ∧
      S.card ≤ k*d ∧ (∀ q ∈ S, q.card = 4 ∧ q ⊆ V) ∧
      (∀ A ∈ X, ∀ B ∈ X, Conflict A B → d ≤ (S.filter fun q => Witnesses q A B).card) := by
  intro V r
  have total (T : Finset (Split (GadgetTaxon k))) (q : GadgetQuery k) :
      ∃ u, BinarySystem V r T → Displays T (q.val,u) := by
    by_cases hT : BinarySystem V r T
    · obtain ⟨u,hu⟩ := totalResolution V r T (mem_univ _) hT q.val (subset_univ _) q.property
      exact ⟨u,fun _ => hu⟩
    exact ⟨∅,fun h => (hT h).elim⟩
  choose label ok using total
  have he (f : Fin k → Bool) (q : GadgetQuery k) := ok _ q (system_binary f)
  choose R sz good using fun i : Fin k => outsiders i d hd
  let S := univ.biUnion R
  let base := system (fun _ : Fin k => false)
  let alt := fun i : Fin k => system (fun j => decide (j=i))
  refine ⟨taxa_card k,allowed k,base,alt,label,S,?_,allowed_valid,system_binary _,sdiff_subset,
    ?_,fun T ht _ q => ok T q ht,?_,?_,?_,?_,?_⟩
  · rw [allowed_card,show V.card = _ from taxa_card k]
    omega
  · intro i
    refine ⟨system_binary _,sdiff_subset,?_⟩
    intro e
    have eq := congrFun (system_inj e) i
    simp at eq
  · intro i j q hi hj
    exact at_most_one q i j (known_bit label he i q hi) (known_bit label he j q hj)
  · intro i
    exact triple_limit i _ (fun q hq => known_bit label he i q (mem_filter.mp hq).2)
  · exact le_trans card_biUnion_le (by simp [sz])
  · intro q hq
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hq
    exact ⟨(good i q h).1,subset_univ _⟩
  · intro A ha B hB cross
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hB
    obtain ⟨eq,hb,hc,ne⟩ := cross_tags _ _ cross
    simp only at eq hb hc ne
    subst j
    rw [← sz i]
    apply card_le_card
    intro q hq
    obtain ⟨size,sub⟩ := good i q hq
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hq⟩,
      triple_hit i q size sub b c hb hc ne⟩

end SparseQuest
