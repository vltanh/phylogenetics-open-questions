module

public import ClusterCuts.Internal

@[expose] public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

section

variable {E V : Type} [DecidableEq E]

private lemma chance_step {U : Finset E} {e : E} (he : e ∉ U) (p : ℝ)
    (ev : Finset E → Prop) :
    chance (insert e U) (fun _ => p) ev =
      (1-p) * chance U (fun _ => p) ev +
        p * chance U (fun _ => p) (fun G => ev (insert e G)) := by
  simp only [chance, sum_filter, sum_powerset_insert he, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro G hG
    have eg : e ∉ G := fun h => he (mem_powerset.mp hG h)
    have eo : e ∉ U \ G := fun h => he (mem_sdiff.mp h).1
    simp only [mul_ite, mul_zero, graphMass, insert_sdiff_of_notMem _ eg, prod_insert eo]
    ring_nf
  · apply sum_congr rfl
    intro G hG
    have eg : e ∉ G := fun h => he (mem_powerset.mp hG h)
    have h : insert e U \ insert e G = U \ G := by
      ext x
      simp only [mem_sdiff, mem_insert]
      grind
    simp only [mul_ite, mul_zero, graphMass, prod_insert eg, h]
    ring_nf

private def highDegrees (D : V → Finset E) (t : ℝ) (G : Finset E) :=
  ∀ v, t < ((G ∩ D v).card : ℝ)

private lemma chance_disjoint [Fintype V] {U : Finset E} (D : V → Finset E) (p t : ℝ) (n : ℕ)
    (sub : ∀ v, D v ⊆ U) (size : ∀ v, (D v).card = n)
    (sep : ∀ v w, v ≠ w → Disjoint (D v) (D w)) :
    chance U (fun _ => p) (highDegrees D t) = (1 - binTail n p t)^Fintype.card V := by
  have aux (S : Finset V) :
      chance U (fun _ => p) (fun G => ∀ v ∈ S, t < ((G ∩ D v).card : ℝ)) =
        (1 - binTail n p t)^S.card := by
    induction S using Finset.induction_on with
    | empty => simp [chance_true]
    | @insert x S hx ih =>
      let B := S.biUnion D
      have bx : Disjoint (D x) B := by
        rw [disjoint_left]
        intro e he hb
        obtain ⟨y, hy, hey⟩ := mem_biUnion.mp hb
        exact disjoint_left.mp (sep x y (by grind)) he hey
      have bsub : B ⊆ U := biUnion_subset.mpr (fun v _ => sub v)
      have eq : (fun G => ∀ v ∈ S, t < ((G ∩ D v).card : ℝ)) =
          (fun G => ∀ v ∈ S, t < (((G ∩ B) ∩ D v).card : ℝ)) := by
        funext G
        apply propext
        apply forall_congr'
        intro v
        apply forall_congr'
        intro hv
        rw [inter_assoc, inter_eq_right.mpr (subset_biUnion_of_mem D hv)]
      have one : chance U (fun _ => p) (fun G => t < ((G ∩ D x).card : ℝ)) =
          1 - binTail n p t := by
        have h := chance_not U (fun _ => p) (fun G => ((G ∩ D x).card : ℝ) ≤ t)
        rw [chance_binTail U _ (D x) p t (sub x) (fun _ _ => rfl), size] at h
        simpa only [not_le] using h
      simp only [forall_mem_insert, card_insert_of_notMem hx, pow_succ']
      have eq' (G) := congrFun eq G
      rw [← ih, ← one]
      simpa only [← eq'] using
        (chance_independent U (fun _ => p) _ _ (sub x) bsub bx (fun G => t < (G.card : ℝ))
          (fun G => ∀ v ∈ S, t < ((G ∩ D v).card : ℝ)))
  unfold highDegrees
  simpa using aux univ

private lemma high_mono {D : V → Finset E} {t : ℝ} {G H : Finset E} (sub : G ⊆ H)
    (h : highDegrees D t G) : highDegrees D t H :=
  fun v => lt_of_lt_of_le (h v) (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter sub (Subset.refl _))))

private lemma prefer_both {U : Finset E} (p t : ℝ) (D : V → Finset E) (e f : E)
    (v w : V) (ne : v ≠ w)
    (he : ∀ x, e ∈ D x ↔ x = v) (hf : ∀ x, f ∈ D x ↔ x = w) :
    let P := highDegrees D t
    let prob := chance U (fun _ => p)
    prob (fun G => P (insert f (insert e G)) ∧ ¬P (insert e G) ∧ ¬P (insert f G)) =
      prob P + prob (fun G => P (insert f (insert e G))) -
        prob (fun G => P (insert e G)) - prob (fun G => P (insert f G)) := by
  dsimp only
  simp only [chance, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro G _
  let P := highDegrees D t
  have h1 : P G → P (insert e G) := high_mono (subset_insert _ _)
  have h2 : P G → P (insert f G) := high_mono (subset_insert _ _)
  have h3 : P (insert e G) → P (insert f (insert e G)) := high_mono (subset_insert _ _)
  have h4 : P (insert f G) → P (insert f (insert e G)) :=
    high_mono (insert_subset_insert _ (subset_insert _ _))
  have h5 : P (insert e G) → P (insert f G) → P G := by
    intro h k x
    by_cases hx : x = v
    · simpa only [insert_inter_of_notMem ((hf x).not.mpr (hx ▸ ne))] using k x
    · simpa only [insert_inter_of_notMem ((he x).not.mpr hx)] using h x
  dsimp [P] at h1 h2 h3 h4 h5
  split_ifs <;> grind

private lemma low_neighbor {D : V → Finset E} {t : ℝ} {G : Finset E} {e : E} {v : V}
    (he : ∀ x, e ∈ D x ↔ x = v)
    (passes : highDegrees D t (insert e G)) (fails : ¬highDegrees D t G) :
    ((G ∩ D v).card : ℝ) ≤ t := by
  by_contra! h
  apply fails
  intro x
  by_cases hx : x = v
  · exact hx ▸ h
  · simpa only [insert_inter_of_notMem ((he x).not.mpr hx)] using passes x

private lemma chance_outer {U : Finset E} {e : E} {p t : ℝ} (he : e ∉ U)
    (hp : 0 ≤ p) (hp1 : p < 1) (D : Finset E) (sub : D ⊆ insert e U) :
    chance U (fun _ => p) (fun G => ((G ∩ D).card : ℝ) ≤ t) ≤ binTail D.card p t / (1-p) := by
  rw [le_div_iff₀ (sub_pos.mpr hp1), mul_comm,
    ← chance_binTail _ (fun _ => p) D p t sub (fun _ _ => rfl), chance_step he]
  exact le_add_of_nonneg_right (mul_nonneg hp (chance_nonneg U _
    (fun _ _ => ⟨hp, hp1.le⟩) _))

private lemma chance_congr_on {U : Finset E} (p : ℝ) {A B : Finset E → Prop}
    (h : ∀ G ⊆ U, A G ↔ B G) :
    chance U (fun _ => p) A = chance U (fun _ => p) B := by
  unfold chance
  refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
  exact fun G hg => h G (mem_powerset.mp hg)

private lemma chance_two_low {U : Finset E} {e : E} {p t : ℝ} (he : e ∉ U)
    (hp : 0 ≤ p) (hp1 : p < 1) (A B : Finset E) (sa : A ⊆ insert e U)
    (sb : B ⊆ insert e U) (sep : Disjoint (A.erase e) (B.erase e)) :
    chance U (fun _ => p)
      (fun G => ((G ∩ A).card : ℝ) ≤ t ∧ ((G ∩ B).card : ℝ) ≤ t) ≤
      binTail A.card p t / (1-p) * (binTail B.card p t / (1-p)) := by
  let low := fun G : Finset E => (G.card : ℝ) ≤ t
  let prob := chance U (fun _ => p)
  have erase (D : Finset E) (G : Finset E) (sub : G ⊆ U) : G ∩ D = G ∩ D.erase e := by
    ext x
    simp only [mem_inter, mem_erase]
    grind
  have restrict (D : Finset E) : prob (fun G => low (G ∩ D)) =
      prob (fun G => low (G ∩ D.erase e)) :=
    chance_congr_on p (fun G sub => by rw [← erase D G sub])
  have eq : prob (fun G => low (G ∩ A) ∧ low (G ∩ B)) =
      prob (fun G => low (G ∩ A.erase e) ∧ low (G ∩ B.erase e)) :=
    chance_congr_on p (fun G sub => by rw [← erase A G sub, ← erase B G sub])
  rw [show chance U (fun _ => p)
    (fun G => ((G ∩ A).card : ℝ) ≤ t ∧ ((G ∩ B).card : ℝ) ≤ t) =
    prob (fun G => low (G ∩ A.erase e) ∧ low (G ∩ B.erase e)) from eq]
  have sub (D : Finset E) (hd : D ⊆ insert e U) : D.erase e ⊆ U := by
    intro x hx
    exact (mem_insert.mp (hd (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have ind := chance_independent U (fun _ => p) _ _ (sub A sa) (sub B sb) sep low low
  unfold prob at restrict
  rw [← restrict A, ← restrict B] at ind
  exact ind.trans_le (mul_le_mul (chance_outer he hp hp1 A sa) (chance_outer he hp hp1 B sb)
    (chance_nonneg U _ (fun _ _ => ⟨hp, hp1.le⟩) _)
    (div_nonneg (binTail_nonneg _ _ _ ⟨hp, hp1.le⟩) (sub_pos.mpr hp1).le))

private lemma step_identity {U : Finset E} {e f : E} {p t : ℝ} (he : e ∉ U)
    (hf : f ∉ insert e U) {D : V → Finset E} {v w : V} (ne : v ≠ w)
    (first : ∀ x, e ∈ D x ↔ x = v) (second : ∀ x, f ∈ D x ↔ x = w)
    (P : Finset E → Prop)
    (none : ∀ G ⊆ U, P G ↔ highDegrees D t G)
    (both : ∀ G ⊆ U, P (insert e G) ↔ highDegrees D t (insert f (insert e G))) :
    let Q := highDegrees D t
    chance (insert e U) (fun _ => p) P -
      chance (insert f (insert e U)) (fun _ => p) Q =
        p*(1-p) * chance U (fun _ => p)
          (fun G => Q (insert f (insert e G)) ∧ ¬Q (insert e G) ∧ ¬Q (insert f G)) := by
  dsimp only
  rw [chance_step he, chance_step hf, chance_step he, chance_step he,
    chance_congr_on p none, chance_congr_on p both,
    prefer_both p t D e f v w ne first second]
  ring

variable [DecidableEq V]

private def detach (D : V → Finset E) (w : V) (e f : E) (x : V) :=
  if x = w then insert f ((D x).erase e) else D x

private lemma detach_delta {U : Finset E} {e f : E} {p t : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (he : e ∉ U) (hf : f ∉ insert e U) {D : V → Finset E} {v w : V} (ne : v ≠ w)
    (first : ∀ x, e ∈ D x ↔ x = v ∨ x = w) (sub : ∀ x, D x ⊆ insert e U)
    (sep : Disjoint ((D v).erase e) ((D w).erase e)) :
    chance (insert e U) (fun _ => p) (highDegrees D t) -
      chance (insert f (insert e U)) (fun _ => p) (highDegrees (detach D w e f) t) ∈
      Set.Icc 0 (p * binTail (D v).card p t * binTail (D w).card p t / (1-p)) := by
  let D' := detach D w e f
  have hew := (first w).mpr (Or.inr rfl)
  have fresh (x : V) : f ∉ D x := fun h => hf (sub x h)
  have fne : f ≠ e := fun eq => hf (eq.symm ▸ mem_insert_self _ _)
  have eonly (x : V) : e ∈ D' x ↔ x = v := by
    by_cases h : x = w
    · subst x
      simp [D', detach, Ne.symm ne, Ne.symm fne]
    · simp [D', detach, h, first]
  have fonly (x : V) : f ∈ D' x ↔ x = w := by
    by_cases h : x = w <;> simp [D', detach, h, fresh]
  have hold (G : Finset E) (hG : G ⊆ U) (x : V) : G ∩ D' x = G ∩ D x := by
    have eg : e ∉ G := fun h => he (hG h)
    have fg : f ∉ G := fun h => hf (mem_insert_of_mem (hG h))
    ext u
    simp only [D', detach, mem_inter]
    split <;> simp only [mem_insert, mem_erase]
    grind
  have withBoth (G : Finset E) (hG : G ⊆ U) (x : V) :
      (insert f (insert e G) ∩ D' x).card = (insert e G ∩ D x).card := by
    have eg : e ∉ G := fun h => he (hG h)
    have fg : f ∉ G := fun h => hf (mem_insert_of_mem (hG h))
    by_cases h : x = w
    · subst x
      rw [insert_inter_of_mem ((fonly w).mpr rfl),
        insert_inter_of_notMem ((eonly w).not.mpr ne.symm), hold G hG,
        insert_inter_of_mem hew, card_insert_of_notMem, card_insert_of_notMem]
      · exact fun h => eg (mem_inter.mp h).1
      · exact fun h => fg (mem_inter.mp h).1
    · rw [insert_inter_of_notMem ((fonly x).not.mpr h)]
      simp [D', detach, h]
  have none (G : Finset E) (hG : G ⊆ U) : highDegrees D t G ↔ highDegrees D' t G := by
    simp only [highDegrees, hold G hG]
  have both (G : Finset E) (hG : G ⊆ U) :
      highDegrees D t (insert e G) ↔ highDegrees D' t (insert f (insert e G)) := by
    simp only [highDegrees, withBoth G hG]
  rw [step_identity he hf ne eonly fonly _ none both]
  have hq : 0 ≤ p*(1-p) := mul_nonneg hp (sub_pos.mpr hp1).le
  have valid : ∀ _e ∈ U, p ∈ Set.Icc 0 1 := fun _ _ => ⟨hp, hp1.le⟩
  refine ⟨mul_nonneg hq (chance_nonneg U (fun _ => p) valid _), ?_⟩
  have upper := chance_two_low (t := t) he hp hp1 (D v) (D w) (sub v) (sub w) sep
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ upper) hq) ?_
  · apply chance_mono _ _ valid
    intro G hG h
    obtain ⟨pass, ne', nf'⟩ := h
    have hw := low_neighbor fonly pass ne'
    rw [insert_comm] at pass
    have hv := low_neighbor eonly pass nf'
    rw [insert_inter_of_notMem ((fonly v).not.mpr ne), hold G hG] at hv
    rw [insert_inter_of_notMem ((eonly w).not.mpr ne.symm), hold G hG] at hw
    exact ⟨hv,hw⟩
  · have := sub_pos.mpr hp1
    exact le_of_eq (by field_simp)

private lemma detach_bound [Fintype V] (p t : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (n : ℕ)
    (backup : E → E) (inj : Function.Injective backup)
    (U T : Finset E) (D : V → Finset E)
    (sub : ∀ x, D x ⊆ U) (size : ∀ x, (D x).card = n)
    (ov : ∀ x y, x ≠ y → (D x ∩ D y).card ≤ 1)
    (inside : ∀ x y, x ≠ y → D x ∩ D y ⊆ T)
    (shared : ∀ e ∈ T, ∃ v w, v ≠ w ∧ ∀ x, e ∈ D x ↔ x = v ∨ x = w)
    (fresh : ∀ e ∈ T, backup e ∉ U) :
    chance U (fun _ => p) (highDegrees D t) - (1-binTail n p t)^Fintype.card V ∈
      Set.Icc 0 (T.card * (p * binTail n p t * binTail n p t / (1-p))) := by
  induction T using Finset.induction_on generalizing U D with
  | empty =>
    have sep (x y) (h : x ≠ y) : Disjoint (D x) (D y) :=
      disjoint_iff_inter_eq_empty.mpr (subset_empty.mp (inside x y h))
    rw [chance_disjoint D p t n sub size sep]
    simp
  | @insert e T he ih =>
    obtain ⟨v,w,ne,hvw⟩ := shared e (mem_insert_self _ _)
    have ev := (hvw v).mpr (Or.inl rfl)
    have ew := (hvw w).mpr (Or.inr rfl)
    have eu := sub v ev
    have fu := fresh e (mem_insert_self _ _)
    let f := backup e
    let D' := detach D w e f
    have old (x : V) : f ∉ D x := fun h => fu (sub x h)
    have nefe : e ≠ f := fun eq => (show f ∉ U from fu) (eq ▸ eu)
    have sub' (x : V) : D' x ⊆ insert f U := by
      by_cases h : x = w
      · simp only [D', detach, h, ite_true]
        exact insert_subset_insert _ ((erase_subset _ _).trans (sub w))
      · simp only [D', detach, h, ite_false]
        exact (sub x).trans (subset_insert _ _)
    have size' (x : V) : (D' x).card = n := by
      by_cases h : x = w
      · subst x
        have hn : f ∉ (D w).erase e := fun h => old w (mem_erase.mp h).2
        simp only [D', detach, ite_true, card_insert_of_notMem hn, card_erase_add_one ew, size]
      · simp [D', detach, h, size]
    have only (x : V) : f ∈ D' x ↔ x = w := by
      by_cases h : x = w <;> simp [D', detach, h, old]
    have eonly (x : V) : e ∈ D' x ↔ x = v := by
      by_cases h : x = w
      · subst x
        simp [D', detach, ne.symm, nefe]
      · simp [D', detach, h, hvw]
    have rest (x : V) (g : E) (he' : g ≠ e) (hf' : g ≠ f) : g ∈ D' x ↔ g ∈ D x := by
      by_cases hx : x = w <;> simp [D', detach, hx, he', hf']
    have smaller (x y) (h : x ≠ y) : D' x ∩ D' y ⊆ (D x ∩ D y).erase e := by
      intro g hg
      obtain ⟨gx,gy⟩ := mem_inter.mp hg
      have ge : g ≠ e := by
        rintro rfl
        exact h (((eonly x).mp gx).trans ((eonly y).mp gy).symm)
      have gf : g ≠ f := by
        rintro rfl
        exact h (((only x).mp gx).trans ((only y).mp gy).symm)
      exact mem_erase.mpr ⟨ge, mem_inter.mpr ⟨(rest x g ge gf).mp gx, (rest y g ge gf).mp gy⟩⟩
    have ov' (x y) (h : x ≠ y) : (D' x ∩ D' y).card ≤ 1 :=
      (card_le_card ((smaller x y h).trans (erase_subset _ _))).trans (ov x y h)
    have inside' (x y) (h : x ≠ y) : D' x ∩ D' y ⊆ T := by
      intro g hg
      obtain ⟨ge,mem⟩ := mem_erase.mp (smaller x y h hg)
      exact (mem_insert.mp (inside x y h mem)).resolve_left ge
    have shared' (g : E) (hg : g ∈ T) : ∃ x y, x ≠ y ∧ ∀ z, g ∈ D' z ↔ z = x ∨ z = y := by
      obtain ⟨x,y,hxy,h⟩ := shared g (mem_insert_of_mem hg)
      have ge : g ≠ e := by grind
      have gf : g ≠ f := fun eq => old x (eq ▸ (h x).mpr (Or.inl rfl))
      exact ⟨x,y,hxy,fun z => (rest z g ge gf).trans (h z)⟩
    have fresh' (g : E) (hg : g ∈ T) : backup g ∉ insert f U := by
      have ge : g ≠ e := by grind
      exact fun h => fresh g (mem_insert_of_mem hg) ((mem_insert.mp h).resolve_left
        (fun eq => ge (inj eq)))
    have ih' := ih (insert f U) D' sub' size' ov' inside' shared' fresh'
    have sep : Disjoint ((D v).erase e) ((D w).erase e) := by
      rw [disjoint_left]
      intro g gv gw
      exact (mem_erase.mp gv).1 ((card_le_one.mp (ov v w ne)) g
        (mem_inter.mpr ⟨(mem_erase.mp gv).2,(mem_erase.mp gw).2⟩) e (mem_inter.mpr ⟨ev,ew⟩))
    have delta := detach_delta (t := t) (f := f) hp hp1 (notMem_erase e U)
      (by rwa [insert_erase eu]) ne hvw (by rwa [insert_erase eu]) sep
    rw [insert_erase eu, size, size] at delta
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    change chance U (fun _ => p) (highDegrees D t) -
      chance (insert f U) (fun _ => p) (highDegrees D' t) ∈ _ at delta
    exact ⟨by linarith only [ih'.1, delta.1], by linarith only [ih'.2, delta.2]⟩

end

/-- The probability that all degrees exceed the cutoff is at least the
independent product. The excess is bounded by summing one correction per
shared edge. -/
theorem degree_decoupling {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset (V × V)) (p t : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (orient : ∀ x y : V, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U))
    (loopless : ∀ x : V, (x,x) ∉ U) :
    chance U (fun _ => p) (fun G => ∀ x, t < cutWeight (weightGraph G) Finset.univ {x}) -
      (1-binTail (Fintype.card V-1) p t)^Fintype.card V ∈
      Set.Icc 0 (U.card * (p * binTail (Fintype.card V-1) p t *
        binTail (Fintype.card V-1) p t / (1-p))) := by
  let D := fun x : V => across U univ {x}
  have ho : ∀ x ∈ univ, ∀ y ∈ univ, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U) :=
    fun x _ y _ => orient x y
  have sub (x) : D x ⊆ U := filter_subset ..
  have size (x) : (D x).card = Fintype.card V - 1 := by
    unfold D
    rw [across_size (subset_univ _) ho, card_univ, card_singleton, one_mul]
  have ov (x y) (h : x ≠ y) : (D x ∩ D y).card ≤ 1 :=
    across_overlap (mem_univ _) (mem_univ _) h ho
  have shared (e : V × V) (h : e ∈ U) : ∃ v w, v ≠ w ∧ ∀ x, e ∈ D x ↔ x = v ∨ x = w := by
    obtain ⟨v,w⟩ := e
    have ne : v ≠ w := by rintro rfl; exact loopless v h
    refine ⟨v,w,ne,?_⟩
    intro x
    simp only [D, across, mem_filter, h, mem_singleton, mem_sdiff, mem_univ, true_and]
    grind
  have fresh (e : V × V) (h : e ∈ U) : e.swap ∉ U := by
    obtain ⟨v,w⟩ := e
    exact (orient v w (by rintro rfl; exact loopless v h)).mp h
  have eq : chance U (fun _ => p) (fun G => ∀ x, t < cutWeight (weightGraph G) univ {x}) =
      chance U (fun _ => p) (highDegrees D t) := by
    apply chance_congr_on
    intro G hG
    unfold highDegrees D
    exact forall_congr' fun x => by rw [across_weight (subset_univ _) hG ho]
  rw [eq]
  exact detach_bound p t hp hp1 _ Prod.swap (fun x y h => by simpa using congrArg Prod.swap h)
    U U D sub size ov (fun x _ _ => inter_subset_left.trans (sub x)) shared fresh

end ClusterCuts
