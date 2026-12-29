module
public import BackboneDegree.Patterns
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

def exactOn (C : Fin k → Fin n → Fin r) (L : Finset (Finset (Fin n)))
    (J : Finset (Fin k)) : Prop :=
  ∀ s ∈ L, permits C J s → Allowed C s

variable {L : Finset (Finset (Fin n))} {D : Finset (Fin n)}

theorem small_list (hd : spans L D) : L.card ≤ 2^D.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun s => s ∩ D)
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  intro s hs t ht he
  ext x
  obtain ⟨y,hy,h⟩ := hd x
  rw [h s hs,h t ht]
  change s ∩ D = t ∩ D at he
  exact ⟨fun hx => (mem_inter.mp (he ▸ (mem_inter.mpr ⟨hx,hy⟩ : y ∈ s ∩ D))).1,
    fun hx => (mem_inter.mp (he.symm ▸ (mem_inter.mpr ⟨hx,hy⟩ : y ∈ t ∩ D))).1⟩

theorem terminal (C : Fin k → Fin n → Fin r) (hd : spans L D) (hr : D.card ≤ r) :
    ∃ J : Finset (Fin k), J.card ≤ limit r D.card ∧ exactOn C L J := by
  by_cases cmp : r^4 ≤ 2^r
  · obtain ⟨J,hj,he⟩ := by_patterns C hd
    refine ⟨J,hj.trans ?_,he⟩
    unfold limit cap
    rw [min_eq_right cmp]
    exact (Nat.pow_le_pow_left hr 4).trans (Nat.le_add_right _ _)
  let B := L.filter fun s => ¬Allowed C s
  have ex (s : ↥B) : ∃ j, 1 < (crosses (C j) s).card := by
    by_contra! h
    exact (mem_filter.mp s.property).2 h
  choose f hf using ex
  refine ⟨B.attach.image f,card_image_le.trans ?_,?_⟩
  · rw [card_attach]
    unfold limit cap
    rw [min_eq_left (le_of_not_ge cmp)]
    exact (card_filter_le _ _).trans ((small_list hd).trans
      ((Nat.pow_le_pow_right (by decide) hr).trans (Nat.le_add_right _ _)))
  intro s hs hp
  by_contra h
  let x : ↥B := ⟨s,mem_filter.mpr ⟨hs,h⟩⟩
  exact (Nat.not_le.mpr (hf x)) (hp _ (mem_image_of_mem _ (mem_attach _ _)))

theorem limit_split (d : ℕ) (p : Fin r → ℕ)
    (h : (∑ a, potential r (p a)) < potential r d) :
    (∑ a, limit r (p a)) + 1 ≤ limit r d := by
  unfold limit
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  have h' := Nat.mul_le_mul_left (1 + r * cap r) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h'
  exact le_trans (by simpa only [add_assoc, add_left_comm, add_comm] using h') (Nat.le_add_left _ _)

theorem reduce_list (C : Fin k → Fin n → Fin r) (hr : 0 < r) (hd : spans L D) :
    ∃ J : Finset (Fin k), J.card ≤ limit r D.card ∧ exactOn C L J := by
  induction hsize : D.card using Nat.strong_induction_on generalizing D L with
  | ind d ih =>
    subst d
    by_cases h : D.card ≤ r
    · exact terminal C hd h
    by_cases all : ∀ s ∈ L, Allowed C s
    · exact ⟨∅,by simp,fun s hs _ => all s hs⟩
    unfold Allowed at all
    push Not at all
    obtain ⟨s,hs,j,hj⟩ := all
    obtain ⟨E,hE,he⟩ := budget_parts (c := C j) hd hs hj (Nat.lt_of_not_ge h)
    have kids (a : Fin r) : ∃ J : Finset (Fin k),
        J.card ≤ limit r (E a).card ∧ exactOn C (part L (C j) a) J := by
      exact ih _ (hE a).1 (hE a).2 rfl
    choose J hJ using kids
    refine ⟨insert j (univ.biUnion J),?_,?_⟩
    · have hcard : (univ.biUnion J).card ≤ ∑ a, limit r (E a).card :=
        card_biUnion_le.trans (sum_le_sum fun a _ => (hJ a).1)
      exact (card_insert_le _ _).trans
        ((Nat.succ_le_succ hcard).trans (limit_split D.card (fun a => (E a).card) he))
    intro t ht hp
    obtain ⟨a,ha⟩ := (one_cross hr).mp (hp j (mem_insert_self _ _))
    exact (hJ a).2 t (mem_filter.mpr ⟨ht,ha⟩)
      (fun i hi => hp i (mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,hi⟩)))

theorem compress_columns {n k r : ℕ} (C : Fin k → Fin n → Fin r) (hr : 0 < r) :
    ∃ J : Finset (Fin k), J.card ≤ limit r n ∧ ∀ s, permits C J s ↔ Allowed C s := by
  obtain ⟨J,hj,he⟩ := reduce_list (L := univ) (D := univ) C hr
    (fun x => ⟨x,mem_univ _,fun _ _ => Iff.rfl⟩)
  rw [card_univ,Fintype.card_fin] at hj
  exact ⟨J,hj,fun s => ⟨he s (mem_univ _),fun h j _ => h j⟩⟩

end BackboneDegree
