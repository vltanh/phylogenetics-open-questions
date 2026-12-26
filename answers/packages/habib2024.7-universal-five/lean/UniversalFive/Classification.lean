module
public import UniversalFive.Extension
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

theorem avoidance_iff {n k : ℕ} (T : Profile n) (ht : binary T) :
    universal k T ↔ ¬ spoils k T := by
  constructor
  · rintro u ⟨S,hs,w⟩
    obtain ⟨f,m⟩ := u.2 S hs
    obtain ⟨a,b,c,d,v,no⟩ := w f
    exact no ((m a b c d).mp v)
  intro ok
  refine ⟨ht,fun S hs => ?_⟩
  by_contra bad
  refine ok ⟨S,hs,fun f => ?_⟩
  by_contra! h
  have m : Match (restrict T f) (restrict S f) univ :=
    fun _ _ _ _ _ _ _ _ => h _ _ _ _
  have r := m.reverse (ht.res f) (hs.res f)
  exact bad ⟨f,fun a b c d => ⟨h a b c d,
    r (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)⟩⟩

theorem listed_from_data (h : FiveData) (H : Shape) (mem : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) := by
  obtain ⟨bt,ok,bad⟩ := h.1 H mem
  refine ⟨(avoidance_iff _ bt).mpr ok,?_⟩
  intro m f lt u
  obtain ⟨j,e,g,v⟩ := delete_step bt f lt u
  exact (avoidance_iff _ v.1).mp v (bad j e g)

theorem min_size (H : Shape) (mem : H ∈ minimalFive) : 11 ≤ H.leaves := by
  have ok : minimalFive.all (fun H => decide (11 ≤ H.leaves)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ok H mem)

theorem holds {n : ℕ} (h : FiveData) {T : Profile n} (ht : binary T)
    (w : ∃ H ∈ minimalFive, contains T H) : universal 5 T := by
  obtain ⟨H,e,f,q⟩ := w
  have b : restrict T f = profileOf H := by
    funext a b c d; exact propext (q a b c d)
  exact restriction_upward T f ht (b.symm ▸ (listed_from_data h H e).1)

theorem frontier (h : FiveData) (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 13)
    (T : Profile n) (ht : binary T) :
    (n < 13 ∧ spoils 5 T) ∨ ∃ H ∈ minimalFive, contains T H := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases d : n = 10 ∨ deletionBad T
    · rcases h.2.2 n lo hi T ht d with b|⟨H,m,_,c⟩
      · exact Or.inl b
      exact Or.inr ⟨H,m,c⟩
    unfold deletionBad at d
    push Not at d
    obtain ⟨ne,j,eq,g,ok⟩ := d
    rcases ih j (by omega) (by omega) (by omega) _ (ht.res g) with b|⟨H,m,f,c⟩
    · exact (ok b.2).elim
    exact Or.inr ⟨H,m,f.trans g,c⟩

theorem first_from_data (h : FiveData) (n : ℕ) : hasHost 5 n ↔ 11 ≤ n := by
  constructor
  · intro hh
    by_contra! lt
    obtain ⟨_,T,u⟩ := hh.up (by omega : n ≤ 10)
    rcases frontier h 10 le_rfl (by decide) _ u.1 with b|⟨H,m,f,_⟩
    · exact (avoidance_iff _ u.1).mp u b.2
    have v : H.leaves ≤ 10 := by simpa using Fintype.card_le_of_injective f f.injective
    exact (by omega : ¬ 11 ≤ 10) ((min_size H m).trans v)
  intro le
  have ex : ∃ H ∈ minimalFive, H.leaves = 11 :=
    ⟨⟨11,[18,36,54,310,374,886,1032,1918]⟩,List.mem_cons_self,rfl⟩
  obtain ⟨H,m,e⟩ := ex
  have w : hasHost 5 H.leaves := ⟨by omega,_,(listed_from_data h H m).1⟩
  exact w.up (by omega)


theorem all_from_data (h : FiveData) (n : ℕ) : everyHost 5 n ↔ 13 ≤ n := by
  constructor
  · intro he
    by_contra! le
    obtain ⟨T,ht,bad⟩ := h.2.1
    exact (avoidance_iff _ ht).mp ((he.up (by omega : n ≤ 12)).2 T ht) bad
  intro le
  have at13 : everyHost 5 13 := by
    refine ⟨by decide,fun T ht => holds h ht ?_⟩
    exact (frontier h 13 (by decide) le_rfl T ht).resolve_left fun b => (lt_irrefl _) b.1
  exact at13.up le

theorem classification_from_data (h : FiveData) {n : ℕ} (T : Profile n)
    (ht : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H := by
  refine ⟨fun u => ?_,holds h ht⟩
  obtain ⟨f,_⟩ := u.2 _ ht
  have sz : 5 ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have lo := (first_from_data h n).mp ⟨sz,_,u⟩
  by_cases hi : n ≤ 13
  · exact (frontier h n (by omega) hi T ht).resolve_left fun b => (avoidance_iff _ ht).mp u b.2
  let g := Fin.castLEEmb (by omega : 13 ≤ n)
  rcases frontier h 13 (by decide) le_rfl _ (ht.res g) with b|⟨H,m,j,c⟩
  · exact ((lt_irrefl _) b.1).elim
  exact ⟨H,m,j.trans g,c⟩

theorem terrace_from_data (h : FiveData) {n r : ℕ} (T : Profile n) (ht : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H := by
  rw [gene_iff T ht]
  exact forall_congr' fun i => classification_from_data h _ (ht.res (f i))

theorem six_from_data (h : SixData) (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n := by
  intro hh
  obtain ⟨_,T,u⟩ := hh.up (by omega : n ≤ 17)
  exact (avoidance_iff _ u.1).mp u (h T u.1)

end UniversalFive
