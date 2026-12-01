module
public import LinearQuartets.Main
public import LinearQuartets.AnchorModels

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

theorem trans_scope_injective {j k n : ℕ} (e : Scope k n)
    {a b : Scope j k} (h : a.trans e = b.trans e) : a = b := by
  ext i
  exact e.injective (congrArg (fun f : Scope j n => f i) h)

theorem add_point_scope {k n : ℕ} (e : Scope k n) (x : Fin n)
    (hx : x ∉ taxa e) :
    ∃ f : Scope (k+1) n, taxa f = insert x (taxa e) := by
  have hc : (insert x (taxa e)).card = k+1 := by simp [hx]
  exact ⟨(insert x (taxa e)).orderEmbOfFin hc,taxa_order _ hc⟩

theorem four_inter_ge_two {k n : ℕ} (e : Scope k n) (hk : k ≤ 6)
    (a b : Cell n) (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e) :
    2 ≤ (taxa a ∩ taxa b).card := by
  have hu : (taxa a ∪ taxa b).card ≤ k := by
    simpa using card_le_card (union_subset ha hb)
  have hc := card_union_add_card_inter (taxa a) (taxa b)
  simp only [taxa_card] at hc
  omega

theorem four_avoiding_point_eq {n : ℕ} (e : Scope 5 n) (x : Fin n)
    (hx : x ∈ taxa e) (a b : Cell n)
    (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e)
    (hxa : x ∉ taxa a) (hxb : x ∉ taxa b) : a = b := by
  have hc : ((taxa e).erase x).card = 4 := by rw [card_erase_of_mem hx]; simp
  have hea : taxa a = (taxa e).erase x :=
    eq_of_subset_of_card_le (subset_erase.mpr ⟨ha,hxa⟩) (by simp [hc])
  have heb : taxa b = (taxa e).erase x :=
    eq_of_subset_of_card_le (subset_erase.mpr ⟨hb,hxb⟩) (by simp [hc])
  exact taxa_inj (hea.trans heb.symm)

theorem scope_eq_add_point {n : ℕ} (c : Cell n) (x : Fin n)
    (hx : x ∉ taxa c) (e : Scope 5 n) (hc : taxa c ⊆ taxa e)
    (hxe : x ∈ taxa e) : taxa e = insert x (taxa c) := by
  symm
  apply eq_of_subset_of_card_le (insert_subset hxe hc)
  simp [hx]

theorem witness_scope_clean {n : ℕ} (P : PartialSystem n) (c : Cell n)
    (x : Fin n) (hw : FreeWitness P c x) (e : Scope 5 n)
    (hc : taxa c ⊆ taxa e) (hx : x ∈ taxa e) : CleanScope P e := by
  intro a b ha hb
  apply trans_scope_injective e
  have hxa := hw.2 (a.trans e) ha
    (four_inter_ge_two e (by decide) c (a.trans e) hc (taxa_trans_subset a e))
  have hxb := hw.2 (b.trans e) hb
    (four_inter_ge_two e (by decide) c (b.trans e) hc (taxa_trans_subset b e))
  exact four_avoiding_point_eq e x hx (a.trans e) (b.trans e)
    (taxa_trans_subset a e) (taxa_trans_subset b e) hxa hxb

theorem anchored_scope_clean {n : ℕ} (P : PartialSystem n) (g : Scope 6 n)
    (x : Fin n) (hx : ∀ c, taxa c ⊆ taxa g → P c = none → x ∉ taxa c)
    (e : Scope 5 n) (he : taxa e ⊆ taxa g) (hxe : x ∈ taxa e) : CleanScope P e := by
  intro a b ha hb
  apply trans_scope_injective e
  exact four_avoiding_point_eq e x hxe (a.trans e) (b.trans e)
    (taxa_trans_subset a e) (taxa_trans_subset b e)
    (hx _ ((taxa_trans_subset a e).trans he) ha)
    (hx _ ((taxa_trans_subset b e).trans he) hb)

theorem clean_support_unique {n : ℕ} (P : PartialSystem n) (e : Scope 5 n)
    (he : CleanScope P e) (a b : Cell n)
    (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e)
    (hpa : P a = none) (hpb : P b = none) : a = b := by
  obtain ⟨ca,hca⟩ := factor_embedding a e ha
  obtain ⟨cb,hcb⟩ := factor_embedding b e hb
  have hea : partialPull P e ca = none := by simpa only [partialPull,hca] using hpa
  have heb : partialPull P e cb = none := by simpa only [partialPull,hcb] using hpb
  have hh := he ca cb hea heb
  exact hca.symm.trans ((congrArg (fun d : Cell 5 => d.trans e) hh).trans hcb)

theorem linear_implies_witness {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) : WitnessHoles P := by
  intro c hp
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (s := taxa c) (t := (univ : Finset (Fin n))) (by
      simp only [taxa_card,card_univ,Fintype.card_fin]
      omega)
  refine ⟨x,hx,?_⟩
  intro d hd hint
  have he : c = d := by
    by_contra hne
    have hle := hP c d hp hd hne
    omega
  simpa only [← he] using hx

/-- A common taxon absent from all missing supports gives a witness for every
hole, even when almost all four-sets are missing. -/
theorem common_anchor_implies_witness {n : ℕ} (P : PartialSystem n)
    (x : Fin n) (hx : ∀ c, P c = none → x ∉ taxa c) : WitnessHoles P := by
  intro c hc
  exact ⟨x,hx c hc,fun d hd _ => hx d hd⟩

theorem restrict_extension {j k n : ℕ} (P : PartialSystem n)
    (e : Scope k n) (f : Scope j n) (d : Scope j k) (hd : d.trans e = f)
    (Q : System k) (hQ : Extends Q (partialPull P e)) :
    Extends (pull Q d) (partialPull P f) := by
  intro c v hv
  apply hQ (c.trans d) v
  change P (c.trans (d.trans e)) = some v
  rw [hd]
  exact hv

end LinearQuartets
