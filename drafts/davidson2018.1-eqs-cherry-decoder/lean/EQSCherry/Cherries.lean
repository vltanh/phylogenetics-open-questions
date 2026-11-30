module

public import EQSCherry.Elementary

@[expose] public section

namespace EQSCherry
open Finset
variable {α : Type*} [DecidableEq α]

theorem leaf_tripod {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) {x : α} (hx : x ∈ U) :
    ∃ V, Tripod U S V ∧ {x} ∈ V := by
  have hs := hS.complement _ (hS.singleton x hx)
  have card : 2 ≤ (U \ {x}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton]; omega
  obtain ⟨A,hA,B,hB,disj,un⟩ := hS.binary _ hs card
  have xA : x ∉ A := by
    intro ha
    have : x ∈ U \ {x} := un ▸ mem_union_left B ha
    simpa using this
  have xB : x ∉ B := by
    intro hb
    have : x ∈ U \ {x} := un ▸ mem_union_right A hb
    simpa using this
  have ab : A ≠ B := by
    intro eq
    obtain ⟨z,hz⟩ := hS.nonempty _ hA
    exact disjoint_left.mp disj hz (eq ▸ hz)
  have ax : A ≠ {x} := by intro eq; exact xA (eq.symm ▸ mem_singleton_self x)
  have bx : B ≠ {x} := by intro eq; exact xB (eq.symm ▸ mem_singleton_self x)
  refine ⟨{{x},A,B},⟨?_,?_,?_,?_⟩,by simp⟩
  · intro C hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact hS.singleton x hx
    · exact hA
    · exact hB
  · simp [ax,bx,ab,Ne.symm ax,Ne.symm bx]
  · intro C hc D hd ne
    simp only [mem_insert,mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl
    all_goals first | exact (ne rfl).elim | exact disj | exact disj.symm |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using xA |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using xB
  · simp only [biUnion_insert,singleton_biUnion,id_eq]
    rw [un]
    ext z
    by_cases eq : z=x
    · subst z; simp [hx]
    · simp [eq]

/-- Two singleton ports of one trivalent vertex form an edge side together. -/
theorem common_tripod_cherry {U : Finset α} {S V : Finset (Finset α)}
    (hS : BinarySystem U S) (hV : Tripod U S V) {x y : α}
    (ne : x ≠ y) (hx : {x} ∈ V) (hy : {y} ∈ V) : Cherry S x y := by
  have sn : ({x} : Finset α) ≠ {y} := by simpa using ne
  have pcard : ({{x},{y}} : Finset (Finset α)).card = 2 := by simp [sn]
  have notsub : ¬ V ⊆ {{x},{y}} := by
    intro sub; have := card_le_card sub; rw [hV.three,pcard] at this; omega
  obtain ⟨C,hC,hn⟩ := not_subset.mp notsub
  have cx : C ≠ {x} := by intro eq; exact hn (by simp [eq])
  have cy : C ≠ {y} := by intro eq; exact hn (by simp [eq])
  have veq := tripod_eq_three hV hx hy hC sn cx.symm cy.symm
  have xc : x ∉ C := by
    intro hc; exact disjoint_left.mp (hV.disjoint _ hx _ hC cx.symm) (mem_singleton_self x) hc
  have yc : y ∉ C := by
    intro hc; exact disjoint_left.mp (hV.disjoint _ hy _ hC cy.symm) (mem_singleton_self y) hc
  have ceq : C = U \ {x,y} := by
    ext z
    have cov := hV.cover
    simp only [veq,biUnion_insert,singleton_biUnion,id_eq] at cov
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · intro hz
      refine ⟨hS.bounded _ (hV.sides _ hC) hz,?_⟩
      rintro (rfl|rfl)
      · exact xc hz
      · exact yc hz
    · rintro ⟨hz,hxy⟩
      have hz' : z ∈ ({x} : Finset α) ∪ ({y} ∪ C) := cov.symm ▸ hz
      simp only [mem_union,mem_singleton] at hz'
      tauto
  refine ⟨ne,?_⟩
  have := hS.complement _ (hV.sides _ hC)
  have xs := hS.bounded _ (hV.sides _ hx) (mem_singleton_self x)
  have ys := hS.bounded _ (hV.sides _ hy) (mem_singleton_self y)
  have hpair : ({x,y} : Finset α) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact xs
    · exact ys
  rwa [ceq, Finset.sdiff_sdiff_eq_self hpair] at this

theorem no_four_quadrants {U A B : Finset α}
    (h : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = U)
    {a b c d : α} (aU : a ∈ U) (bU : b ∈ U) (cU : c ∈ U) (dU : d ∈ U)
    (aA : a ∈ A) (bA : b ∈ A) (cA : c ∉ A) (dA : d ∉ A)
    (aB : a ∈ B) (bB : b ∉ B) (cB : c ∈ B) (dB : d ∉ B) : False := by
  rcases h with h|h|h|h
  · exact disjoint_left.mp h aA aB
  · exact bB (h bA)
  · exact cA (h cB)
  · have : d ∈ A ∪ B := h.symm ▸ dU
    exact (mem_union.mp this).elim dA dB

theorem displayed_not_separated {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {q : Quartet α} (hq : Displayed U S q)
    {x y : α} (hxy : Cherry S x y) : ¬Separated q x y := by
  obtain ⟨distinct,inU,A,hA,ha,hb,hc,hd⟩ := hq
  have comp := hS.compatible A hA {x,y} hxy.2
  intro sep
  rcases sep with ⟨h1,h2⟩|⟨h1,h2⟩
  all_goals rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
  all_goals
    rcases distinct with ⟨ab,ac,ad,bc,bd,cd⟩
    rcases inU with ⟨au,bu,cu,du⟩
    first
    | (apply no_four_quadrants comp au bu cu du ha hb hc hd <;>
        solve | simp_all [Finset.mem_insert, Finset.mem_singleton, eq_comm])
    | (apply no_four_quadrants comp au bu du cu ha hb hd hc <;>
        solve | simp_all [Finset.mem_insert, Finset.mem_singleton, eq_comm])
    | (apply no_four_quadrants comp bu au cu du hb ha hc hd <;>
        solve | simp_all [Finset.mem_insert, Finset.mem_singleton, eq_comm])
    | (apply no_four_quadrants comp bu au du cu hb ha hd hc <;>
        solve | simp_all [Finset.mem_insert, Finset.mem_singleton, eq_comm])

/-- The key graph criterion; its proof uses real three-branch vertices, not a
hypothesis that zero-good pairs happen to be cherries. -/
theorem zeroGood_iff_cherry {U : Finset α} {S : Finset (Finset α)} {Q : List (Quartet α)}
    (hS : BinarySystem U S) (hn : 4 ≤ U.card) (hQ : PathCover U S Q)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    ZeroGood Q x y ↔ Cherry S x y := by
  constructor
  · intro zero
    obtain ⟨V,hV,vx⟩ := leaf_tripod hS (by omega) hx
    obtain ⟨W,hW,wy⟩ := leaf_tripod hS (by omega) hy
    by_cases eq : V=W
    · exact common_tripod_cherry hS hV ne vx (eq.symm ▸ wy)
    · obtain ⟨q,hq,wit⟩ := hQ.paths V hV W hW eq
      exact (zero q hq (witness_separates hV hW vx wy wit)).elim
  · intro ch q hq
    exact displayed_not_separated hS (hQ.displayed q hq) ch

/-- A minimal nonsingleton side in a binary system is a pair. -/
theorem cherry_exists {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, Cherry S x y := by
  have Une : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := Une
  let P := S.filter fun A => 2 ≤ A.card
  have e : (U \ {x}) ∈ P := by
    refine mem_filter.mpr ⟨hS.complement _ (hS.singleton x hx),?_⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx),card_singleton]; omega
  obtain ⟨C,hC,minimal⟩ := exists_min_image P Finset.card ⟨_,e⟩
  obtain ⟨cS,c2⟩ := mem_filter.mp hC
  obtain ⟨A,aS,B,bS,disj,un⟩ := hS.binary C cS c2
  have ac : A.card < C.card := by
    have eq := card_union_of_disjoint disj
    rw [un] at eq
    have := (hS.nonempty B bS).card_pos; omega
  have bc : B.card < C.card := by
    have eq := card_union_of_disjoint disj
    rw [un] at eq
    have := (hS.nonempty A aS).card_pos; omega
  have a1 : A.card=1 := by
    have := (hS.nonempty A aS).card_pos
    by_contra h
    have aP : A ∈ P := mem_filter.mpr ⟨aS,by omega⟩
    have := minimal A aP; omega
  have b1 : B.card=1 := by
    have := (hS.nonempty B bS).card_pos
    by_contra h
    have bP : B ∈ P := mem_filter.mpr ⟨bS,by omega⟩
    have := minimal B bP; omega
  obtain ⟨a,rfl⟩ := card_eq_one.mp a1
  obtain ⟨b,rfl⟩ := card_eq_one.mp b1
  have ne : a≠b := by simpa using disj
  refine ⟨a,hS.bounded _ aS (mem_singleton_self a),b,
    hS.bounded _ bS (mem_singleton_self b),ne,?_⟩
  rw [← un] at cS
  simpa only [Finset.singleton_union] using cS

end EQSCherry
