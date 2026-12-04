module

public import OverlapHybrid.Profiles
import all OverlapHybrid.Defs

public noncomputable section
namespace OverlapHybrid
open scoped BigOperators

theorem pre_mem {A : Finset Arc} {a v : V} : a ∈ pre A v ↔ (a,v) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨u,w⟩,huv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp huv
    change w=v at hw
    subst w
    exact he
  · intro h
    exact Finset.mem_image.mpr ⟨(a,v),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem pre_mono {A B : Finset Arc} (h : A ⊆ B) (v : V) : pre A v ⊆ pre B v := by
  intro a ha
  exact pre_mem.mpr (h (pre_mem.mp ha))

theorem pre_card (A : Finset Arc) (v : V) :
    (pre A v).card = (A.filter fun e => e.2=v).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem sum_indegrees {G : Graph} {X : Finset ℕ} (h : net G X) :
    ∑ v ∈ G.vertices, (pre G.arcs v).card = G.arcs.card := by
  classical
  have hu : G.vertices.biUnion (fun v => G.arcs.filter fun e => e.2=v) = G.arcs := by
    ext e
    constructor
    · intro he
      obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hv).1
    · intro he
      exact Finset.mem_biUnion.mpr ⟨e.2,(h.1 e he).2,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  simp_rw [pre_card]
  conv_rhs => rw [← hu]
  apply Eq.symm
  apply Finset.card_biUnion
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e ha hb
  exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem root_indegree {G : Graph} {X : Finset ℕ} (h : net G X) :
    (pre G.arcs G.root).card = 0 := by
  have hr := h.2.2.2.1
  have hd := h.2.2.2.2.2 G.root hr
  by_cases hX : X.card=1
  · simp only [hX, ite_true] at hd
    exact congrArg Prod.fst hd.2.2
  · simp only [hX, ite_false] at hd
    exact congrArg Prod.fst hd.2

theorem nonroot_indegree {G : Graph} {X : Finset ℕ} (h : net G X)
    {v : V} (hv : v ∈ G.vertices) (hr : v ≠ G.root) :
    (pre G.arcs v).card=1 ∨ (pre G.arcs v).card=2 := by
  have hd := h.2.2.2.2.2 v hv
  by_cases hX : X.card=1
  · simp only [hX, ite_true] at hd
    exact False.elim (hr hd.1)
  · simp only [hX, ite_false, hr] at hd
    by_cases ht : v ∈ tips X
    · rw [ite_eq_left ht] at hd
      exact Or.inl (congrArg Prod.fst hd)
    · rw [ite_eq_right ht] at hd
      exact hd.imp (congrArg Prod.fst) (congrArg Prod.fst)

theorem indegree_indicator {G : Graph} {X : Finset ℕ} (h : net G X)
    {v : V} (hv : v ∈ G.vertices) :
    (pre G.arcs v).card = (if v=G.root then 0 else 1) +
      (if v ∈ reticulations G then 1 else 0) := by
  by_cases hr : v=G.root
  · subst v
    rw [root_indegree h]
    simp [reticulations,hv,root_indegree h]
  · rcases nonroot_indegree h hv hr with he | he <;> simp [reticulations, hv, hr, he]

theorem rank_eq_reticulations {G : Graph} {X : Finset ℕ} (h : net G X) :
    rank G = (reticulations G).card := by
  classical
  have hr := h.2.2.2.1
  have he := sum_indegrees h
  have hs : ∑ v ∈ G.vertices, (pre G.arcs v).card =
      ∑ v ∈ G.vertices, ((if v=G.root then 0 else 1) + (if v ∈ reticulations G then 1 else 0)) :=
    Finset.sum_congr rfl (fun _ hv => indegree_indicator h hv)
  have he0 : ∑ v ∈ G.vertices, (if v=G.root then 0 else 1 : ℕ) = G.vertices.card-1 := by
    rw [← Finset.sum_erase_add _ _ hr]
    rw [show (∑ v ∈ G.vertices.erase G.root, (if v=G.root then 0 else 1 : ℕ)) =
        ∑ _ ∈ G.vertices.erase G.root, (1 : ℕ) from
      Finset.sum_congr rfl (fun v hv => by simp [(Finset.mem_erase.mp hv).1])]
    simp [Finset.card_erase_of_mem hr]
  have he1 : ∑ v ∈ G.vertices, (if v ∈ reticulations G then 1 else 0 : ℕ) =
      (reticulations G).card := by
    have hfil : G.vertices.filter (· ∈ reticulations G) = reticulations G := by
      ext v
      simp [reticulations]
    rw [Finset.sum_boole,hfil]; rfl
  rw [hs,Finset.sum_add_distrib,he0,he1] at he
  have hpos : 0 < G.vertices.card := Finset.card_pos.mpr ⟨G.root,hr⟩
  unfold rank
  omega

theorem mem_allSwitchings (G : Graph) (A : Finset Arc) :
    A ∈ allSwitchings G ↔ switching G A := by
  simp only [allSwitchings,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

private theorem singleton_sub_pair {S T : Finset V} {a b : V}
    (hS : S.card=1) (hT : T.card=1) (hs : S ⊆ {a,b}) (ht : T ⊆ {a,b})
    (hm : a ∈ S ↔ a ∈ T) : S=T := by
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hS
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hT
  have hx := hs (Finset.mem_singleton_self x)
  have hy := ht (Finset.mem_singleton_self y)
  simp only [Finset.mem_singleton, Finset.mem_insert] at hx hy hm
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [eq_comm]

theorem switching_count {G : Graph} {X : Finset ℕ} (h : net G X) :
    (allSwitchings G).card ≤ 2^rank G := by
  classical
  have hp : ∀ v ∈ reticulations G, ∃ a b, a≠b ∧ pre G.arcs v={a,b} :=
    fun v hv => Finset.card_eq_two.mp (Finset.mem_filter.mp hv).2
  let parent : V → V := fun v => if hv : v ∈ reticulations G then (hp v hv).choose else G.root
  let code : Finset Arc → Finset V := fun A =>
    (reticulations G).filter fun v => (parent v,v) ∈ A
  have hinj : Set.InjOn code (allSwitchings G : Set (Finset Arc)) := by
    intro A hA B hB he
    have ha := (mem_allSwitchings G A).mp hA
    have hb := (mem_allSwitchings G B).mp hB
    have hsame {v : V} (hv : v ∈ G.vertices) : pre A v = pre B v := by
      by_cases hr : v=G.root
      · subst v
        have hz : pre G.arcs G.root=∅ := Finset.card_eq_zero.mp (root_indegree h)
        rw [show pre A G.root=∅ by exact Finset.subset_empty.mp (hz ▸ pre_mono ha.1 _)]
        exact (Finset.subset_empty.mp (hz ▸ pre_mono hb.1 _)).symm
      · have hA1 := ha.2 v hv hr
        have hB1 := hb.2 v hv hr
        have hAs := pre_mono ha.1 v
        have hBs := pre_mono hb.1 v
        rcases nonroot_indegree h hv hr with hn | hn
        · exact (Finset.eq_of_subset_of_card_le hAs (by rw [hn,hA1])).trans
            (Finset.eq_of_subset_of_card_le hBs (by rw [hn,hB1])).symm
        · have hv' : v ∈ reticulations G := Finset.mem_filter.mpr ⟨hv,hn⟩
          have hmem : parent v ∈ pre A v ↔ parent v ∈ pre B v := by
            have hx : v ∈ code A ↔ v ∈ code B := by rw [he]
            simpa [code,hv',pre_mem] using hx
          have hi := (hp v hv').choose_spec.choose_spec
          have hpv : parent v = (hp v hv').choose := by simp [parent,hv']
          simp only [hpv] at hmem
          rw [hi.2] at hAs hBs
          exact singleton_sub_pair hA1 hB1 hAs hBs hmem
    ext ⟨a,v⟩
    constructor
    · intro hh
      have hv := (h.1 _ (ha.1 hh)).2
      exact pre_mem.mp ((hsame hv) ▸ pre_mem.mpr hh)
    · intro hh
      have hv := (h.1 _ (hb.1 hh)).2
      exact pre_mem.mp ((hsame hv).symm ▸ pre_mem.mpr hh)
  have hs : (allSwitchings G).image code ⊆ (reticulations G).powerset := by
    intro S hS
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj,Finset.card_powerset,← rank_eq_reticulations h] at hh
  exact hh

theorem switching_reaches {G : Graph} {X : Finset ℕ} {A : Finset Arc}
    (h : net G X) (hs : switching G A) {v : V} (hv : v ∈ G.vertices) :
    reaches A G.root v := by
  obtain ⟨level, hag⟩ := h.2.2.2.2.1
  have climb (n : ℕ) : ∀ w ∈ G.vertices, level w = n → reaches A G.root w := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw hn
      by_cases hr : w = G.root
      · subst w
        exact Relation.ReflTransGen.refl
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hs.2 w hw hr]; decide :
            0 < (pre A w).card)
        have ha := pre_mem.mp hu
        have hg := hs.1 ha
        have hl : level u < n := hn ▸ hag (u, w) hg
        exact (ih (level u) hl u (h.1 (u, w) hg).1 rfl).tail ha
  exact climb (level v) v hv rfl


theorem restriction_cap {P : Profile} {k : ℕ} (_h : good P) (hf : Feasible P k) (Y : Finset ℕ) :
    (groupCodes P Y).card ≤ 2^k := by
  obtain ⟨G,hG,hk,hT⟩ := hf
  have hh : groupCodes P Y ⊆ (allSwitchings G).image (fun A => relTriples A Y) := by
    intro C hC
    obtain ⟨T,hT',hY,he⟩ := (mem_groupCodes P Y C).mp hC
    obtain ⟨A,hA,hs⟩ := hT T hT'
    exact Finset.mem_image.mpr ⟨A,(mem_allSwitchings G A).mpr hA,by simpa [hY,he] using hs⟩
  calc
    _ ≤ _ := Finset.card_le_card hh
    _ ≤ (allSwitchings G).card := Finset.card_image_le
    _ ≤ 2^rank G := switching_count hG
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk

theorem total_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    (uniqueCodes P).card ≤ (leafSets P).card * 2^k :=
  total_code_bound P _ (fun Y _ => restriction_cap h hf Y)

end OverlapHybrid
