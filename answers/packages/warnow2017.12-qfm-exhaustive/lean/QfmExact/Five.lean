module

public import QfmExact.Scoring
public import QfmExact.Recovery

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

private theorem gainPair (pos : PositiveMass t.taxa m)
    (le : ∀ V ∈ t.taxa.powersetCard 4,
      2 * unitScore t A V ≤ unitScore t C V + unitScore t D V)
    (lt : ∃ V ∈ t.taxa.powersetCard 4,
      2 * unitScore t A V < unitScore t C V + unitScore t D V) :
    (Input.ofTree t m).score A < (Input.ofTree t m).score C ∨
    (Input.ofTree t m).score A < (Input.ofTree t m).score D := by
  have p (V : Side) (hv : V ∈ t.taxa.powersetCard 4) : 0 < ((V.prod m : ℕ) : ℤ) := by
    exact_mod_cast Finset.prod_pos fun i hi => pos i ((mem_powersetCard.mp hv).1 hi)
  suffices 2 * (Input.ofTree t m).score A <
      (Input.ofTree t m).score C + (Input.ofTree t m).score D by omega
  rw [score_sum,score_sum,score_sum,mul_sum,← sum_add_distrib]
  refine sum_lt_sum ?_ ?_
  · intro V hv
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (le _ hv) (p _ hv).le
  obtain ⟨V,hv,k⟩ := lt
  refine ⟨V,hv,?_⟩
  rw [mul_left_comm,← mul_add]
  exact mul_lt_mul_of_pos_left k (p _ hv)

private theorem hitCherry (sz : t.taxa.card = 5) (_sub : A ⊆ t.taxa)
    (non : A ∉ t.splits) (hw : W ∈ t.taxa.powersetCard 4)
    (hit : A ∈ (treeQuartet t W).pairs) :
    W \ A ∈ t.splits ∧ W \ A ⊆ t.taxa \ A ∧ (W \ A).card = 2 := by
  obtain ⟨ws,w4⟩ := mem_powersetCard.mp hw
  obtain ⟨⟨K,hk,eq⟩,as⟩ := (treePair _ _ _).mp hit
  have sa : A ⊆ K := eq ▸ inter_subset_left
  have wa : A ⊆ W := eq ▸ inter_subset_right
  have h : ¬ K ⊆ A := fun e => non ((Subset.antisymm e sa) ▸ hk)
  obtain ⟨u,hu,nu⟩ := not_subset.mp h
  have outside : u ∈ t.taxa \ W := mem_sdiff.mpr
    ⟨side_sub hk hu,fun k => nu (eq ▸ mem_inter.mpr ⟨hu,k⟩)⟩
  have le : (t.taxa \ W).card ≤ 1 := by rw [card_sdiff_of_subset ws]; omega
  have e : W \ A = t.taxa \ K := by
    ext i
    rw [mem_sdiff,mem_sdiff]
    constructor
    · exact fun k => ⟨ws k.1,fun l => k.2 (eq ▸ mem_inter.mpr ⟨l,k.1⟩)⟩
    · rintro ⟨ix,ik⟩
      refine ⟨?_,fun l => ik (sa l)⟩
      by_contra iw
      exact ik ((card_le_one.mp le _ outside _ (mem_sdiff.mpr ⟨ix,iw⟩)) ▸ hu)
  exact ⟨e.symm ▸ Tree.reverse hk,sdiff_subset_sdiff ws Subset.rfl,
    by rw [card_sdiff_of_subset wa,w4,as]⟩

private theorem uniqueCherry (sz : (t.taxa \ A).card = 3)
    (hc : C ∈ t.splits) (hd : D ∈ t.splits) (c : C ⊆ t.taxa \ A)
    (d : D ⊆ t.taxa \ A) (kc : C.card = 2) (kd : D.card = 2)
    (ne : A.Nonempty) (sub : A ⊆ t.taxa) : C = D := by
  rcases Tree.compat hc hd with k|k|k|k
  · exact eq_of_subset_of_card_le k (by omega)
  · exact (eq_of_subset_of_card_le k (by omega)).symm
  · have dis : Disjoint C D := disjoint_left.mpr (fun _ h => (mem_sdiff.mp (k h)).2)
    have := card_le_card (union_subset c d)
    rw [card_union_of_disjoint dis] at this
    omega
  obtain ⟨i,hi⟩ := ne
  have nc : i ∉ C := fun e => (mem_sdiff.mp (c e)).2 hi
  have nd : i ∉ D := fun e => (mem_sdiff.mp (d e)).2 hi
  exact False.elim (nc (k (mem_sdiff.mpr ⟨sub hi,nd⟩)))

private theorem witnessed (sz : t.taxa.card = 5) (sub : A ⊆ t.taxa)
    (two : A.card = 2) (non : A ∉ t.splits) (pos : PositiveMass t.taxa m)
    (hc : C ∈ t.splits) (c : C ⊆ t.taxa \ A) (kc : C.card = 2) :
    (Input.ofTree t m).score A < (Input.ofTree t m).score C := by
  have sz' : (t.taxa \ A).card = 3 := by rw [card_sdiff_of_subset sub,sz,two]
  have ne : A.Nonempty := card_pos.mp (by omega)
  have h : (Input.ofTree t m).score A < (Input.ofTree t m).score C ∨
           (Input.ofTree t m).score A < (Input.ofTree t m).score C := by
    apply gainPair pos
    · intro V hv
      by_cases av : A ⊆ V
      · by_cases hit : A ∈ (treeQuartet t V).pairs
        · obtain ⟨he,hs,hk⟩ := hitCherry sz sub non hv hit
          have eq := uniqueCherry sz' hc he c hs kc hk ne sub
          have cv : C ⊆ V := by rw [eq]; exact sdiff_subset
          have val := (edge_unit hc V).2 (by rwa [inter_eq_left.mpr cv])
          rw [val]
          simp [unitScore,inter_eq_left.mpr av,hit]
        · have val : unitScore t A V = -1 := by simp [unitScore,inter_eq_left.mpr av,hit,two]
          linarith [(edge_unit hc V).1]
      · rw [score_miss t two av]
        linarith [(edge_unit hc V).1]
    obtain ⟨i,hi⟩ := ne
    have cv : C ⊆ t.taxa.erase i := fun _ k =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp (c k)).2 (e.symm ▸ hi),side_sub hc k⟩
    refine ⟨_,mem_powersetCard.mpr ⟨erase_subset i _,by rw [card_erase_of_mem (sub hi),sz]⟩,?_⟩
    rw [score_miss t two (fun s => notMem_erase _ _ (s hi)),
      (edge_unit hc _).2 (by rwa [inter_eq_left.mpr cv])]
    norm_num
  exact h.elim id id

private theorem chooseHit (sz : t.taxa.card = 5) (sub : A ⊆ t.taxa)
    (two : A.card = 2) {i : ℕ} (hi : i ∈ A) :
    ∃ C ⊆ t.taxa \ A, C.card = 2 ∧ unitScore t C (t.taxa.erase i) = 1 := by
  have k : (t.taxa.erase i).card = 4 := by rw [card_erase_of_mem (sub hi),sz]
  obtain ⟨j,hj⟩ := (card_eq_one.mp (show (A.erase i).card = 1 by
    rw [card_erase_of_mem hi,two]))
  obtain ⟨C,hc,nc,s,c⟩ := supported_pair (erase_subset i _) k j
  have cs : C ⊆ t.taxa \ A := by
    intro v hv
    obtain ⟨vi,vx⟩ := mem_erase.mp (s hv)
    refine mem_sdiff.mpr ⟨vx,?_⟩
    intro a
    have e : v = j := mem_singleton.mp (hj ▸ mem_erase.mpr ⟨vi,a⟩)
    exact nc (e ▸ hv)
  exact ⟨C,cs,c,by simp [unitScore,inter_eq_left.mpr s,hc]⟩

theorem five_pair (t : Tree) (m : ℕ → ℕ) (sz : t.taxa.card = 5)
    (pos : PositiveMass t.taxa m) (A : Side) (sub : A ⊆ t.taxa)
    (two : A.card = 2) (non : A ∉ t.splits) :
    ∃ C ⊆ t.taxa \ A, C.card = 2 ∧
       (Input.ofTree t m).score A < (Input.ofTree t m).score C := by
  by_cases good : ∃ C ∈ t.splits, C ⊆ t.taxa \ A ∧ C.card = 2
  · obtain ⟨C,hc,cs,ck⟩ := good
    exact ⟨C,cs,ck,witnessed sz sub two non pos hc cs ck⟩
  have lose (V : Side) (hv : V ∈ t.taxa.powersetCard 4) (av : A ⊆ V) :
      unitScore t A V = -1 := by
    have miss : A ∉ (treeQuartet t V).pairs := by
      intro hit
      obtain ⟨h,k,j⟩ := hitCherry sz sub non hv hit
      exact good ⟨_,h,k,j⟩
    simp [unitScore,inter_eq_left.mpr av,miss,two]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.erase i).card = 1 by rw [card_erase_of_mem hi,two])
  have ja := (mem_erase.mp (hj.symm ▸ mem_singleton_self j : j ∈ A.erase i)).2
  obtain ⟨C,cs,ck,ec⟩ := chooseHit sz sub two hi
  obtain ⟨D,ds,dk,ed⟩ := chooseHit sz sub two ja
  have h : (Input.ofTree t m).score A < (Input.ofTree t m).score C ∨
      (Input.ofTree t m).score A < (Input.ofTree t m).score D := by
    apply gainPair pos
    · intro V hv
      by_cases av : A ⊆ V
      · rw [lose V hv av]
        linarith [unit_ge t C V,unit_ge t D V]
      rw [score_miss t two av]
      obtain ⟨x,hx,hn⟩ := not_subset.mp av
      obtain ⟨s,c⟩ := mem_powersetCard.mp hv
      have e : V = t.taxa.erase x := eq_of_subset_of_card_le
        (fun _ h => mem_erase.mpr ⟨fun z => hn (z ▸ h),s h⟩)
        (by rw [card_erase_of_mem (sub hx),sz,c])
      rw [e]
      by_cases xi : x = i
      · subst x
        linarith [unit_ge t D (t.taxa.erase i)]
      have xj : x = j := mem_singleton.mp (hj ▸ mem_erase.mpr ⟨xi,hx⟩)
      subst x
      linarith [unit_ge t C (t.taxa.erase j)]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨xt,xa⟩ := mem_sdiff.mp (cs hx)
    have av : A ⊆ t.taxa.erase x := fun _ h =>
      mem_erase.mpr ⟨fun z => xa (z ▸ h),sub h⟩
    have mem : t.taxa.erase x ∈ t.taxa.powersetCard 4 := mem_powersetCard.mpr
      ⟨erase_subset _ _,by rw [card_erase_of_mem xt,sz]⟩
    refine ⟨_,mem,?_⟩
    rw [lose _ mem av,score_miss t ck (fun s => notMem_erase _ _ (s hx))]
    linarith [unit_ge t D (t.taxa.erase x)]
  rcases h with h|h
  · exact ⟨C,cs,ck,h⟩
  · exact ⟨D,ds,dk,h⟩

private theorem five_flip (sz : t.taxa.card = 5) (pos : PositiveMass t.taxa m)
    (sub : A ⊆ t.taxa) (two : A.card = 2) (non : A ∉ t.splits) :
    ∃ x ∈ t.taxa \ A, Feasible (Input.ofTree t m) (insert x A) ∧
      (Input.ofTree t m).score A < (Input.ofTree t m).score (insert x A) := by
  obtain ⟨C,cs,ck,lt⟩ := five_pair t m sz pos A sub two non
  have k := card_sdiff_of_subset sub
  obtain ⟨x,hx⟩ := card_eq_one.mp (show ((t.taxa \ A) \ C).card = 1 by
    rw [card_sdiff_of_subset cs,k,sz,two,ck])
  have xh := mem_sdiff.mp (hx.symm ▸ mem_singleton_self x : x ∈ (t.taxa \ A) \ C)
  have e : t.taxa \ C = insert x A := by
    ext y
    have h : y ∈ ((t.taxa \ A) \ C) ↔ y = x := by rw [hx,mem_singleton]
    have s : y ∈ C → y ∈ t.taxa \ A := fun z => cs z
    have u : y ∈ A → y ∈ t.taxa := fun z => sub z
    simp only [mem_sdiff,mem_insert] at h s ⊢
    grind
  have kc := Subset.trans cs (sdiff_subset : t.taxa \ A ⊆ t.taxa)
  refine ⟨x,xh.1,?_,?_⟩
  · rw [← e]
    refine ⟨sdiff_subset,?_,?_⟩
    · rw [card_sdiff_of_subset kc,sz,ck]; decide
    change 2 ≤ (t.taxa \ (t.taxa \ C)).card
    rw [Finset.sdiff_sdiff_eq_self kc,ck]
  rw [← e,score_reverse]
  exact lt

theorem five_gain (tree : Tree) (mass : ℕ → ℕ) (size : tree.taxa.card = 5)
    (positive : PositiveMass tree.taxa mass) (start : Side)
    (feasible : Feasible (Input.ofTree tree mass) start) (nonedge : start ∉ tree.splits) :
    ∃ x, Eligible (Input.ofTree tree mass) start ∅ x ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score (flip start x) := by
  have sub : start ⊆ tree.taxa := feasible.1
  by_cases k : start.card = 2
  · obtain ⟨x,hx,f,lt⟩ := five_flip size positive sub k nonedge
    refine ⟨x,⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,by simp⟩,?_⟩,?_⟩ <;>
      simpa [flip,(mem_sdiff.mp hx).2] using ‹_›
  have ac := feasible.2.1
  have c : 2 ≤ (tree.taxa \ start).card := feasible.2.2
  have b : (tree.taxa \ start).card = 2 := by
    have h := card_sdiff_add_card_eq_card sub
    omega
  have e := Finset.sdiff_sdiff_eq_self sub
  have non : tree.taxa \ start ∉ tree.splits := fun h => nonedge (e ▸ Tree.reverse h)
  obtain ⟨x,hx,f,lt⟩ := five_flip size positive sdiff_subset b non
  rw [e] at hx
  have h : tree.taxa \ insert x (tree.taxa \ start) = start.erase x := by
    ext y
    have sy : y ∈ start → y ∈ tree.taxa := fun p => sub p
    simp
    grind
  have asub : insert x (tree.taxa \ start) ⊆ tree.taxa := f.1
  refine ⟨x,⟨mem_sdiff.mpr ⟨sub hx,by simp⟩,?_⟩,?_⟩
  · simp only [flip,hx,ite_true,← h]
    refine ⟨sdiff_subset,f.2.2,?_⟩
    change 2 ≤ (tree.taxa \ (tree.taxa \ insert x (tree.taxa \ start))).card
    rw [Finset.sdiff_sdiff_eq_self asub]
    exact f.2.1
  simp only [flip,hx,ite_true,← h,score_reverse]
  rwa [score_reverse] at lt

theorem five_screen (tree : Tree) (mass : ℕ → ℕ) (size : tree.taxa.card = 5)
    (positive : PositiveMass tree.taxa mass) : Checked tree mass := by
  intro A f ne
  obtain ⟨x,e,inc⟩ := five_gain tree mass size positive A f ne
  rw [size, Screen]
  refine ⟨⟨x,e⟩,?_⟩
  intro y b
  left
  rcases b.2 x e with h|h
  · exact inc.trans h
  exact inc.trans_eq h.1

theorem five_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (small : tree.taxa.card ≤ 5) (positive : PositiveMass tree.taxa mass) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  apply local_recovery tree mass binary positive
  intro u m p _ le ge
  exact five_screen u m (by omega) p

end QfmExact
