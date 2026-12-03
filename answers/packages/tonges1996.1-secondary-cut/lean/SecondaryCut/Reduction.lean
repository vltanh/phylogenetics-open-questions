module
public import SecondaryCut.Edits
public section
noncomputable section
namespace SecondaryCut
open Letter

private theorem canonical_adj (G : Graph n) (hg : canonical G) (u v : V n) (huv : u < v) :
    adj G u v = true ↔ (u,v) ∈ G := by
  have rev : (v,u) ∉ G := fun h => (not_lt_of_ge huv.le) (hg _ h)
  simp [adj,rev]

theorem four_color (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    ∃ colors : V n → Fin 4, proper G colors := by
  classical
  have grow (S : Finset (V n)) :
      ∃ color : V n → Fin 4, ∀ e ∈ G, e.1 ∈ S → e.2 ∈ S → color e.1 ≠ color e.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert v S hv ih =>
      obtain ⟨c,properS⟩ := ih
      let used := (neighbors G v).image c
      have hu : used.card ≤ 3 := Finset.card_image_le.trans (hd v)
      have ht : ∃ u : Fin 4, u ∉ used := by
        by_contra! h
        have card : 4 ≤ used.card := by
          simpa using Finset.card_le_card (show Finset.univ ⊆ used from fun u _ => h u)
        omega
      obtain ⟨t,ht⟩ := ht
      let c' := Function.update c v t
      have avoid (w : V n) (hyw : adj G v w = true) : t ≠ c w :=
        fun he => ht (he ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ w,hyw⟩))
      refine ⟨c', fun e he h1 h2 => ?_⟩
      have ne : e.1 ≠ e.2 := (hg e he).ne
      rcases Finset.mem_insert.mp h1 with hv1 | h1
      · have n2 : e.2 ≠ v := hv1 ▸ ne.symm
        have hAdj : adj G v e.2 = true := by
          rw [← hv1]
          simp [adj,he]
        simpa [c',hv1,n2] using avoid e.2 hAdj
      · rcases Finset.mem_insert.mp h2 with hv2 | h2
        · have n1 : e.1 ≠ v := hv2 ▸ ne
          have hAdj : adj G v e.1 = true := by
            rw [← hv2]
            simp [adj,he]
          simpa [c',hv2,n1] using (avoid e.1 hAdj).symm
        · have n1 : e.1 ≠ v := fun h => hv (h ▸ h1)
          have n2 : e.2 ≠ v := fun h => hv (h ▸ h2)
          simpa [c',n1,n2] using properS e he h1 h2
  obtain ⟨c, hc⟩ := grow Finset.univ
  exact ⟨c,fun e he => hc e he (Finset.mem_univ _) (Finset.mem_univ _)⟩

theorem word_realizations (G : Graph n) (color : V n → Fin 4) (hg : canonical G)
    (hc : proper G color) (c : V n → CutPos) :
    weightedCost G color c = tableCost G c ∧ uniformCost G c = tableCost G c := by
  constructor
  · unfold weightedCost wordCost tableCost
    simp_rw [anchor_values]
    congr 1
    exact Finset.sum_congr rfl fun e he => edge_values _ _ _ (hc e he) rfl _ _
  · unfold uniformCost wordCost tableCost
    simp only [id_eq]
    simp_rw [anchor_values]
    congr 1
    have sub : G ⊆ pairs n := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg e he⟩
    rw [← Finset.sum_subset sub (f := fun e =>
      secondary (metric (adj G)) (regular e.1) (regular e.2) (c e.1).val (c e.2).val)]
    · refine Finset.sum_congr rfl fun e he => ?_
      exact edge_values _ _ _ (hg e he).ne ((canonical_adj G hg _ _ (hg e he)).mpr he) _ _
    · intro e he hn
      have lt := (Finset.mem_filter.mp he).2
      have hef : adj G e.1 e.2 = false := by
        cases h : adj G e.1 e.2
        · rfl
        · exact (hn ((canonical_adj G hg _ _ lt).mp h)).elim
      exact nonedge_zero _ _ _ lt.ne hef _ _

theorem complementary (j : CutPos) : edgeTable 1 j + edgeTable 2 j = 1 := by
  fin_cases j <;> decide

private theorem edgeTable_symm (i j : CutPos) : edgeTable i j = edgeTable j i := by
  fin_cases i <;> fin_cases j <;> decide

private def touching (G : Graph n) (v : V n) : Graph n :=
  G.filter (fun e => e.1=v ∨ e.2=v)

private def outside (G : Graph n) (v : V n) : Graph n :=
  G.filter (fun e => ¬(e.1=v ∨ e.2=v))

private def otherEndpoint (v : V n) (e : V n × V n) : V n :=
  if e.1=v then e.2 else e.1

private theorem touching_image (G : Graph n) (v : V n) (hg : canonical G) :
    (touching G v).image (otherEndpoint v) = neighbors G v := by
  ext u
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨heG,he⟩ : e ∈ G ∧ (e.1=v ∨ e.2=v) := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases he with h | h
    · change adj G v (otherEndpoint v e) = true
      unfold otherEndpoint
      rw [ite_eq_left h, ← h]
      exact decide_eq_true (Or.inl (show (e.1,e.2) ∈ G from heG))
    · have neq : e.1 ≠ v := fun eq => (hg e heG).ne (eq.trans h.symm)
      change adj G v (otherEndpoint v e) = true
      unfold otherEndpoint
      rw [ite_eq_right neq, ← h]
      exact decide_eq_true (Or.inr (show (e.1,e.2) ∈ G from heG))
  · intro h
    have hn : adj G v u = true := (Finset.mem_filter.mp h).2
    change decide ((v,u) ∈ G ∨ (u,v) ∈ G) = true at hn
    rcases of_decide_eq_true hn with h | h
    · exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩,by simp [otherEndpoint]⟩
    · have ne := (hg (u,v) h).ne
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,Or.inr rfl⟩,by simp [otherEndpoint,ne]⟩

private theorem touching_injective (G : Graph n) (v : V n) (hg : canonical G) :
    Set.InjOn (otherEndpoint v) (touching G v : Set (V n × V n)) := by
  intro p hp q hq he
  obtain ⟨hp, hvp⟩ : p ∈ G ∧ (p.1=v ∨ p.2=v) := Finset.mem_filter.mp hp
  obtain ⟨hq, hvq⟩ : q ∈ G ∧ (q.1=v ∨ q.2=v) := Finset.mem_filter.mp hq
  have hp' := hg _ hp
  have hq' := hg _ hq
  rcases hvp with hpv | hpv <;> rcases hvq with hqv | hqv
  · exact Prod.ext (hpv.trans hqv.symm) (by simpa [otherEndpoint,hpv,hqv] using he)
  · have hne : q.1 ≠ v := fun h => hq'.ne (h.trans hqv.symm)
    have heq : p.2 = q.1 := by simpa [otherEndpoint,hpv,hne] using he
    rw [hpv,heq] at hp'
    rw [hqv] at hq'
    exact (lt_asymm hq' hp').elim
  · have hne : p.1 ≠ v := fun h => hp'.ne (h.trans hpv.symm)
    have heq : p.1 = q.2 := by simpa [otherEndpoint,hqv,hne] using he
    rw [hpv] at hp'
    rw [hqv, ← heq] at hq'
    exact (lt_asymm hq' hp').elim
  · have np : p.1 ≠ v := fun h => hp'.ne (h.trans hpv.symm)
    have nq : q.1 ≠ v := fun h => hq'.ne (h.trans hqv.symm)
    exact Prod.ext (by simpa [otherEndpoint,np,nq] using he) (hpv.trans hqv.symm)

private theorem edgeCost_split (G : Graph n) (hg : canonical G) (v : V n) (c : V n → CutPos) :
    (∑ p ∈ G, edgeTable (c p.1) (c p.2)) =
      (∑ p ∈ outside G v, edgeTable (c p.1) (c p.2)) + incident G c v (c v) := by
  unfold incident
  rw [← touching_image G v hg, Finset.sum_image (touching_injective G v hg), add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not G (fun p => p.1=v ∨ p.2=v)
    (fun e => edgeTable (c e.1) (c e.2))]
  apply congrArg₂ (·+·) _ rfl
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨heG,he⟩ : e ∈ G ∧ (e.1=v ∨ e.2=v) := Finset.mem_filter.mp he
  rcases he with h | h
  · simp [otherEndpoint,h]
  · have hn : e.1 ≠ v := fun eq => (hg e heG).ne (eq.trans h.symm)
    simp [otherEndpoint,hn,h,edgeTable_symm]

private theorem incident_le_one (G : Graph n) (hd : subcubic G) (c : V n → CutPos) (v : V n) :
    min (incident G c v 1) (incident G c v 2) ≤ 1 := by
  have he : incident G c v 1 + incident G c v 2 = (neighbors G v).card := by
    unfold incident
    simp_rw [← Finset.sum_add_distrib, complementary]
    exact (Finset.card_eq_sum_ones _).symm
  have degree := hd v
  have left := min_le_left (incident G c v 1) (incident G c v 2)
  have right := min_le_right (incident G c v 1) (incident G c v 2)
  omega

theorem repair_step (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (c : V n → CutPos) (v : V n) :
    tableCost G (repairAt G v c) ≤ tableCost G c := by
  classical
  by_cases hAlready : c v=1 ∨ c v=2
  · simp [repairAt,hAlready]
  let i : CutPos := if incident G c v 1 ≤ incident G c v 2 then 1 else 2
  let c' := Function.update c v i
  have same (u : V n) (hu : u ≠ v) : c' u = c u := Function.update_of_ne hu _ _
  have guardOld : guard (c v) = 1 := by
    generalize h : c v = a at *
    fin_cases a <;> simp [guard] at *
  have guardNew : guard i = 0 := by
    unfold i
    split <;> decide
  have exactIncident : incident G c v i = min (incident G c v 1) (incident G c v 2) := by
    unfold i
    split
    next h => rw [Nat.min_eq_left h]
    next h => rw [Nat.min_eq_right (le_of_not_ge h)]
  have least : incident G c v i ≤ 1 := by
    rw [exactIncident]
    exact incident_le_one G hd c v
  have noSelf (u : V n) (hu : u ∈ neighbors G v) : u ≠ v := by
    intro he
    have hself : adj G v v = true := he ▸ (Finset.mem_filter.mp hu).2
    have : (v,v) ∈ G := by simpa [adj] using hself
    exact (lt_irrefl v) (hg _ this)
  have newInc : incident G c' v (c' v) = incident G c v i := by
    unfold incident
    have see : c' v = i := Function.update_self _ _ _
    exact Finset.sum_congr rfl fun u hu => by rw [see,same u (noSelf u hu)]
  have newOut : (∑ p ∈ outside G v, edgeTable (c' p.1) (c' p.2)) =
      ∑ p ∈ outside G v, edgeTable (c p.1) (c p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : ¬(p.1=v ∨ p.2=v) := (Finset.mem_filter.mp hp).2
    rw [same p.1 (fun h => hp' (Or.inl h)),same p.2 (fun h => hp' (Or.inr h))]
  have newGuards : (∑ u, guard (c' u)) + 1 = ∑ u, guard (c u) := by
    have hsub : (∑ u ∈ Finset.univ.erase v, guard (c' u)) =
        ∑ u ∈ Finset.univ.erase v, guard (c u) := Finset.sum_congr rfl fun u hu => by
          rw [same u (Finset.ne_of_mem_erase hu)]
    have old := Finset.sum_erase_add Finset.univ (fun u => guard (c u)) (Finset.mem_univ v)
    have fresh := Finset.sum_erase_add Finset.univ (fun u => guard (c' u)) (Finset.mem_univ v)
    have q : c' v = i := Function.update_self _ _ _
    rw [hsub,q,guardNew] at fresh
    rw [guardOld] at old
    omega
  have full : repairAt G v c = c' := by simp [repairAt,hAlready,c',i]
  rw [full]
  unfold tableCost
  rw [edgeCost_split G hg v c', edgeCost_split G hg v c, newInc,newOut]
  omega

private def isInternal (i : CutPos) := i=1 ∨ i=2

private theorem repair_internal (G : Graph n) (c : V n → CutPos) (v : V n) :
    isInternal (repairAt G v c v) := by
  unfold repairAt
  split
  · assumption
  · simp [Function.update_self]
    unfold isInternal
    split <;> simp

private theorem repair_preserves (G : Graph n) (c : V n → CutPos) (v u : V n)
    (h : isInternal (c u)) : isInternal (repairAt G v c u) := by
  by_cases hEq : u=v
  · rw [hEq]
    exact repair_internal G c v
  · unfold repairAt
    split
    · exact h
    · simpa [Function.update_of_ne hEq] using h

theorem repaired (G : Graph n) (hg : canonical G) (hd : subcubic G) (c : V n → CutPos) :
    repair G c = encode (decode G c) ∧ tableCost G (repair G c) ≤ tableCost G c := by
  have loop (L : List (V n)) (z : V n → CutPos) :
      (∀ v, v ∈ L ∨ isInternal (z v) →
        isInternal ((L.foldl (fun curr u => repairAt G u curr) z) v)) ∧
      tableCost G (L.foldl (fun curr u => repairAt G u curr) z) ≤ tableCost G z := by
    induction L generalizing z with
    | nil => simp
    | cons u L ih =>
      rw [List.foldl_cons]
      have next := ih (repairAt G u z)
      refine ⟨fun v hv => ?_,next.2.trans (repair_step G hg hd z u)⟩
      rcases hv with hv | hv
      · rcases List.mem_cons.mp hv with eq | hv
        · exact next.1 v (Or.inr (eq ▸ repair_internal G z u))
        · exact next.1 v (Or.inl hv)
      · exact next.1 v (Or.inr (repair_preserves G z u v hv))
  obtain ⟨hv,hle⟩ := loop (List.finRange n) c
  refine ⟨?_,hle⟩
  funext v
  have good : isInternal (repair G c v) := hv v (Or.inl (by simp))
  rcases good with h | h <;> simp [encode,decode,h]

private theorem cutSize_sum (G : Graph n) (b : V n → Bool) :
    cutSize G b = ∑ e ∈ G, if b e.1 ≠ b e.2 then 1 else 0 := by
  unfold cutSize
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem internal_value (G : Graph n) (b : V n → Bool) :
    tableCost G (encode b) + cutSize G b = G.card := by
  unfold tableCost
  have guardGone (v : V n) : guard (encode b v) = 0 := by
    unfold encode
    split <;> decide
  simp only [guardGone,Finset.sum_const_zero,zero_add,cutSize_sum,← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : b e.1 <;> cases k : b e.2 <;> simp [encode,h,k,edgeTable]

theorem optimum (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    minCost (tableCost G) + maxCut G = G.card := by
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (cutSize G)
  have maxEq : maxCut G = cutSize G b := hb
  have hle : minCost (tableCost G) ≤ tableCost G (encode b) :=
    Finset.inf'_le _ (Finset.mem_univ _)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (tableCost G)
  have minEq : minCost (tableCost G) = tableCost G c := hc
  obtain ⟨hr,hrle⟩ := repaired G hg hd c
  have hmax : cutSize G (decode G c) ≤ maxCut G := Finset.le_sup (Finset.mem_univ _)
  rw [hr] at hrle
  have encoded := internal_value G b
  have decoded := internal_value G (decode G c)
  omega

private def colorShore (k : Fin 4) (c : Fin 4) : Bool := decide (c=0 ∨ c=k)

private theorem color_cut_count (u v : Fin 4) (hne : u ≠ v) :
    (if colorShore 1 u ≠ colorShore 1 v then 1 else 0 : Nat) +
    (if colorShore 2 u ≠ colorShore 2 v then 1 else 0 : Nat) +
    (if colorShore 3 u ≠ colorShore 3 v then 1 else 0 : Nat) = 2 := by
  fin_cases u <;> fin_cases v <;> simp_all [colorShore]

private theorem half_cut (G : Graph n) (color : V n → Fin 4) (hc : proper G color) :
    G.card ≤ 2 * maxCut G := by
  have he : cutSize G (colorShore 1 ∘ color) + cutSize G (colorShore 2 ∘ color) +
      cutSize G (colorShore 3 ∘ color) = 2*G.card := by
    simp_rw [cutSize_sum, ← Finset.sum_add_distrib, Function.comp_apply]
    have raw : (∑ e ∈ G,
        ((if colorShore 1 (color e.1) ≠ colorShore 1 (color e.2) then 1 else 0 : Nat) +
        (if colorShore 2 (color e.1) ≠ colorShore 2 (color e.2) then 1 else 0 : Nat) +
        (if colorShore 3 (color e.1) ≠ colorShore 3 (color e.2) then 1 else 0 : Nat))) =
          ∑ _ ∈ G, (2:Nat) := by
      exact Finset.sum_congr rfl fun e he => color_cut_count _ _ (hc e he)
    rw [raw, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have h (k : Fin 4) : cutSize G (colorShore k ∘ color) ≤ maxCut G :=
    Finset.le_sup (Finset.mem_univ _)
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  omega

theorem l_reduction (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (color : V n → Fin 4) (hc : proper G color) (c : V n → CutPos) :
    let M := maxCut G
    let k := cutSize G (decode G c)
    minCost (weightedCost G color) ≤ M ∧ minCost (uniformCost G) ≤ M ∧
      M-k ≤ weightedCost G color c - minCost (weightedCost G color) ∧
      M-k ≤ uniformCost G c - minCost (uniformCost G) := by
  have he : weightedCost G color = tableCost G :=
    funext (fun z => (word_realizations G color hg hc z).1)
  have hu : uniformCost G = tableCost G :=
    funext (fun z => (word_realizations G color hg hc z).2)
  obtain ⟨hr,hl⟩ := repaired G hg hd c
  have hi := internal_value G (decode G c)
  have ho := optimum G hg hd
  have half := half_cut G color hc
  dsimp
  rw [he,hu]
  rw [hr] at hl
  omega

end SecondaryCut
