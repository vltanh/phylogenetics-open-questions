module

public import BlobQueries.Consensus
public import BlobQueries.SchedulerDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}

theorem Fan.other (pf : Fan F Y P) (i j : Finset α) :
    ∃ k ∈ P, k ≠ i ∧ k ≠ j := by
  have h : (P \ {i,j}).Nonempty := by
    rw [sdiff_nonempty]
    intro h
    have hc := (card_le_card h).trans card_le_two
    exact (Nat.not_le_of_lt pf.size) hc
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simpa using hk⟩

variable [Policy α]

theorem Fan.chosen (pf : Fan F Y P) (hi : i ∈ P) (r : α) : rep r i ∈ i :=
  Policy.chosen _ _ (pf.cut hi).pos

theorem Fan.inside (pf : Fan F Y P) (hi : i ∈ P) (r : α) : rep r i ∈ Y :=
  (pf.cut hi).sub (pf.chosen hi r)

theorem Fan.outside (pf : Fan F Y P) (hi : i ∈ P) (hj : j ∈ P) (hn : i ≠ j)
    (r : α) : rep r i ∉ j := fun h => hn (pf.unique hi hj (pf.chosen hi r) h)

theorem Fan.different (pf : Fan F Y P) (hi : i ∈ P) (hj : j ∈ P) (hn : i ≠ j)
    (r : α) : rep r i ≠ rep r j :=
  fun h => pf.outside hi hj hn r (h.symm ▸ pf.chosen hj r)

theorem Fan.valid (pf : Fan F Y P) (hx : x ∉ Y) (r : α)
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (askAt x r i j k).Valid := by
  simp [askAt, QuartetRequest.Valid, show x ≠ rep r i from fun e => hx (e.symm ▸ pf.inside hi r),
    show x ≠ rep r j from fun e => hx (e.symm ▸ pf.inside hj r),
    show x ≠ rep r k from fun e => hx (e.symm ▸ pf.inside hk r),
    pf.different hi hj hij r, pf.different hi hk hik r, pf.different hj hk hjk r]

theorem Fan.points (pf : Fan F Y P) (hx : x ∉ Y) (r : α)
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hij : i ≠ j) (hik : i ≠ k)
    (hw : enlarged F Y x i) : Quartet F x (rep r i) (rep r j) (rep r k) := by
  have out {b} (hb : b ∈ P) (hn : i ≠ b) : rep r b ∈ insert x Y \ insert x i :=
    mem_sdiff.mpr ⟨mem_insert_of_mem (pf.inside hb r), fun h => by
      rcases mem_insert.mp h with e | h
      · exact hx (e ▸ pf.inside hb r)
      · exact pf.outside hb hi hn.symm r h⟩
  exact Cut.quartet hw (mem_insert_self _ _) (mem_insert_of_mem (pf.chosen hi r))
    (out hj hij) (out hk hik)

theorem Fan.spread (pf : Fan F Y P) (hi : i ∈ P) (r : α) (h : H)
    {S : Finset α} (hs : S ∈ (F h).sides) (hiS : i ⊆ S)
    (hn : ∀ b ∈ P, b ≠ i → rep r b ∉ S) :
    ∀ z ∈ Y, z ∈ S ↔ z ∈ i := by
  intro z hz
  refine ⟨fun hzS => ?_, fun hzi => hiS hzi⟩
  obtain ⟨j, hj, hzj⟩ := pf.cover hz
  by_cases hji : j = i
  · exact hji ▸ hzj
  obtain ⟨k, hk, hki, hkj⟩ := pf.other i j
  obtain ⟨T, ht, hw⟩ := (pf.cut hj).evidence h
  have hkT := (hw _ (pf.inside hk r)).not.mpr (pf.outside hk hj hkj r)
  rcases (F h).nested hs ht hzS ((hw _ hz).mpr hzj) (hn k hk hki) hkT with st | ts
  · exact (pf.outside hi hj (Ne.symm hji) r ((hw _ (pf.inside hi r)).mp
      (st (hiS (pf.chosen hi r))))).elim
  · exact (hn j hj hji (ts ((hw _ (pf.inside hj r)).mpr (pf.chosen hj r)))).elim

theorem Fan.witness (pf : Fan F Y P) (hi : i ∈ P) (hj : j ∈ P)
    (hij : i ≠ j) (r : α) (h : H)
    (hq : ∀ k ∈ P, k ≠ i → k ≠ j → Quartet F x (rep r i) (rep r j) (rep r k)) :
    Supports (F h) (insert x Y) (insert x i) := by
  let R (a : α) := ∃ k ∈ P, k ≠ i ∧ a = rep r k
  have hq' (a) (ha : R a) : ∃ S ∈ (F h).sides,
      x ∈ S ∧ rep r i ∈ S ∧ rep r j ∉ S ∧ a ∉ S := by
    obtain ⟨k, hk, hki, rfl⟩ := ha
    by_cases e : k = j
    · subst k
      obtain ⟨b, hb, hbi, hbj⟩ := pf.other i j
      obtain ⟨S, hs, tx, ti, tj, _⟩ := hq b hb hbi hbj h
      exact ⟨S, hs, tx, ti, tj, tj⟩
    exact hq k hk hki e h
  obtain ⟨S, hs, sx, si, sn⟩ := (F h).tight (R := R) ⟨j, hj, hij.symm, rfl⟩ hq'
  obtain ⟨T, ht, hw⟩ := (pf.cut hi).evidence h
  have step {U} (hu : U ∈ (F h).sides) (ux : x ∈ U) (iu : i ⊆ U)
      (hn : ∀ b ∈ P, b ≠ i → rep r b ∉ U) :
      Supports (F h) (insert x Y) (insert x i) := by
    refine ⟨U, hu, fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact iff_of_true ux (mem_insert_self _ _)
    · rw [pf.spread hi r h hu iu hn _ hz, mem_insert]
      exact ⟨.inr, fun hzi => hzi.elim (fun e => (pf.spread hi r h hu iu hn _ hz).mp
        (e.symm ▸ ux)) id⟩
  have it : i ⊆ T := fun z hz => (hw _ ((pf.cut hi).sub hz)).mpr hz
  have nt (b) (hb : b ∈ P) (hbi : b ≠ i) := (hw _ (pf.inside hb r)).not.mpr
    (pf.outside hb hi hbi r)
  rcases (F h).nested hs ht si (it (pf.chosen hi r)) (sn _ ⟨j, hj, hij.symm, rfl⟩)
      (nt j hj hij.symm) with st | ts
  · exact step ht (st sx) it nt
  · exact step hs sx (it.trans ts) fun b hb hbi =>
      sn _ ⟨b, hb, hbi, rfl⟩

/-- `lem:probe` Representatives in one fan test an extension of a split. -/
theorem fan_test_iff (pf : Fan F Y P) (hx : x ∉ Y) (r : α)
    (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) :
    enlarged F Y x i ↔
      ∀ k ∈ P, k ≠ i → k ≠ j → Quartet F x (rep r i) (rep r j) (rep r k) := by
  refine ⟨fun hw _ hk hki _ => pf.points hx r hi hj hk hij hki.symm hw, fun hq =>
    ⟨insert_subset_insert x (pf.cut hi).sub, ⟨_, mem_insert_self _ _⟩, ?_,
      fun h => pf.witness hi hj hij r h hq⟩⟩
  refine ⟨rep r j, mem_sdiff.mpr ⟨mem_insert_of_mem (pf.inside hj r), fun h => ?_⟩⟩
  rcases mem_insert.mp h with e | h
  · exact hx (e ▸ pf.inside hj r)
  · exact pf.outside hj hi hij.symm r h

omit [Policy α] in
/-- `lem:update` An arrow at one vertex forces persistence of the other incident sides. -/
theorem other_branch_stays (pf : Fan F Y P) (hx : x ∉ Y)
    (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) (hw : enlarged F Y x i) :
    Cut F (insert x Y) j := by
  have cj := pf.cut hj
  obtain ⟨a, ha⟩ := (pf.cut hi).pos
  obtain ⟨b, hb⟩ := cj.pos
  obtain ⟨k, hk, hki, hkj⟩ := pf.other i j
  obtain ⟨c, hc⟩ := (pf.cut hk).pos
  have hcY := (pf.cut hk).sub hc
  have haY := (pf.cut hi).sub ha
  have hbY := cj.sub hb
  have hna : a ∉ j := fun e => hij (pf.unique hi hj ha e)
  have hnb : b ∉ insert x i := by
    intro e
    rcases mem_insert.mp e with e | e
    · exact hx (e ▸ hbY)
    exact hij (pf.unique hi hj e hb)
  have hnc : c ∉ insert x i := by
    intro e
    rcases mem_insert.mp e with e | e
    · exact hx (e ▸ hcY)
    exact hki (pf.unique hk hi hc e)
  refine ⟨cj.sub.trans (subset_insert _ _), cj.pos,
    ⟨a, mem_sdiff.mpr ⟨mem_insert_of_mem haY, hna⟩⟩, fun h => ?_⟩
  obtain ⟨S, hs, su⟩ := Cut.evidence hw h
  obtain ⟨T, ht, tu⟩ := cj.evidence h
  have hn : x ∉ T := by
    intro hxt
    have hcs := (su _ (mem_insert_of_mem hcY)).not.mpr hnc
    have hct := (tu _ hcY).not.mpr (fun e => hkj (pf.unique hk hj hc e))
    have hxs := (su _ (mem_insert_self _ _)).mpr (mem_insert_self _ _)
    rcases (F h).nested hs ht hxs hxt hcs hct with st | ts
    · exact hna ((tu _ haY).mp (st
        ((su _ (mem_insert_of_mem haY)).mpr (mem_insert_of_mem ha))))
    · exact hnb ((su _ (mem_insert_of_mem hbY)).mp (ts ((tu _ hbY).mpr hb)))
  refine ⟨T, ht, fun z hz => ?_⟩
  rcases mem_insert.mp hz with rfl | hz
  · exact iff_of_false hn (fun e => hx (cj.sub e))
  exact tu z hz

end BlobQueries.Consensus
