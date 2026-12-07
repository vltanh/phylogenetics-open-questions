module

public import ScanApprox.Main

@[expose] public section

namespace ScanApprox

variable {n : ℕ} {E : Arcs n}

open Relation

private theorem desc_mem (T : TreeExtension E) {v w : Fin n} :
    w ∈ Descendants T v ↔ T.anc v w := by
  classical
  simp [Descendants]

private def IsChild (T : TreeExtension E) (v c : Fin n) : Prop :=
  T.anc v c ∧ v ≠ c ∧ ∀ x, T.anc v x → T.anc x c → x = v ∨ x = c

private theorem child_over (T : TreeExtension E) {v w : Fin n}
    (hvw : T.anc v w) (hne : v ≠ w) : ∃ c, IsChild T v c ∧ T.anc c w := by
  classical
  let options := Finset.univ.filter fun c => T.anc v c ∧ v ≠ c ∧ T.anc c w
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image options
    (fun a => (Descendants T a).card) ⟨w, by simp [options, hvw, hne, T.refl]⟩
  have hc' : T.anc v c ∧ v ≠ c ∧ T.anc c w := by simpa [options] using hc
  refine ⟨c, ⟨hc'.1, hc'.2.1, ?_⟩, hc'.2.2⟩
  intro x hvx hxc
  by_cases hxv : x = v
  · exact Or.inl hxv
  by_cases hxc' : x = c
  · exact Or.inr hxc'
  exfalso
  have hx : x ∈ options := by simp [options, hvx, Ne.symm hxv, T.trans hxc hc'.2.2]
  have hge := hmax x hx
  have hlt : Descendants T c ⊂ Descendants T x := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => (desc_mem T).mpr
      (T.trans hxc ((desc_mem T).mp hy)), ?_⟩
    intro heq
    have hx : x ∈ Descendants T c := heq ▸ (desc_mem T).mpr (T.refl x)
    exact hxc' (T.antisymm hxc ((desc_mem T).mp hx))
  exact (not_lt_of_ge hge) (Finset.card_lt_card hlt)

private theorem child_unique (T : TreeExtension E) {v c d w : Fin n}
    (hc : IsChild T v c) (hd : IsChild T v d) (hcw : T.anc c w) (hdw : T.anc d w) :
    c = d := by
  rcases T.comparable hcw hdw with h | h
  · exact (hd.2.2 c hc.1 h).resolve_left hc.2.1.symm
  · exact ((hc.2.2 d hd.1 h).resolve_left hd.2.1.symm).symm

private theorem crossing_step {A : Type*} {R : A → A → Prop} {P : A → Prop} {a b : A}
    (h : ReflTransGen R a b) (ha : ¬P a) (hb : P b) :
    ∃ x y, R x y ∧ ¬P x ∧ P y := by
  induction h with
  | refl => exact False.elim (ha hb)
  | @tail x y _ e ih =>
    classical
    by_cases hx : P x
    · exact ih hx
    · exact ⟨x, y, e, hx, hb⟩

private theorem incoming_above (T : TreeExtension E) {v c a : Fin n}
    (hconn : Connected E (Finset.univ.erase v)) (hc : IsChild T v c)
    (ha : a ≠ v) (hout : ¬T.anc c a) :
    ∃ x y, (x, y) ∈ E ∧ T.anc c y ∧ ¬T.anc v x := by
  have hpath := (hconn a (by simp [ha]) c (by simp [hc.2.1.symm])).2.2
  obtain ⟨x, y, he, hx, hy⟩ := crossing_step hpath hout (T.refl c)
  have hxv : x ≠ v := (Finset.mem_erase.mp he.1).1
  have hdir : (x, y) ∈ E := he.2.2.resolve_right fun h =>
    hx (T.trans hy (T.respectArc h).1)
  have hxy := (T.respectArc hdir).1
  have hxc := (T.comparable hxy hy).resolve_right hx
  refine ⟨x, y, hdir, hy, ?_⟩
  intro hvx
  exact (hc.2.2 x hvx hxc).elim hxv (fun h => hx (h ▸ T.refl c))

private theorem boundary_le_treeWidth (T : TreeExtension E) (v : Fin n) :
    Boundary E (Descendants T v) ≤ TreeWidth T :=
  Finset.le_sup (f := fun w => Boundary E (Descendants T w)) (Finset.mem_univ v)

private theorem treeWidth_pos (T : TreeExtension E) (hE : E.Nonempty) :
    0 < TreeWidth T := by
  classical
  obtain ⟨⟨u,v⟩, huv⟩ := hE
  have hproper := T.respectArc huv
  apply lt_of_lt_of_le _ (boundary_le_treeWidth T v)
  apply Finset.card_pos.mpr
  refine ⟨(u,v), Finset.mem_filter.mpr ⟨huv, ?_, (desc_mem T).mpr (T.refl v)⟩⟩
  exact fun h => hproper.2 (T.antisymm hproper.1 ((desc_mem T).mp h))

private theorem root_out_degree (T : TreeExtension E)
    (hconn : Connected E (Finset.univ.erase T.root)) :
    (E.filter fun e => e.1 = T.root).card ≤ TreeWidth T := by
  classical
  let outgoing := E.filter fun e => e.1 = T.root
  by_cases hnonempty : outgoing.Nonempty
  · obtain ⟨⟨a,b⟩, he⟩ := hnonempty
    have htail := (Finset.mem_filter.mp he).2
    change a = T.root at htail
    subst a
    have hab := T.respectArc (Finset.mem_filter.mp he).1
    obtain ⟨c, hc, _⟩ := child_over T hab.1 hab.2
    refine le_trans (Finset.card_le_card ?_) (boundary_le_treeWidth T c)
    intro e he
    obtain ⟨heE, heroot⟩ := Finset.mem_filter.mp he
    have hhead : T.anc c e.2 := by
      by_contra hm
      have hn : e.2 ≠ T.root := heroot ▸ (T.respectArc heE).2.symm
      obtain ⟨x, _, _, _, hnot⟩ := incoming_above T hconn hc hn hm
      exact hnot (T.fromRoot x)
    exact Finset.mem_filter.mpr ⟨heE, fun ht => hc.2.1
      (T.antisymm hc.1 (heroot ▸ (desc_mem T).mp ht)), (desc_mem T).mpr hhead⟩
  · simp [outgoing, Finset.not_nonempty_iff_eq_empty.mp hnonempty]

private theorem nonroot_out_degree (T : TreeExtension E) {v : Fin n} (hv : T.root ≠ v)
    (hconn : Connected E (Finset.univ.erase v)) :
    (E.filter fun e => e.1 = v).card ≤ TreeWidth T ^ 2 := by
  classical
  let kids := Finset.univ.filter fun c => IsChild T v c
  have kid (c : Fin n) : c ∈ kids ↔ IsChild T v c := by simp [kids]
  have witnesses (c : Fin n) (hc : c ∈ kids) :
      ∃ e : Fin n × Fin n, e ∈ E ∧ T.anc c e.2 ∧ ¬T.anc v e.1 := by
    have hnot : ¬T.anc c T.root := by
      intro h
      have heq := T.antisymm (T.fromRoot c) h
      have hvRoot : T.anc v T.root := heq.symm ▸ ((kid c).mp hc).1
      exact hv (T.antisymm (T.fromRoot v) hvRoot)
    obtain ⟨a, b, h₁, h₂, h₃⟩ := incoming_above T hconn ((kid c).mp hc) hv hnot
    exact ⟨(a,b), h₁, h₂, h₃⟩
  let entry (c : Fin n) : Fin n × Fin n := if hc : c ∈ kids then
    Classical.choose (witnesses c hc) else (c,c)
  have hentry (c : Fin n) (hc : c ∈ kids) :
      entry c ∈ E ∧ T.anc c (entry c).2 ∧ ¬T.anc v (entry c).1 := by
    simpa only [entry, dite_eq_left hc] using Classical.choose_spec (witnesses c hc)
  have hcount : kids.card ≤ TreeWidth T := by
    refine le_trans (Finset.card_le_card_of_injOn entry ?_ ?_) (boundary_le_treeWidth T v)
    · intro c hc
      have he := hentry c hc
      exact Finset.mem_filter.mpr ⟨he.1, fun hh => he.2.2 ((desc_mem T).mp hh),
        (desc_mem T).mpr (T.trans ((kid c).mp hc).1 he.2.1)⟩
    · intro c hc d hd h
      exact child_unique T ((kid c).mp hc) ((kid d).mp hd)
        (hentry c hc).2.1 (h.symm ▸ (hentry d hd).2.1)
  let bundles (c : Fin n) := E.filter fun e => e.1 = v ∧ e.2 ∈ Descendants T c
  have hsub : (E.filter fun e => e.1 = v) ⊆ kids.biUnion bundles := by
    intro e he
    obtain ⟨heE, htail⟩ := Finset.mem_filter.mp he
    have hproper := T.respectArc heE
    obtain ⟨c, hc, hw⟩ := child_over T (htail ▸ hproper.1) (htail ▸ hproper.2)
    exact Finset.mem_biUnion.mpr ⟨c, (kid c).mpr hc,
      Finset.mem_filter.mpr ⟨heE, htail, (desc_mem T).mpr hw⟩⟩
  have hbundle (c : Fin n) (hc : c ∈ kids) : (bundles c).card ≤ TreeWidth T := by
    refine le_trans (Finset.card_le_card ?_) (boundary_le_treeWidth T c)
    intro e he
    obtain ⟨heE, htail, hhead⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heE, fun hh => ((kid c).mp hc).2.1
      (T.antisymm ((kid c).mp hc).1 (htail ▸ (desc_mem T).mp hh)), hhead⟩
  calc
    (E.filter fun e => e.1 = v).card ≤ (kids.biUnion bundles).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ kids, (bundles c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ kids, TreeWidth T := Finset.sum_le_sum hbundle
    _ = kids.card * TreeWidth T := by simp
    _ ≤ TreeWidth T ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right (TreeWidth T) hcount

private theorem optimal_block_extension (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) :
    ∃ T : TreeExtension E, TreeWidth T = Scanwidth E := by
  obtain ⟨⟨u, _⟩, _⟩ := hblock.1
  obtain ⟨σ, hσ⟩ := hdag
  obtain ⟨T, _, _⟩ := canonical_extension_from_order E u.isLt.pos hblock.2.1 σ hσ
  have hnonempty : {w : ℕ | ∃ T : TreeExtension E, TreeWidth T = w}.Nonempty :=
    ⟨_, T, rfl⟩
  exact csInf_mem hnonempty

theorem blockDegree (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) :
    MaxOutdegree E ≤ Scanwidth E ^ 2 := by
  classical
  obtain ⟨T, hopt⟩ := optimal_block_extension E hblock hdag
  rw [← hopt]
  apply Finset.sup_le
  intro w _
  by_cases hw : w = T.root
  · subst w
    have hp := treeWidth_pos T hblock.1
    exact (root_out_degree T (hblock.2.2 T.root)).trans (by nlinarith)
  · exact nonroot_out_degree T (fun h => hw h.symm) (hblock.2.2 w)

private theorem block_scanwidth_pos (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) : 0 < Scanwidth E := by
  obtain ⟨T, hopt⟩ := optimal_block_extension E hblock hdag
  rw [← hopt]
  exact treeWidth_pos T hblock.1

private theorem maxOutdegree_le_vertices (E : Arcs n) : MaxOutdegree E ≤ n := by
  apply Finset.sup_le
  intro v _
  calc
    (E.filter fun e => e.1 = v).card ≤ (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
      intro e he f hf heq
      exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) heq
    _ = n := by simp

theorem block_layout_of_linear_bound (α : ℕ → ℕ) (hstorage : StorageApprox α)
    (E : Arcs n) (hblock : BlockGraph E) (hdag : ∃ σ : Order n, Topological E σ)
    (hlinear : DirectedCutwidth E ≤ Scanwidth E +
      (Scanwidth E + MaxOutdegree E) * Nat.log 2 n) :
    ∃ (σ : Order n) (T : TreeExtension E),
      Topological E σ ∧ Canonical T ∧ TreeWidth T = OrderScanwidth E σ ∧
      TreeWidth T ≤ α n * LiftFactor n (Nat.sqrt n + 1) * Scanwidth E ∧
      TreeWidth T ≤ α n * LiftFactor n (MaxOutdegree E) * Scanwidth E := by
  let k := Scanwidth E
  let s := Nat.sqrt n + 1
  have hk : 0 < k := block_scanwidth_pos E hblock hdag
  have hquad : MaxOutdegree E ≤ k ^ 2 := blockDegree E hblock hdag
  have hroot : MaxOutdegree E ≤ s * k := by
    by_cases h : k ≤ s
    · exact hquad.trans (by simpa [pow_two] using Nat.mul_le_mul_right k h)
    · calc
        MaxOutdegree E ≤ n := maxOutdegree_le_vertices E
        _ ≤ s * s := (Nat.lt_succ_sqrt n).le
        _ ≤ s * k := Nat.mul_le_mul_left s (le_of_not_ge h)
  have hdegree : MaxOutdegree E ≤ MaxOutdegree E * k := by
    simpa using Nat.mul_le_mul_left (MaxOutdegree E) (show 1 ≤ k by omega)
  obtain ⟨σ, hσ, hcut⟩ := hstorage n E hdag
  obtain ⟨⟨u, _⟩, _⟩ := hblock.1
  obtain ⟨T, hcanon, heq⟩ := canonical_extension_from_order E u.isLt.pos hblock.2.1 σ hσ
  have lift (d : ℕ) (hd : MaxOutdegree E ≤ d * k) :
      TreeWidth T ≤ α n * LiftFactor n d * k := by
    have hbound : DirectedCutwidth E ≤ LiftFactor n d * k := by
      calc
        DirectedCutwidth E ≤ k + (k + MaxOutdegree E) * Nat.log 2 n := hlinear
        _ ≤ k + (k + d * k) * Nat.log 2 n := by gcongr
        _ = LiftFactor n d * k := by unfold LiftFactor; ring
    calc
      TreeWidth T = OrderScanwidth E σ := heq
      _ ≤ OrderCutwidth E σ := order_scanwidth_le_cutwidth E σ
      _ ≤ α n * DirectedCutwidth E := hcut
      _ ≤ α n * LiftFactor n d * k := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (α n) hbound
  exact ⟨σ, T, hσ, hcanon, heq, lift s hroot, lift _ hdegree⟩

end ScanApprox
