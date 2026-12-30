module

public import TripletUniqueness.Degrees

@[expose] public section
namespace TripletUniqueness

private theorem leaf_mem {X : Taxa} {N : Network} (h : N.legal X) {x : Nat} (hx : x ∈ X) :
    N.leaf x ∈ N.vertices :=
  h.2.2.1 (Finset.mem_image_of_mem N.leaf hx)

private theorem arc_verts {X : Taxa} {N : Network} (h : N.legal X) {e : Nat × Nat}
    (he : e ∈ N.arcs) : e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices :=
  h.2.2.2.2.1 e he

theorem iso_vertex_count {X : Taxa} {N M : Network} (h : Iso X N M) :
    N.vertices.card = M.vertices.card := by
  rcases h with ⟨f, hBij, _⟩
  simpa using hBij.ncard_eq

private theorem iso_symm {X : Taxa} {N M : Network} (hN : N.legal X) (h : Iso X N M) :
    Iso X M N := by
  rcases h with ⟨f, hBij, hr, hl, ha⟩
  let g := Function.invFunOn f (N.vertices : Set Nat)
  have hInv : Set.InvOn g f (N.vertices : Set Nat) (M.vertices : Set Nat) := hBij.invOn_invFunOn
  have hg : Set.BijOn g (M.vertices : Set Nat) (N.vertices : Set Nat) :=
    Set.BijOn.symm ⟨hInv.2, hInv.1⟩ hBij
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [← hr]
    exact hInv.1 hN.2.1
  · intro x hx
    rw [← hl x hx]
    exact hInv.1 (leaf_mem hN hx)
  · intro u hu v hv
    have hh := ha (g u) (hg.mapsTo hu) (g v) (hg.mapsTo hv)
    change (g u,g v) ∈ N.arcs ↔ (f (g u),f (g v)) ∈ M.arcs at hh
    rw [hInv.2 hu, hInv.2 hv] at hh
    exact hh.symm

private theorem rename_arcs {X : Taxa} {N M : Network} {f : Nat → Nat}
    (hN : N.legal X) (hM : M.legal X)
    (hBij : Set.BijOn f (N.vertices : Set Nat) (M.vertices : Set Nat))
    (hArc : ∀ u ∈ N.vertices, ∀ v ∈ N.vertices,
      (u,v) ∈ N.arcs ↔ (f u,f v) ∈ M.arcs) :
    N.arcs.image (fun e => (f e.1,f e.2)) = M.arcs := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    have h := arc_verts hN huv
    exact (hArc u h.1 v h.2).mp huv
  · intro he
    obtain ⟨u, hu, hf⟩ := hBij.surjOn (arc_verts hM he).1
    obtain ⟨v, hv, hg⟩ := hBij.surjOn (arc_verts hM he).2
    refine Finset.mem_image.mpr ⟨(u,v), (hArc u hu v hv).mpr ?_, Prod.ext hf hg⟩
    rwa [hf, hg]

private noncomputable def allCodes (X : Taxa) (N : Network) : Set Nat :=
  {z | ∃ f : Nat → Nat,
    Set.BijOn f (N.vertices : Set Nat) (Finset.range N.vertices.card : Set Nat) ∧
    z = Encodable.encode (N.vertices.card, f N.root,
      N.arcs.image (fun e => (f e.1,f e.2)), (X.sort (· ≤ ·)).map (fun x => f (N.leaf x)))}

private theorem allCodes_subset_of_iso {X : Taxa} {N M : Network}
    (hN : N.legal X) (hM : M.legal X) (h : Iso X N M) : allCodes X M ⊆ allCodes X N := by
  have hc := iso_vertex_count h
  rcases h with ⟨f, hBij, hRoot, hLeaf, hArc⟩
  rintro z ⟨g, hg, rfl⟩
  refine ⟨g ∘ f, hc ▸ hg.comp hBij, ?_⟩
  have hLabels : (X.sort (· ≤ ·)).map (fun x => g (f (N.leaf x))) =
      (X.sort (· ≤ ·)).map (fun x => g (M.leaf x)) :=
    List.map_congr_left (fun x hx => congrArg g (hLeaf x ((Finset.mem_sort _).mp hx)))
  simp only [Function.comp_apply, hc, hRoot, hLabels]
  have hImage := Finset.image_image (f := fun e : Nat × Nat => (f e.1,f e.2))
    (g := fun e : Nat × Nat => (g e.1,g e.2)) (s := N.arcs)
  rw [rename_arcs hN hM hBij hArc] at hImage
  rw [hImage]
  rfl

theorem canon_eq_of_iso {X : Taxa} {N M : Network}
    (hN : N.legal X) (hM : M.legal X) (h : Iso X N M) : canon X N = canon X M := by
  change sInf (allCodes X N) = sInf (allCodes X M)
  rw [Set.Subset.antisymm (allCodes_subset_of_iso hM hN (iso_symm hN h)) (allCodes_subset_of_iso hN hM h)]

private theorem allCodes_nonempty (X : Taxa) (N : Network) : (allCodes X N).Nonempty := by
  classical
  let e := Finset.equivOfCardEq (Finset.card_range N.vertices.card).symm
  let f := fun v => if h : v ∈ N.vertices then (e ⟨v,h⟩).val else 0
  have hf : Set.BijOn f (N.vertices : Set Nat) (Finset.range N.vertices.card : Set Nat) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      change v ∈ N.vertices at hv
      change f v ∈ Finset.range N.vertices.card
      rw [show f v = (e ⟨v,hv⟩).val by simp [f, hv]]
      exact (e ⟨v,hv⟩).property
    · intro u hu v hv huv
      change u ∈ N.vertices at hu
      change v ∈ N.vertices at hv
      simp only [f, dite_eq_left hu, dite_eq_left hv] at huv
      exact congrArg Subtype.val (e.injective (Subtype.val_injective huv))
    · intro z hz
      let x := e.symm ⟨z,hz⟩
      refine ⟨x.val, x.property, ?_⟩
      rw [show f x.val = (e x).val by simp [f, x.property]]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  exact ⟨_, f, hf, rfl⟩

private theorem arc_iff_image {X : Taxa} {N : Network} {f : Nat → Nat}
    (hN : N.legal X) (hInj : Set.InjOn f (N.vertices : Set Nat))
    {u v : Nat} (hu : u ∈ N.vertices) (hv : v ∈ N.vertices) :
    (u,v) ∈ N.arcs ↔ (f u,f v) ∈ N.arcs.image (fun e => (f e.1,f e.2)) := by
  constructor
  · exact Finset.mem_image_of_mem _
  · intro he
    obtain ⟨⟨x,y⟩, hxy, heq⟩ := Finset.mem_image.mp he
    rcases arc_verts hN hxy with ⟨hx, hy⟩
    obtain rfl : x = u := hInj hx hu (congrArg Prod.fst heq)
    obtain rfl : y = v := hInj hy hv (congrArg Prod.snd heq)
    exact hxy

/-- Equality of the original minimum encodings is equivalent to a labelled graph isomorphism. -/
theorem canon_eq_iff_iso {X : Taxa} {N M : Network} (hN : N.legal X) (hM : M.legal X) :
    canon X N = canon X M ↔ Iso X N M := by
  refine ⟨?_, canon_eq_of_iso hN hM⟩
  intro he
  change sInf (allCodes X N) = sInf (allCodes X M) at he
  have hNm := Nat.sInf_mem (allCodes_nonempty X N)
  have hMm := Nat.sInf_mem (allCodes_nonempty X M)
  rw [← he] at hMm
  obtain ⟨f, hf, hF⟩ := hNm
  obtain ⟨g, hg, hG⟩ := hMm
  obtain ⟨hcard, hRoot, hArc, hLeaf⟩ := by
    simpa only [Prod.mk.injEq] using Encodable.encode_injective (hF.symm.trans hG)
  rw [← hcard] at hg
  let Gi := Function.invFunOn g (M.vertices : Set Nat)
  have hInv : Set.InvOn Gi g (M.vertices : Set Nat) (Finset.range N.vertices.card : Set Nat) :=
    hg.invOn_invFunOn
  have hBij : Set.BijOn Gi (Finset.range N.vertices.card : Set Nat) (M.vertices : Set Nat) :=
    Set.BijOn.symm ⟨hInv.2, hInv.1⟩ hg
  refine ⟨Gi ∘ f, hBij.comp hf, ?_, ?_, ?_⟩
  · change Gi (f N.root) = M.root
    rw [hRoot]
    exact hInv.1 hM.2.1
  · intro x hx
    change Gi (f (N.leaf x)) = M.leaf x
    rw [(List.map_inj_left.mp hLeaf) x ((Finset.mem_sort _).mpr hx)]
    exact hInv.1 (leaf_mem hM hx)
  · intro u hu v hv
    change (u,v) ∈ N.arcs ↔ (Gi (f u),Gi (f v)) ∈ M.arcs
    have hu' := hf.mapsTo (x := u) hu
    have hv' := hf.mapsTo (x := v) hv
    rw [arc_iff_image hN hf.injOn hu hv, hArc,
      arc_iff_image hM hg.injOn (hBij.mapsTo hu') (hBij.mapsTo hv')]
    simp only [hInv.2 hu', hInv.2 hv']

private abbrev BoundedCode (X : Taxa) (b : Nat) :=
  Fin (b+1) × Fin b × Finset (Fin b × Fin b) × (↥X → Fin b)

private noncomputable def boundedEncoding (X : Taxa) (b : Nat) : BoundedCode X b → Nat :=
  fun (n,r,a,l) => Encodable.encode (n.val, r.val, a.image (fun e => (e.1.val,e.2.val)),
    (X.sort (· ≤ ·)).attach.map (fun x => (l ⟨x.val,(Finset.mem_sort _).mp x.property⟩).val))

private theorem canon_in_bounded_range {X : Taxa} {N : Network} {b : Nat}
    (hl : N.legal X) (hb : N.vertices.card ≤ b) : canon X N ∈ Set.range (boundedEncoding X b) := by
  obtain ⟨f,hf,hEq⟩ := Nat.sInf_mem (allCodes_nonempty X N)
  have hf_lt {v : Nat} (hv : v ∈ N.vertices) : f v < b :=
    lt_of_lt_of_le (Finset.mem_range.mp (hf.mapsTo hv)) hb
  let arcs := N.arcs.attach.image fun (e : ↥N.arcs) =>
    ((⟨f e.val.1, hf_lt (arc_verts hl e.property).1⟩ : Fin b),
      (⟨f e.val.2, hf_lt (arc_verts hl e.property).2⟩ : Fin b))
  let labels : ↥X → Fin b := fun x => ⟨f (N.leaf x.val), hf_lt (leaf_mem hl x.property)⟩
  refine ⟨(⟨N.vertices.card, Nat.lt_succ_of_le hb⟩, ⟨f N.root, hf_lt hl.2.1⟩, arcs, labels), ?_⟩
  change canon X N = _ at hEq
  rw [hEq]
  unfold boundedEncoding
  dsimp [labels, arcs]
  rw [Finset.image_image, List.attach_map_val (f := fun x => f (N.leaf x))]
  have hImage := Finset.image_image (s := N.arcs.attach) (f := Subtype.val)
    (g := fun e : Nat × Nat => (f e.1,f e.2))
  rw [Finset.attach_image_val] at hImage
  rw [hImage]
  rfl

/-- Bounded legal labelled networks have a finite set of codes, one per isomorphism class. -/
theorem bounded_code_representatives (X : Taxa) (P : Network → Prop) (b : Nat)
    (h : ∀ N, P N → N.legal X ∧ N.vertices.card ≤ b) :
    {z | ∃ N, P N ∧ z = canon X N}.Finite ∧
      Representatives X P {z | ∃ N, P N ∧ z = canon X N}.ncard := by
  classical
  let s : Set Nat := {z | ∃ N, P N ∧ z = canon X N}
  have hFinite : s.Finite := (Set.finite_range (boundedEncoding X b)).subset (by
    rintro z ⟨N, hN, rfl⟩
    exact canon_in_bounded_range (h N hN).1 (h N hN).2)
  refine ⟨hFinite, ?_⟩
  change Representatives X P s.ncard
  let t := hFinite.toFinset
  have ht : t.card = s.ncard := (Set.ncard_eq_toFinset_card s hFinite).symm
  let e := t.orderIsoOfFin ht
  have hs (i : Fin s.ncard) : ∃ N, P N ∧ (e i).val = canon X N := by
    have hi := (e i).property
    exact (Set.Finite.mem_toFinset hFinite).mp hi
  let F := fun i => Classical.choose (hs i)
  have hf (i : Fin s.ncard) : P (F i) ∧ (e i).val = canon X (F i) := Classical.choose_spec (hs i)
  refine ⟨F, fun i => (hf i).1, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.val_injective
    rw [(hf i).2, (hf j).2]
    exact canon_eq_of_iso (h (F i) (hf i).1).1 (h (F j) (hf j).1).1 hij
  · intro N hN
    have hmem : canon X N ∈ s := ⟨N,hN,rfl⟩
    let z : ↥t := ⟨canon X N, (Set.Finite.mem_toFinset hFinite).mpr hmem⟩
    let i := e.symm z
    have hz : e i = z := e.apply_symm_apply z
    refine ⟨i, (canon_eq_iff_iso (h N hN).1 (h (F i) (hf i).1).1).mp ?_⟩
    rw [← (hf i).2, hz]

end TripletUniqueness
