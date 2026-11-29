module

public import FixingExtremum.Base

@[expose] public section

namespace FixingExtremum
namespace Sharp

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Every onto four-coloring of U has a transversal outside D. -/
def Colors (k : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ c : α → Fin k, (∀ i, ∃ x ∈ U, c x = i) →
    ∃ s : Fin k → α, (∀ i, s i ∈ U ∧ c (s i) = i) ∧ Finset.univ.image s ∉ D

theorem noCut_of_colors {U : Finset α} {D : Finset (Finset α)}
    {k : ℕ} (hk : 0 < k) (h : Colors k U D) : NoCut k U D := by
  classical
  intro P part
  let label : P ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using part.1)
  have inPart (x : α) (hx : x ∈ U) : ∃ b : P, x ∈ b.val := by
    obtain ⟨B,hB,xb⟩ := part.2.2.2.2 x hx
    exact ⟨⟨B,hB⟩,xb⟩
  let c (x : α) := if hx : x ∈ U then label (Classical.choose (inPart x hx)) else ⟨0, hk⟩
  have color {B : Finset α} (hB : B ∈ P) {x} (xb : x ∈ B) : c x = label ⟨B,hB⟩ := by
    have xu := part.2.2.1 B hB xb
    simp only [c,dite_eq_left xu]
    apply congrArg label
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (part.2.2.2.1 _ (Classical.choose (inPart x xu)).property B hB ne)
      (Classical.choose_spec (inPart x xu)) xb
  have onto (i : Fin k) : ∃ x ∈ U, c x = i := by
    let b := label.symm i
    obtain ⟨x,hx⟩ := part.2.1 b.val b.property
    exact ⟨x,part.2.2.1 _ b.property hx,(color b.property hx).trans (label.apply_symm_apply i)⟩
  obtain ⟨s,rep,out⟩ := h c onto
  refine ⟨_, ⟨?_, ?_⟩,out⟩
  · intro B hB
    let i := label ⟨B,hB⟩
    have pick : s i ∈ B := by
      obtain ⟨C,hC,sc⟩ := part.2.2.2.2 _ (rep i).1
      have eq : (⟨C,hC⟩ : P) = ⟨B,hB⟩ :=
        label.injective ((color hC sc).symm.trans (rep i).2)
      have cb : C = B := congrArg Subtype.val eq
      exact cb ▸ sc
    apply Finset.card_eq_one.mpr
    refine ⟨s i, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j,rfl⟩,hb⟩
      exact congrArg s ((rep j).2.symm.trans (color hB hb))
    · rintro rfl
      exact ⟨⟨i,rfl⟩, pick⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact part.2.2.2.2 _ (rep i).1

structure Example (k : ℕ) (U : Finset α) (m : ℕ) where
  missing : Finset (Finset α)
  mark : α
  mark_mem : mark ∈ U
  uniform : Uniform k U missing
  stable : Stable U missing
  colors : Colors k U missing
  card_eq : missing.card = m
  degree : (missing.filter (mark ∈ ·)).card = 3

/-- **Lemma 3.2** (`lem:clone`). -/
noncomputable def Example.clone {k m U} (e : Example k U m) (z : α) (fresh : z ∉ U) :
    Example k (insert z U) (m+3) := by
  classical
  let w := e.mark
  let perm := Equiv.swap w z
  let sw := fun F : Finset α => F.image perm
  let hits := e.missing.filter (w ∈ ·)
  let cp := e.missing ∪ hits.image sw
  have wz : w ≠ z := fun h => fresh (h ▸ e.mark_mem)
  have old {F} (h : F ∈ e.missing) : F ∈ cp := Finset.mem_union_left _ h
  have avoid {F} (h : F ∈ e.missing) : z ∉ F := fun hz => fresh ((e.uniform _ h).1 hz)
  have twice (F : Finset α) : sw (sw F) = F := by
    simp [sw,perm,Finset.image_image,Function.comp_def,Equiv.swap_apply_self]
  have swapInj : Function.Injective sw := fun F G h =>
    (twice F).symm.trans ((congrArg sw h).trans (twice G))
  have involMem {F : Finset α} {v} : perm v ∈ sw F ↔ v ∈ F := by
    constructor
    · rintro h
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
      exact perm.injective eq ▸ hx
    · exact Finset.mem_image_of_mem _
  have fixed {F : Finset α} (hw : w ∉ F) (hz : z ∉ F) : sw F = F :=
    (Finset.image_congr (f := (perm : α → α)) (g := id) (fun x hx => Equiv.swap_apply_of_ne_of_ne (a := w) (b := z)
      (fun eq => hw (eq ▸ hx)) (fun eq => hz (eq ▸ hx)))).trans Finset.image_id
  have swapped {F} (hf : F ∈ e.missing) : sw F ∈ cp := by
    by_cases hw : w ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hf,hw⟩))
    · rw [fixed hw (avoid hf)]
      exact old hf
  have closed {F} (hf : F ∈ cp) : sw F ∈ cp := by
    rcases Finset.mem_union.mp hf with hd | hi
    · exact swapped hd
    · obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
      rw [twice]
      exact old (Finset.mem_filter.mp hg).1
  have both {F} (hf : F ∈ cp) : ¬(w ∈ F ∧ z ∈ F) := by
    rcases Finset.mem_union.mp hf with hd | hi
    · exact fun h => avoid hd h.2
    · obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
      have eq : perm z = w := Equiv.swap_apply_right _ _
      exact fun h => avoid (Finset.mem_filter.mp hg).1 (involMem.mp (eq.symm ▸ h.1))
  have newPoints {u} (hu : u ∈ insert z U) : perm u ∈ insert z U := by
    by_cases eq : u = w
    · simp [eq,perm]
    by_cases eq' : u = z
    · rw [eq', show perm z = w from Equiv.swap_apply_right _ _]
      exact Finset.mem_insert_of_mem e.mark_mem
    · rwa [show perm u = u from Equiv.swap_apply_of_ne_of_ne eq eq']
  have swEx (u y : α) (F : Finset α) :
      sw (insert y (F.erase u)) = insert (perm y) ((sw F).erase (perm u)) := by
    simp only [sw,Finset.image_insert,Finset.image_erase perm.injective]
  have replaceOld {F} (hf : F ∈ e.missing) {y} (hy : y ∈ insert z U) (yn : y ∉ F) :
      ∃ u ∈ F, insert y (F.erase u) ∈ cp := by
    rcases Finset.mem_insert.mp hy with yeq | yu
    · subst y
      by_cases wf : w ∈ F
      · refine ⟨w,wf,?_⟩
        have keep : sw (F.erase w) = F.erase w := fixed (by simp) (fun h => yn (Finset.mem_of_mem_erase h))
        have eq : sw F = insert z (F.erase w) := by
          calc sw F = sw (insert w (F.erase w)) := by rw [Finset.insert_erase wf]
               _ = insert z (F.erase w) := by simp only [sw,Finset.image_insert] at keep ⊢;
                                              rw [keep,Equiv.swap_apply_left]
        exact eq ▸ swapped hf
      · obtain ⟨u,hu,hd⟩ := e.stable F hf w e.mark_mem wf
        have keep := fixed (F := F) wf yn
        have pu : perm u = u := Equiv.swap_apply_of_ne_of_ne (fun eq => wf (eq ▸ hu)) (fun eq => yn (eq ▸ hu))
        refine ⟨u,hu,?_⟩
        have h := swapped hd
        rwa [swEx,keep,pu,Equiv.swap_apply_left] at h
    · obtain ⟨u,hu,hd⟩ := e.stable F hf y yu yn
      exact ⟨u,hu,old hd⟩
  refine ⟨cp,w,Finset.mem_insert_of_mem e.mark_mem,?_,?_,?_,?_,?_⟩
  · intro F hF
    rcases Finset.mem_union.mp hF with hd | hi
    · exact ⟨(e.uniform _ hd).1.trans (Finset.subset_insert _ _),(e.uniform _ hd).2⟩
    · obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨sub,sz⟩ := e.uniform G (Finset.mem_filter.mp hg).1
      exact ⟨Finset.image_subset_iff.mpr (fun u hu => newPoints (Finset.mem_insert_of_mem (sub hu))),
        (Finset.card_image_of_injective _ perm.injective).trans sz⟩
  · intro F hF y hy yn
    rcases Finset.mem_union.mp hF with hd | hi
    · exact replaceOld hd hy yn
    · obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
      have pn : perm y ∉ G := fun h => yn (by simpa [perm] using (involMem.mpr h))
      obtain ⟨u,hu,done⟩ := replaceOld (Finset.mem_filter.mp hg).1 (newPoints hy) pn
      refine ⟨perm u,involMem.mpr hu,?_⟩
      have chk := closed done
      simpa only [swEx,perm,Equiv.swap_apply_self] using chk
  · intro c all
    by_cases enough : ∀ i, ∃ x ∈ U, c x = i
    · obtain ⟨s,hs,no⟩ := e.colors c enough
      have zn : z ∉ Finset.univ.image s := by
        rintro h
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        exact fresh (hi ▸ (hs i).1)
      refine ⟨s,fun i => ⟨Finset.mem_insert_of_mem (hs i).1,(hs i).2⟩,?_⟩
      intro hf
      rcases Finset.mem_union.mp hf with hd | hi
      · exact no hd
      · obtain ⟨G,hg,he⟩ := Finset.mem_image.mp hi
        apply zn
        rw [← he, ← Equiv.swap_apply_left w z]
        exact involMem.mpr (Finset.mem_filter.mp hg).2
    · have absent : ∃ i, ¬∃ x ∈ U, c x = i := Classical.not_forall.mp enough
      obtain ⟨i,miss⟩ := absent
      obtain ⟨v,hv,cv⟩ := all i
      have vz : v = z := (Finset.mem_insert.mp hv).resolve_right (fun h => miss ⟨v,h,cv⟩)
      have diff : c z ≠ c w := fun same => miss ⟨w,e.mark_mem,same.symm.trans (vz ▸ cv)⟩
      let s (j : Fin k) := if j = c z then z else if j = c w then w else Classical.choose (all j)
      have sz : s (c z) = z := by simp [s]
      have sw' : s (c w) = w := by simp [s,diff.symm]
      refine ⟨s,?_,?_⟩
      · intro j
        by_cases hz : j = c z
        · subst j; rw [sz]; simp
        by_cases hw : j = c w
        · subst j; rw [sw']; exact ⟨Finset.mem_insert_of_mem e.mark_mem,rfl⟩
        · simp only [s,ite_eq_right hz,ite_eq_right hw]
          exact Classical.choose_spec (all j)
      · intro hf
        exact both hf ⟨Finset.mem_image.mpr ⟨c w,Finset.mem_univ _,sw'⟩,
          Finset.mem_image.mpr ⟨c z,Finset.mem_univ _,sz⟩⟩
  · have dis : Disjoint e.missing (hits.image sw) := by
      refine Finset.disjoint_left.mpr (fun {F} hf hi => ?_)
      obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
      apply avoid hf
      rw [← Equiv.swap_apply_left w z]
      exact involMem.mpr (Finset.mem_filter.mp hg).2
    rw [show cp = _ from rfl,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ swapInj,e.card_eq]
    exact congrArg (m + ·) e.degree
  · have eq : cp.filter (w ∈ ·) = hits := by
      ext F
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hF,hw⟩
        refine Finset.mem_filter.mpr ⟨?_,hw⟩
        rcases Finset.mem_union.mp hF with hd | hi
        · exact hd
        · obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hi
          have zG : z ∈ G := involMem.mp (by simpa only [perm,Equiv.swap_apply_right] using hw)
          exact False.elim (avoid (Finset.mem_filter.mp hg).1 zG)
      · intro h
        obtain ⟨hd,hw⟩ := Finset.mem_filter.mp h
        exact ⟨old hd,hw⟩
    rw [eq]; exact e.degree

/-- Injectively relabel every taxon, keeping all witness properties. -/
noncomputable def Example.map {k m U} (e : Example k U m) (f : α ↪ β) :
    Example k (U.map f) m := by
  classical
  let D := e.missing.image (Finset.map f)
  refine ⟨D, f e.mark, (Finset.mem_map' _).mpr e.mark_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨sub,size⟩ := e.uniform G hg
    exact ⟨Finset.map_subset_map.mpr sub, by simpa using size⟩
  · intro F hF y hy fresh
    obtain ⟨G,hg,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨x,hx,step⟩ := e.stable G hg v hv (fun h => fresh ((Finset.mem_map' _).mpr h))
    refine ⟨f x,(Finset.mem_map' _).mpr hx,Finset.mem_image.mpr ⟨_,step,?_⟩⟩
    simp
  · intro c onto
    have old (i : Fin k) : ∃ x ∈ U, (c ∘ f) x = i := by
      obtain ⟨y,hy,cy⟩ := onto i
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨x,hx,cy⟩
    obtain ⟨s,hs,no⟩ := e.colors (c ∘ f) old
    refine ⟨f ∘ s,fun i => ⟨(Finset.mem_map' _).mpr (hs i).1,(hs i).2⟩,?_⟩
    intro hD
    obtain ⟨G,hg,eq⟩ := Finset.mem_image.mp hD
    have same : G.map f = (Finset.univ.image s).map f := by
      simpa only [Finset.map_eq_image, Finset.image_image] using eq
    exact no (Finset.map_injective f same ▸ hg)
  · exact (Finset.card_image_of_injective _ (Finset.map_injective f)).trans e.card_eq
  · have eq : D.filter (f e.mark ∈ ·) =
        (e.missing.filter (e.mark ∈ ·)).image (Finset.map f) := by
      ext F
      constructor
      · intro h
        obtain ⟨inD,has⟩ := Finset.mem_filter.mp h
        obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp inD
        exact Finset.mem_image.mpr ⟨G,Finset.mem_filter.mpr ⟨hG,(Finset.mem_map' _).mp has⟩,rfl⟩
      · intro h
        obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨old,mark⟩ := Finset.mem_filter.mp hG
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ old,(Finset.mem_map' _).mpr mark⟩
    rw [eq,Finset.card_image_of_injective _ (Finset.map_injective f)]; exact e.degree

theorem extend_to_order {k n₀ m n : ℕ} (seed : Example k (Finset.univ : Finset (Fin n₀)) m)
    (hn : n₀ ≤ n) :
    Nonempty (Example k (Finset.univ : Finset (Fin n)) (m + 3*(n-n₀))) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using (Nonempty.intro seed)
  | succ n hn ih =>
    obtain ⟨s⟩ := ih
    let U := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
    have hU : U = {Fin.last n}ᶜ := by
      change (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb = _
      rw [Finset.map_eq_image]
      exact Fin.image_castSucc n
    have fresh : Fin.last n ∉ U := by simp [hU]
    have full : insert (Fin.last n) U = Finset.univ := by simp [hU]
    have next := (s.map Fin.castSuccEmb).clone (Fin.last n) fresh
    change Example k (insert (Fin.last n) U) (m + 3*(n-n₀)+3) at next
    rw [full] at next
    have num : m + 3*(n-n₀)+3 = m + 3*(n+1-n₀) := by omega
    rw [num] at next
    exact ⟨next⟩

end Sharp
end FixingExtremum
