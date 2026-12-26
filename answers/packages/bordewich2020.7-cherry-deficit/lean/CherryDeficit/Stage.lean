module
public import CherryDeficit.Gap
@[expose] public noncomputable section
namespace CherryDeficit
open List

theorem sorted_embedding {a t : List Edge} {f : Edge → ℤ} (sub : a ⊆ t)
    (inc : a.Pairwise fun p q => f p < f q) (ord : t.Pairwise fun p q => f p ≤ f q) :
    a <+ t := by
  induction t generalizing a with
  | nil => simp_all
  | cons p t ih =>
    obtain ⟨low,tail⟩ := pairwise_cons.mp ord
    cases a with
    | nil => exact nil_sublist _
    | cons q a =>
      obtain ⟨high,rest⟩ := pairwise_cons.mp inc
      have m := sub (mem_cons_self ..)
      have s : a ⊆ t := by
        intro x mx
        apply (mem_cons.mp (sub (mem_cons_of_mem q mx))).resolve_left
        intro e
        have b := high x mx
        rw [e] at b
        rcases mem_cons.mp m with v|v
        · subst q;omega
        exact b.not_ge (low _ v)
      by_cases e : q = p
      · subst q; exact .cons_cons _ (ih s rest tail)
      exact .cons _ (ih (cons_subset.mpr ⟨(mem_cons.mp m).resolve_left e,s⟩)
        (pairwise_cons.mpr ⟨high,rest⟩) tail)

def grid (d u : List ℕ) (level : ℕ → ℕ) : List Edge :=
  (d.zipIdx.map fun p => (p.1,2*p.2+1)) ++ u.map fun v => (v,2*level v)

def priority (u : List ℕ) (a : Edge) : ℤ := ↑(a.2*(u.length+1) + u.idxOf a.1)

theorem priority_lt {u : List ℕ} {a b : Edge} (h : a.2 < b.2 ∨
    a.2 = b.2 ∧ u.idxOf a.1 < u.idxOf b.1) : priority u a < priority u b := by
  unfold priority
  rcases h with q|⟨e,q⟩
  · have k := Nat.mul_le_mul_right (u.length+1) q
    rw [Nat.succ_mul] at k
    have := idxOf_le_length (a:=a.1) (l:=u)
    omega
  rw [e];omega

theorem stage_iff (words : List (List ℕ)) (slots : List ℕ)
    (_hwords : ∀ w ∈ words, w.Nodup) (hc : ∀ v ∈ slots, slots.count v ≤ 2) :
    StageWitness words slots ↔ ∃ s, s.Perm slots ∧ ∀ w ∈ words, w.Sublist s := by
  refine ⟨?_,fun ⟨_,h,w⟩ => to_stages h hc w⟩
  rintro ⟨d,u,level,f,p,q,_,g⟩
  let t := grid d u level
  let o := byScore t (priority u)
  have pm : o.Perm t := byScore_perm ..
  have sorted : o.Pairwise fun a b => priority u a ≤ priority u b := by
    simpa [o,byScore] using pairwise_mergeSort
      (le:=fun i j => decide (priority u i ≤ priority u j))
      (by intro a b c; simp only [decide_eq_true_eq]; exact le_trans)
      (by intro a b; simp; exact le_total ..) t
  refine ⟨o.map Prod.fst,?_,?_⟩
  · have part : (slots.filter fun v => slots.count v == 1) =
        slots.filter fun v => !(slots.count v == 2) := by
      apply filter_congr
      intro v mv
      rcases frequency (.refl slots) hc v mv with c|c <;> simp [c]
    apply (pm.map Prod.fst).trans
    have val : t.map Prod.fst = d ++ u := by
      simp [t,grid,Function.comp_def,zipIdx_map_fst]
    rw [val]
    rw [part] at q
    exact (p.append q).trans (filter_append_perm _ _)
  intro w mw
  obtain ⟨i,hi,rfl⟩ := mem_iff_getElem.mp mw
  let a : List Edge := ofFn fun j : Fin words[i].length => (words[i][j.val],f i j)
  have al : a.length = words[i].length := length_ofFn
  have asub : a ⊆ o := by
    intro z mz
    apply pm.mem_iff.mpr
    obtain ⟨j,hj,rfl⟩ := mem_iff_getElem.mp mz
    have h : j < words[i].length := al ▸ hj
    have b := (g i hi j h).1
    simp only [a,List.getElem_ofFn,t,grid,mem_append]
    split at b
    next e =>
      apply Or.inr
      have m : words[i][j] ∈ slots := count_pos_iff.mp (by omega)
      exact mem_map.mpr ⟨_,q.mem_iff.mpr (mem_filter.mpr ⟨m,by simp [e]⟩),by simp [b]⟩
    obtain ⟨k,hk,e⟩ := b
    exact .inl (mem_map.mpr ⟨(words[i][j],k),mem_zipIdx_iff_getElem?.mpr hk,by simp [e]⟩)
  have rinc : a.Pairwise fun x y => priority u x < priority u y := by
    rw [pairwise_iff_getElem]
    intro j k hj hk lt
    have z := (g i hi j (al ▸ hj)).2 k (al ▸ hk) lt
    apply priority_lt
    simp only [a,List.getElem_ofFn]
    exact z.imp id fun h => ⟨h.1,h.2.2.2⟩
  have out := (sorted_embedding asub rinc sorted).map Prod.fst
  simpa [a,Function.comp_def] using out

end CherryDeficit
