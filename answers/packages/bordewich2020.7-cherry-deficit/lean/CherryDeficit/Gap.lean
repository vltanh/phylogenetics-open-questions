module
public import CherryDeficit.Stamp
@[expose] public noncomputable section
namespace CherryDeficit
open List

variable {l s : List ℕ} {words : List (List ℕ)}

theorem frequency (h : s.Perm l) (hc : ∀ v ∈ l, l.count v ≤ 2) :
    ∀ v ∈ s, l.count v = 1 ∨ l.count v = 2 := by
  intro v m
  have b := h.mem_iff.mp m
  have := hc v b
  have := count_pos_iff.mpr b
  omega

theorem to_stages (h : s.Perm l) (hc : ∀ v ∈ l, l.count v ≤ 2)
    (w : ∀ t ∈ words, t <+ s) : StageWitness words l := by
  let d := bundle l s 2
  let u := bundle l s 1
  obtain ⟨t,m,g,r⟩ := stamp l s (frequency h hc) 0
  have one {v} (c : l.count v = 1) : (t.map Prod.fst).count v = 1 := by
    rw [m,h.count_eq,c]
  have lev (v) : ∃ j, j ≤ d.length ∧ (l.count v = 1 → ∀ z, (v,z) ∈ t → z = 2*j) := by
    by_cases c : l.count v = 1
    · obtain ⟨⟨x,z⟩,p,rfl⟩ := mem_map.mp (count_pos_iff.mp (by rw [one c];decide))
      obtain ⟨j,b,e⟩ := (ite_eq_left c).mp (g _ p).2
      refine ⟨j,by simpa [d] using b,fun _ y a => ?_⟩
      exact (mark_unique t x z p (one c) y a).symm.trans e
    exact ⟨0,Nat.zero_le _,fun b => (c b).elim⟩
  choose level le cap using lev
  have word (i) (hi : i < words.length) :
      ∃ f : ℕ → ℕ, ∀ j (hj : j < words[i].length),
        (if l.count words[i][j] = 1 then f j = 2 * level words[i][j]
          else ∃ k, (d[k]? = some words[i][j]) ∧ f j = 2*k+1) ∧
        ∀ k (hk : k < words[i].length), j < k →
          f j < f k ∨ (f j = f k ∧ l.count words[i][j] = 1 ∧ l.count words[i][k] = 1 ∧
            u.idxOf words[i][j] < u.idxOf words[i][k]) := by
    obtain ⟨a,sub,eq⟩ := sublist_map_iff.mp
      (show words[i] <+ t.map Prod.fst by rw [m];exact w _ (getElem_mem ..))
    let f := fun j => (a.getD j (0,0)).2
    have aux (j) (hj : j < words[i].length) :
        ∃ h : j < a.length, (words[i][j],f j) = a[j] := by
      have hj' : j < a.length := by simpa [eq] using hj
      refine ⟨hj',?_⟩
      simp [eq,f,getD_eq_getElem?_getD,getElem?_eq_getElem hj']
    refine ⟨f,?_⟩
    intro j hj
    obtain ⟨q,eqj⟩ := aux j hj
    have b : (words[i][j],f j) ∈ t := eqj.symm ▸ sub.subset (getElem_mem ..)
    constructor
    · by_cases c : l.count words[i][j] = 1
      · exact (ite_eq_left c).mpr (cap _ c _ b)
      rw [ite_eq_right c]
      simpa [d,c] using (g _ b).2
    intro k hk lt
    obtain ⟨q',eqk⟩ := aux k hk
    have p := pairwise_iff_getElem.mp (r.sublist sub) j k q q' lt
    rw [←eqj,←eqk] at p
    rcases p with v|⟨a,b,c,sb⟩
    · exact .inl v
    have occ : u.count words[i][k] = 1 := by
      rw [show u = bundle l s 1 from rfl,bundle,count_filter (by simp [c]),h.count_eq,c]
    exact .inr ⟨a,b,c,ord_from_pair sb occ.le⟩
  choose! f ok using word
  exact ⟨d,u,level,f,h.filter _,h.filter _,fun v _ => le v,ok⟩

end CherryDeficit
