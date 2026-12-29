module

public import WangNetworkSpine.Build

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}


namespace Frame

variable {G : Frame m} {f : Fin n → Fin G.size}
  {v w p : Fin (G.size+n)}

def castVertex (i : Fin G.size) (n : ℕ) : Fin (G.size+n) := ⟨i,by omega⟩

def tailIndex (v : Fin (G.size+n)) (e : ¬v.val < G.size) : Fin n :=
  ⟨v.val-G.size,by omega⟩

def finish (G : Frame m) (h : G.Correct) (f : Fin n → Fin G.size) : Network n m where
  size := G.size+n
  root := ⟨0,by have := h.pos;omega⟩
  state v := if hv : v.val < G.size then G.state v.val else G.state (f (tailIndex v hv)).val
  parents v := if hv : v.val < G.size then
      (G.pred v.val).attachFin (fun p hp => (h.earlier _ hv p hp).trans v.isLt)
    else {castVertex (f (tailIndex v hv)) n}
  leaf i := ⟨G.size+i,by omega⟩

variable {t : G.Correct}

lemma state_old (e : v.val < G.size) :
    (finish G t f).state v = G.state v.val := by simp [finish,e]

lemma cardinal_old (e : v.val < G.size) :
    ((finish G t f).parents v).card = (G.pred v.val).card := by
  simp [finish,e,card_attachFin]

lemma member_old (e : v.val < G.size) :
    p ∈ (finish G t f).parents v ↔ p.val ∈ G.pred v.val := by
  simp [finish,e]
  exact mem_attachFin _

lemma cardinal_new (e : ¬v.val < G.size) :
    ((finish G t f).parents v).card = 1 := by simp [finish,e]

lemma earlier_new (e : ¬v.val < G.size) (h : p ∈ (finish G t f).parents v) :
    p.val < G.size ∧ (finish G t f).state p = (finish G t f).state v := by
  have eq : p = castVertex (f (tailIndex v e)) n := by
    simp [finish,e] at h
    exact mem_singleton.mp h
  subst p
  simp [finish,castVertex,e]

lemma all_earlier (h : p ∈ (finish G t f).parents v) : p < v := by
  by_cases e : v.val < G.size
  · exact t.earlier _ e _ ((member_old e).mp h)
  · exact (earlier_new e h).1.trans_le (le_of_not_gt e)

lemma no_earlier_gain {j : Fin m} (e : w < v) (hv : gains (finish G t f) v j) :
    j ∉ (finish G t f).state w := by
  obtain ⟨d,k,p,y,z⟩ := hv
  by_cases a : v.val < G.size
  · have b : w.val < G.size := lt_trans (show w.val < v.val from e) a
    have c := (member_old a).mp y
    rw [cardinal_old a] at d
    rw [state_old a] at k
    rw [state_old ((t.earlier _ a _ c).trans a)] at z
    rw [state_old b]
    exact fun l => z (t.unique _ a d _ c _ e (mem_inter.mpr ⟨l,k⟩))
  · exact False.elim (z ((earlier_new a y).2.symm ▸ k))

lemma finish_score (t : G.Correct) (f : Fin n → Fin G.size) :
    cost (finish G t f) = G.score := by
  apply card_bij (fun v _ => v.val)
  · intro v h
    have d := (mem_filter.mp h).2
    change ((finish G t f).parents (v : Fin (G.size+n))).card = 2 at d
    by_cases e : v.val < G.size
    · rw [cardinal_old e] at d
      exact mem_filter.mpr ⟨mem_range.mpr e,d⟩
    · rw [cardinal_new e] at d
      contradiction
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i e
    obtain ⟨hi,d⟩ := mem_filter.mp e
    have u := mem_range.mp hi
    exact ⟨⟨i,by change i < G.size+n; omega⟩,mem_filter.mpr
      ⟨mem_univ _,(cardinal_old (t := t) (f := f)
        (v := ⟨i,by omega⟩) u).trans d⟩,rfl⟩

end Frame

namespace Frame

variable {G : Frame m} {f : Fin n → Fin G.size} {v : Fin (G.size+n)} {t : G.Correct}

lemma leaf_ok (i : Fin n) :
    (finish G t f).state ((finish G t f).leaf i) = G.state (f i).val := by
  simp [finish,tailIndex]

lemma at_leaf (e : ¬v.val < G.size) : ∃ i, (finish G t f).leaf i = v := by
  refine ⟨tailIndex v e,Fin.ext ?_⟩
  change G.size + (v.val-G.size) = _
  omega

lemma finish_sinks (b : ∀ v < G.size, G.ends v → ∃ i, (f i).val = v)
    (v : Fin (G.size+n)) :
    (∀ w, v ∉ (finish G t f).parents w) ↔ ∃ i, (finish G t f).leaf i = v := by
  constructor
  · intro h
    by_cases e : v.val < G.size
    · have y : G.ends v.val := fun i hi hp => h ⟨i,by change i < G.size+n; omega⟩
        ((member_old (v := ⟨i,by omega⟩) hi).mpr hp)
      obtain ⟨i,d⟩ := b _ e y
      exfalso
      apply h ((finish G t f).leaf i)
      simp [finish,tailIndex]
      exact mem_singleton.mpr (Fin.ext d.symm)
    · exact at_leaf e
  · rintro ⟨i,rfl⟩ w h
    change Fin (G.size+n) at w
    have j : G.size ≤ ((finish G t f).leaf i).val := Nat.le_add_right _ _
    by_cases e : w.val < G.size
    · exact not_lt_of_ge j ((t.earlier _ e _ ((member_old e).mp h)).trans e)
    · exact not_lt_of_ge j (earlier_new e h).1

lemma finish_ok (t : G.Correct) (f : Fin n → Fin G.size)
    (a : ∀ i, G.state (f i).val = M.row i) (b : ∀ v < G.size, G.ends v → ∃ i, (f i).val = v) :
    Realizes (G.finish t f) M := by
  refine ⟨rfl,?_,state_old (v := (finish G t f).root) t.pos |>.trans t.zero,?_,
    fun _ _ h => all_earlier h,?_,?_,?_,?_,fun i => (leaf_ok i).trans (a i),finish_sinks b⟩
  · apply card_eq_zero.mp
    exact (cardinal_old (v := (finish G t f).root) t.pos).trans (by simp [finish,t.root])
  · intro v e
    by_cases d : v.val < G.size
    · rw [cardinal_old d]
      exact t.degree _ d (fun q => e (Fin.ext q))
    · exact Or.inl (cardinal_new d)
  · intro v y p hp
    by_cases d : v.val < G.size
    · rw [cardinal_old d] at y
      have u := (member_old d).mp hp
      rw [state_old ((t.earlier _ d _ u).trans d),state_old d]
      exact t.mono _ d y _ u
    · exact (earlier_new d hp).2.subset
  · intro v y j
    by_cases d : v.val < G.size
    · rw [cardinal_old d] at y
      obtain ⟨i,r,q⟩ := t.inherited _ d y j
      have u := (t.earlier _ d _ r).trans d
      let p : Fin (G.size+n) := ⟨i,by omega⟩
      refine ⟨p,(member_old d).mpr r,?_⟩
      rw [state_old d,state_old (v := p) u]
      exact q
    · rw [cardinal_new d] at y
      contradiction
  · intro j v w u z
    rcases lt_trichotomy v w with h|h|h
    · exact False.elim (no_earlier_gain h z u.2.1)
    · exact h
    · exact False.elim (no_earlier_gain h u z.2.1)
  · intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : G.size+i.val = G.size+j.val))

end Frame

lemma Can.finish (a : Can S F k) (l : ∀ i, M.row i ∈ S)
    (r : ∀ Q ∈ F, ∃ i, M.row i = Q) : Achievable M k := by
  obtain ⟨G,t,rfl,rfl,b⟩ := a
  have e (i) : ∃ v : Fin G.size, G.state v.val = M.row i := by
    obtain ⟨v,h,d⟩ := Frame.mem_seen.mp (l i)
    exact ⟨⟨v,h⟩,d⟩
  choose f hf using e
  refine ⟨_,Frame.finish_ok t f hf ?_,Frame.finish_score t f⟩
  intro v h d
  obtain ⟨i,r⟩ := r _ (b _ h d)
  exact ⟨i,t.distinct _ (f i).isLt _ h ((hf i).trans r)⟩

end
end WangNetworkSpineChallenge
