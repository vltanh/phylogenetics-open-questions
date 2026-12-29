module
public import FlatRecognition.Defs
@[expose] public noncomputable section
namespace FlatRecognition
open List
variable {α ι : Type} {w p q : List α} {x y z : α}

theorem both (hx : x ∈ w) (hy : y ∈ w) (h : x ≠ y) : [x,y] <+ w ∨ [y,x] <+ w := by
  induction w with
  | nil => simp at hx
  | cons a l ih =>
    rcases mem_cons.mp hx with rfl|hx1
    · exact .inl ((singleton_sublist.mpr ((mem_cons.mp hy).resolve_left (Ne.symm h))).cons_cons _)
    rcases mem_cons.mp hy with rfl|hy
    · exact .inr ((singleton_sublist.mpr hx1).cons_cons _)
    exact (ih hx1 hy).imp (fun t => t.cons _) (fun t => t.cons _)

theorem firstOf (h : [x,y] <+ w) : x ∈ w := h.mem (by simp)
theorem lastOf (h : [x,y] <+ w) : y ∈ w := h.mem (by simp)
theorem differ (hw : w.Nodup) (h : [x,y] <+ w) : x ≠ y := by
  simpa using h.nodup hw

theorem oneWay (hw : w.Nodup) (h : [x,y] <+ w) (k : [y,x] <+ w) : False := by
  induction w with
  | nil => simp at h
  | cons a l ih =>
    rcases sublist_cons_iff.mp h with h|⟨s,e,_⟩
    · rcases sublist_cons_iff.mp k with k|⟨s,e,_⟩
      · exact ih hw.tail h k
      have eq := (cons.inj e).1
      exact hw.notMem (eq ▸ lastOf h)
    have eq := (cons.inj e).1
    subst a
    rcases sublist_cons_iff.mp k with k|⟨s',e',h'⟩
    · exact hw.notMem (lastOf k)
    have eq' := (cons.inj e').1
    have hs := (cons.inj e').2
    subst s'
    exact hw.notMem (singleton_sublist.mp h')

theorem chain (hw : w.Nodup) (h : [x,y] <+ w) (k : [y,z] <+ w) : [x,y,z] <+ w := by
  induction w with
  | nil => simp at h
  | cons a l ih =>
    rcases sublist_cons_iff.mp k with k|⟨s,e,_⟩
    · rcases sublist_cons_iff.mp h with h|⟨s,e,_⟩
      · exact (ih hw.tail h k).cons _
      rw [(cons.inj e).1]
      exact k.cons_cons _
    have eq := (cons.inj e).1
    subst a
    have ne := differ hw h
    rcases sublist_cons_iff.mp h with h|⟨s',e',_⟩
    · exact False.elim (hw.notMem (lastOf h))
    exact False.elim (ne (cons.inj e').1)

theorem advance (hw : w.Nodup) (h : [x,y] <+ w) (k : [y,z] <+ w) : [x,z] <+ w :=
  ((sublist_cons_self y [z]).cons_cons x).trans (chain hw h k)

theorem enumOrder [Fintype α] : ∃ w : List α, isOrder w :=
  ⟨Finset.univ.toList,Finset.nodup_toList _,fun _ => by simp⟩

theorem perOrder (hw : isOrder w) (hp : p.Perm w) : isOrder p :=
  ⟨hp.nodup_iff.mpr hw.1,fun x => hp.mem_iff.mpr (hw.2 x)⟩

variable {u v : α → Bool} {M : Matrix ι α} {r : List ι}

theorem front_iff : Front w u v ↔ ∀ ⦃x y⦄, [x,y] <+ w → Diff v u x → Diff u v y → False :=
  pairwise_iff_forall_sublist

theorem no_alt (h : pairOK (x::w) u v) (d : Diff u v x) : Front (x::w) u v := by
  rw [Front,pairwise_cons]
  refine ⟨fun _ _ e => by simp [Diff,d.1] at e, pairwise_iff_forall_sublist.mpr ?_⟩
  intro y z sub a b
  apply h
  exact ⟨x,y,z,sub.cons_cons _,by simp [d.1,d.2],by simp [a.1,a.2],by simp [b.1,b.2],
    d.1.trans b.1.symm,by simp [d.1,a.2]⟩

theorem ok_sym (h : pairOK w u v) : pairOK w v u := by
  rintro ⟨x,y,z,sub,a,b,c,d,e⟩
  apply h
  refine ⟨x,y,z,sub,Ne.symm a,Ne.symm b,Ne.symm c,?_,?_⟩
  · clear h sub b e; cases hv : v x <;> cases hu : u x <;> cases hz : u z <;> simp_all
  · clear h sub c d; cases hv : v x <;> cases hu : u x <;> cases hy : u y <;> simp_all

theorem front_ok (h : Front w u v) : pairOK w u v := by
  rintro ⟨x,y,z,sub,a,b,c,d,e⟩
  have s := front_iff.mp h ((sublist_cons_self x [y,z]).trans sub)
  have t := front_iff.mp h (((nil_sublist [z]).cons_cons y |>.cons_cons x).trans sub)
  clear h sub
  unfold Diff at *
  cases hx : u x <;> cases hy : u y <;> simp_all

theorem split_front (h : pairOK w u v) : Front w u v ∨ Front w v u := by
  induction w with
  | nil => exact .inl (by simp [Front])
  | cons x w ih =>
    have g : pairOK w u v := by
      rintro ⟨a,b,c,t,k⟩
      exact h ⟨a,b,c,t.cons x,k⟩
    by_cases eq : u x = v x
    · cases e : v x <;> simpa [Front,pairwise_cons,Diff,eq,e] using ih g
    cases hu : u x <;> cases hv : v x <;> simp_all only [Bool.false_eq_true,not_true_eq_false]
    · exact .inr (no_alt (ok_sym h) ⟨hv,hu⟩)
    · exact .inl (no_alt h ⟨hu,hv⟩)

theorem front_cons (f : Front w u v) (h : u x = v x) : Front (x::w) u v := by
  cases e : v x <;> simpa [Front,pairwise_cons,Diff,h,e] using f

theorem line_order [Fintype ι] (M : Matrix ι α) (w : List α) (h : freeAt M w) :
    ∃ r, isOrder r ∧ Lined M r w ∧
      ∀ a l, w = a::l → ∀ i j, [i,j] <+ r → M j a = true → M i a = true := by
  induction w with
  | nil =>
    obtain ⟨r,hr⟩ := enumOrder (α:=ι)
    exact ⟨r,hr,by simp [Lined,Front,pairwise_iff_forall_sublist],by simp⟩
  | cons a l ih =>
    have ht : freeAt M l := by
      intro i j
      rintro ⟨x,y,z,t,k⟩
      exact h i j ⟨x,y,z,t.cons a,k⟩
    obtain ⟨s,hs,hs',_⟩ := ih ht
    let f := fun i => M i a
    refine ⟨_,perOrder hs (filter_append_perm f s),?_,?_⟩
    · unfold Lined at *
      rw [pairwise_append]
      refine ⟨(hs'.filter f).imp_of_mem ?_,(hs'.filter (fun i => !f i)).imp_of_mem ?_,?_⟩
      · intro i j hi hj t
        exact front_cons t ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      · intro i j hi hj t
        apply front_cons t
        simp [f] at hi hj
        exact hi.2.trans hj.2.symm
      · intro i hi j hj
        exact no_alt (h i j) ⟨(mem_filter.mp hi).2,by simpa [f] using (mem_filter.mp hj).2⟩
    · intro b k e
      have E := (cons.inj e).1
      subst b
      have g : (s.filter f ++ s.filter fun i => !f i).Pairwise
          (fun i j => M j a = true → M i a = true) := by
        rw [pairwise_append]
        refine ⟨(hs'.filter f).imp_of_mem ?_,(hs'.filter (fun i => !f i)).imp_of_mem ?_,?_⟩
        · exact fun hi _ _ _ => (mem_filter.mp hi).2
        · intro i j hi hj t
          simp [f] at hj
          rw [hj.2]; simp
        exact fun _ hi _ _ _ => (mem_filter.mp hi).2
      exact fun _ _ t => pairwise_iff_forall_sublist.mp g t

theorem read_line (hr : isOrder r) (h : Lined M r w) : freeAt M w := by
  intro i j
  by_cases e : i = j
  · subst j
    simp [pairOK]
  rcases both (hr.2 i) (hr.2 j) e with a|a
  · exact front_ok (pairwise_iff_forall_sublist.mp h a)
  exact ok_sym (front_ok (pairwise_iff_forall_sublist.mp h a))

theorem trans_line (h : Lined M r w) : Lined (transpose M) w r := by
  apply pairwise_iff_forall_sublist.mpr
  intro x y t
  apply front_iff.mpr
  intro i j s a b
  exact front_iff.mp (pairwise_iff_forall_sublist.mp h s) t ⟨b.1,a.2⟩ ⟨a.1,b.2⟩

theorem slash_characterization [Fintype ι] (M : Matrix ι α) :
    unsignedFree M ↔ SlashFree M := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨r,hr,g,_⟩ := line_order M w h
    exact ⟨r,w,hr,hw,g⟩
  rintro ⟨r,w,hr,hw,g⟩
  exact ⟨w,hw,read_line hr g⟩

theorem dual_free [Fintype ι] [Fintype α] (M : Matrix ι α) :
    unsignedFree M ↔ unsignedFree (transpose M) := by
  rw [slash_characterization,slash_characterization]
  constructor <;> rintro ⟨r,w,hr,hw,g⟩ <;> exact ⟨w,r,hw,hr,trans_line g⟩
end FlatRecognition
