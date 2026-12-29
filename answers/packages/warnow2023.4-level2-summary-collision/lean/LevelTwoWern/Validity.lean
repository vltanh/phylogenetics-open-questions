module
public import LevelTwoWern.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private def timestamps (x : ℕ) : ℕ :=
  if x = 16 then 0 else if x = 7 ∨ x = 9 then 1 else if x = 8 ∨ x = 13 then 2
  else if x = 12 ∨ x = 14 ∨ x = 15 then 3 else if x = 10 ∨ x = 11 then 4 else 5

private lemma valid_test (N : Network)
    (check :
      N.root ∈ N.vertices ∧ N.leaves ⊆ N.vertices.erase N.root ∧
      (∀ e ∈ N.genetic ∪ N.contacts, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices ∧ e.1 ≠ e.2) ∧
      (∀ e ∈ N.contacts, e.1 ∉ N.leaves ∧ e.2 ∉ N.leaves ∧
        e.1 ≠ N.root ∧ e.2 ≠ N.root ∧ e ∉ N.genetic ∧ (e.2, e.1) ∉ N.genetic) ∧
      (∀ e ∈ N.contacts, ∀ f ∈ N.contacts, e ≠ f →
        ¬ (Incident e f.1 ∨ Incident e f.2)) ∧
      (∀ e ∈ N.genetic, e.2 ≠ N.root) ∧
      (∀ x ∈ N.vertices.erase N.root,
        (N.vertices.filter fun y => (y, x) ∈ N.genetic).card = 1) ∧
      Outdegree N N.root = 2 ∧ (∀ x ∈ N.leaves, Outdegree N x = 0) ∧
      (∀ x ∈ N.vertices.erase N.root \ N.leaves,
        ((∃ e ∈ N.contacts, Incident e x) ∧ Outdegree N x = 1) ∨
        ((∀ e ∈ N.contacts, ¬ Incident e x) ∧ Outdegree N x = 2)) ∧
      (∀ e ∈ N.genetic, timestamps e.1 < timestamps e.2) ∧
        (∀ e ∈ N.contacts, timestamps e.1 = timestamps e.2)) : Valid N := by
  obtain ⟨r,l,ar,c,i,h,p,d,dl,di,t⟩ := check
  refine ⟨r,l,ar,c,?_,fun x hx => h (x,N.root) hx rfl,?_,d,dl,di,timestamps,t⟩
  · rintro e he f hf ne ⟨x,hx,hf'⟩
    apply i e he f hf ne
    rcases hf' with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  · intro x hx
    obtain ⟨y,hy⟩ := card_eq_one.mp (p x hx)
    have iff (a : ℕ) : (a,x) ∈ N.genetic ↔ a = y := by
      rw [← mem_singleton,← hy,mem_filter]
      exact ⟨fun m => ⟨(ar _ (mem_union_left _ m)).1,m⟩,And.right⟩
    exact ⟨y,(iff y).mpr rfl,fun a ha => (iff a).mp ha⟩

theorem base_valid : Valid firstNet ∧ Valid secondNet := by
  constructor <;> apply valid_test <;> simp only [Incident] <;> decide +kernel

lemma vgen {N : Network} (v : Valid N) {x y : ℕ} (e : (x,y) ∈ N.genetic) :
    x ∈ N.vertices ∧ y ∈ N.vertices ∧ x ≠ y :=
  v.2.2.1 _ (mem_union_left _ e)

lemma vcon {N : Network} (v : Valid N) {x y : ℕ} (e : (x,y) ∈ N.contacts) :
    x ∈ N.vertices ∧ y ∈ N.vertices ∧ x ≠ y :=
  v.2.2.1 _ (mem_union_right _ e)

lemma graft_arc (N : Network) (l z x y : ℕ) :
    (x,y) ∈ (graftOne N l z).genetic ↔
      ((x,y) ∈ N.genetic ∧ y ≠ 0) ∨ ((x,0) ∈ N.genetic ∧ y = z) ∨
      x = z ∧ (y = 0 ∨ y = l) := by
  simp only [graftOne, mem_union, mem_filter, mem_image, mem_insert, mem_singleton,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (h|h)
    · rcases h with h | ⟨a,b,⟨h,rfl⟩,rfl,rfl⟩
      · exact .inl h
      · exact .inr (.inl ⟨h,rfl⟩)
    · tauto
  · rintro (h|⟨h,rfl⟩|h)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨x,0,⟨h,rfl⟩,rfl,rfl⟩)
    · tauto


lemma graft_parent {N : Network} (v : Valid N) (a : 0 ∈ N.leaves) :
    ∃! p, (p,0) ∈ N.genetic :=
  v.2.2.2.2.2.2.1 _ (v.2.1 a)

lemma graft_outdegree {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    (l z : ℕ) (fresh : z ∉ N.vertices) (x : ℕ) (hx : x ≠ z) :
    Outdegree (graftOne N l z) x = Outdegree N x := by
  let A := N.genetic.filter fun e => e.1 = x
  let B := (graftOne N l z).genetic.filter fun e => e.1 = x
  change B.card = A.card
  obtain ⟨p,hp,uniq⟩ := graft_parent v a
  by_cases h : x = p
  · subst x
    have ha : (p,0) ∈ A := mem_filter.mpr ⟨hp,rfl⟩
    have hz : (p,z) ∉ A := fun he => fresh (vgen v (mem_filter.mp he).1).2.1
    have eq : B = insert (p,z) (A.erase (p,0)) := by
      ext ⟨u,w⟩
      simp only [B,A,mem_filter,mem_insert,mem_erase,Prod.mk.injEq,graft_arc]
      by_cases hu : u = p
      · subst u
        by_cases hw : w = z <;> simp [hw,hx,hp,and_comm]
      · simp [hu]
    rw [eq,card_insert_of_notMem (fun m => hz (mem_erase.mp m).2),card_erase_add_one ha]
  · have np : (x,0) ∉ N.genetic := fun e => h (uniq x e)
    have eq : B = A := by
      ext ⟨u,w⟩
      simp only [B,A,mem_filter,graft_arc]
      by_cases hu : u = x
      · subst u
        by_cases hw : w = 0 <;> simp [hw,hx,np]
      · simp [hu]
    rw [eq]

lemma graft_novel {N : Network} (v : Valid N) (a : 0 ∈ N.leaves)
    (l z : ℕ) (hl : l ∉ N.vertices) (hz : z ∉ N.vertices) (he : l ≠ z) :
    Outdegree (graftOne N l z) z = 2 ∧ Outdegree (graftOne N l z) l = 0 := by
  have nl : l ≠ 0 := by rintro rfl; exact hl (mem_erase.mp (v.2.1 a)).2
  have non (x : ℕ) (n : x ∉ N.vertices) (y : ℕ) : (x,y) ∉ N.genetic :=
    fun e => n (vgen v e).1
  constructor
  · have eq : ((graftOne N l z).genetic.filter fun e => e.1 = z) = {(z,0),(z,l)} := by
      ext ⟨u,w⟩
      simp only [mem_filter,graft_arc,mem_insert,mem_singleton,Prod.mk.injEq]
      by_cases hu : u = z
      · subst u
        simp [non z hz]
      · simp [hu]
    unfold Outdegree
    rw [eq]
    simp [nl.symm]
  · unfold Outdegree
    rw [card_eq_zero]
    ext ⟨u,w⟩
    simp only [mem_filter,graft_arc]
    by_cases hu : u = l
    · subst u
      simp [he,non l hl]
    · simp [hu]


lemma valid_step (N : Network) (v : Valid N) (a : 0 ∈ N.leaves)
    (l z : ℕ) (hl : l ∉ N.vertices) (hz : z ∉ N.vertices) (he : l ≠ z) :
    Valid (graftOne N l z) := by
  obtain ⟨r,ls,es,cs,mt,nr,pa,d,dl,di,tm,gt,ct⟩ := v
  have v : Valid N := ⟨r,ls,es,cs,mt,nr,pa,d,dl,di,tm,gt,ct⟩
  have lv {x : ℕ} (hx : x ∈ N.leaves) := (mem_erase.mp (ls hx)).2
  have old {x : ℕ} (hx : x ∈ N.vertices) : x ≠ l ∧ x ≠ z :=
    ⟨fun h => hl (h ▸ hx),fun h => hz (h ▸ hx)⟩
  have sub {x : ℕ} (hx : x ∈ N.vertices) : x ∈ (graftOne N l z).vertices :=
    mem_insert_of_mem (mem_insert_of_mem hx)
  have zl : z ∈ (graftOne N l z).vertices := mem_insert_of_mem (mem_insert_self _ _)
  have ll : l ∈ (graftOne N l z).vertices := mem_insert_self _ _
  have no0 := (mem_erase.mp (ls a)).1
  have ge (x y : ℕ) (h : (x,y) ∈ N.genetic) := vgen v h
  have survive {x : ℕ} (hx : x ∈ N.vertices) (h0 : x ≠ 0) (y : ℕ) :
      (y,x) ∈ (graftOne N l z).genetic ↔ (y,x) ∈ N.genetic := by
    simp [graft_arc,h0,(old hx).1,(old hx).2]
  obtain ⟨dz,dd⟩ := graft_novel v a l z hl hz he
  refine ⟨sub r,?_,?_,?_,mt,?_,?_,(graft_outdegree v a l z hz _ (old r).2).trans d,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_erase.mpr ⟨(old r).1.symm,ll⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp (ls h)).1,sub (lv h)⟩
  · rintro ⟨x,y⟩ h
    rcases mem_union.mp h with g|c
    · rcases (graft_arc _ _ _ _ _).mp g with ⟨e,_⟩|⟨e,rfl⟩|⟨rfl,hw⟩
      · obtain ⟨u,w,ne⟩ := ge _ _ e
        exact ⟨sub u,sub w,ne⟩
      · have u := (ge _ _ e).1
        exact ⟨sub u,zl,(old u).2⟩
      · rcases hw with rfl|rfl
        · exact ⟨zl,sub (lv a),(old (lv a)).2.symm⟩
        · exact ⟨zl,ll,he.symm⟩
    · obtain ⟨u,w,ne⟩ := vcon v c
      exact ⟨sub u,sub w,ne⟩
  · rintro ⟨x,y⟩ c
    obtain ⟨u,w,_⟩ := vcon v c
    obtain ⟨nx,ny,rx,ry,ng,ng'⟩ := cs (x,y) c
    refine ⟨?_,?_,rx,ry,?_,?_⟩
    · exact fun e => (mem_insert.mp e).elim (old u).1 nx
    · exact fun e => (mem_insert.mp e).elim (old w).1 ny
    · exact fun e => ng ((survive w (by rintro rfl; exact ny a) x).mp e)
    · exact fun e => ng' ((survive u (by rintro rfl; exact nx a) y).mp e)
  · intro x h
    exact nr x ((survive r no0.symm x).mp h)
  · intro x hx
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    rcases mem_insert.mp m with h|h
    · subst x
      have g (y) : (y,l) ∉ N.genetic := fun e => hl (ge _ _ e).2.1
      simp [graft_arc,g,he]
    rcases mem_insert.mp h with h|ho
    · subst x
      have g (y) : (y,z) ∉ N.genetic := fun e => hz (ge _ _ e).2.1
      simp only [graft_arc,g,false_and,false_or,(old (lv a)).2.symm, he.symm,
        or_self,and_false,or_false,and_true]
      exact pa 0 (ls a)
    · by_cases hx : x = 0
      · subst x
        simp [graft_arc,(old (lv a)).2]
      simp_rw [survive ho hx]
      exact pa _ (mem_erase.mpr ⟨ne,ho⟩)
  · intro x hx
    rcases mem_insert.mp hx with rfl|ho
    · exact dd
    exact (graft_outdegree v a l z hz _ (old (lv ho)).2).trans (dl x ho)
  · intro x hx
    obtain ⟨me,nl⟩ := mem_sdiff.mp hx
    obtain ⟨nr',m⟩ := mem_erase.mp me
    rcases mem_insert.mp m with h|h
    · exact False.elim (nl (mem_insert.mpr (.inl h)))
    rcases mem_insert.mp h with h|ho
    · subst x
      right
      refine ⟨?_,dz⟩
      rintro ⟨i,j⟩ c (h|h)
      · exact (old (vcon v c).1).2 h
      · exact (old (vcon v c).2.1).2 h
    · rw [graft_outdegree v a l z hz x (old ho).2]
      exact di x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨nr',ho⟩,fun h => nl (mem_insert_of_mem h)⟩)
  · let T (x : ℕ) := if x = 0 ∨ x = l then tm 0 + 1 else if x = z then tm 0 else tm x
    have prev (x : ℕ) (hx : x ∈ N.vertices) (nx : x ≠ 0) : T x = tm x := by
      simp [T,nx,(old hx).1,(old hx).2]
    have not0 {x y : ℕ} (e : (x,y) ∈ N.genetic) : x ≠ 0 := by
      rintro rfl
      have bad := dl 0 a
      unfold Outdegree at bad
      rw [card_eq_zero] at bad
      have hm : (0,y) ∈ N.genetic.filter (fun e => e.1 = 0) := mem_filter.mpr ⟨e,rfl⟩
      rw [bad] at hm
      exact notMem_empty _ hm
    have zt : T z = tm 0 := by simp [T,(old (lv a)).2.symm,he.symm]
    refine ⟨T,?_,?_⟩
    · rintro ⟨x,y⟩ h
      change T x < T y
      rcases (graft_arc _ _ _ _ _).mp h with ⟨e,h0⟩|⟨e,rfl⟩|⟨rfl,hw⟩
      · rw [prev x (ge _ _ e).1 (not0 e),prev y (ge _ _ e).2.1 h0]
        exact gt _ e
      · rw [prev x (ge _ _ e).1 (not0 e),zt]
        exact gt _ e
      · rw [zt]
        rcases hw with rfl|rfl <;> simp [T]
    · rintro ⟨x,y⟩ h
      obtain ⟨nx,ny,_⟩ := cs (x,y) h
      change T x = T y
      rw [prev x (vcon v h).1 (by rintro rfl; exact nx a),
        prev y (vcon v h).2.1 (by rintro rfl; exact ny a)]
      exact ct _ h


lemma graft_leaves (N : Network) (k : ℕ) :
    (graft N k).leaves = N.leaves ∪ (range k).image (fun j => 17+2*j) := by
  induction k with
  | zero => simp [graft]
  | succ k ih =>
    change insert (17+2*k) (graft N k).leaves = _
    rw [ih,range_add_one,image_insert,union_insert]

lemma graft_zero (N : Network) (hn : N = firstNet ∨ N = secondNet) (k : ℕ) :
    0 ∈ (graft N k).leaves := by
  rw [graft_leaves]
  exact mem_union_left _ (by rcases hn with rfl|rfl <;> decide)

theorem graft_valid (N : Network) (hn : N = firstNet ∨ N = secondNet) (k : ℕ) :
    Valid (graft N k) ∧ (graft N k).vertices = Finset.range (17 + 2*k) := by
  induction k with
  | zero =>
    rcases hn with rfl|rfl
    · exact ⟨base_valid.1,rfl⟩
    · exact ⟨base_valid.2,rfl⟩
  | succ k ih =>
    constructor
    · apply valid_step _ ih.1 (graft_zero N hn k)
      · rw [ih.2,mem_range]; omega
      · rw [ih.2,mem_range]; omega
      · omega
    · change insert (17+2*k) (insert (18+2*k) (graft N k).vertices) = _
      rw [ih.2]
      ext
      simp only [mem_insert,mem_range]
      omega

theorem graft_labels (k : ℕ) :
    (graft firstNet k).leaves.card = 7+k ∧
    (graft firstNet k).leaves = (graft secondNet k).leaves := by
  constructor
  · induction k with
    | zero => exact card_range 7
    | succ k ih =>
      change (insert (17+2*k) (graft firstNet k).leaves).card = _
      rw [card_insert_of_notMem,ih]
      · omega
      intro h
      obtain ⟨v,hv⟩ := graft_valid firstNet (.inl rfl) k
      have hm := (mem_erase.mp (v.2.1 h)).2
      rw [hv,mem_range] at hm
      omega
  · rw [graft_leaves,graft_leaves]
    rfl

end LevelTwoWern
