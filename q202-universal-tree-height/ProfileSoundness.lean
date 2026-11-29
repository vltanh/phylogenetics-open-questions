module
public import ProfileCertificate
public import ObstructionInduction
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight.ProfileCertificate
open LeafGrowth
open Obstruction (Entry sub join sub_iff EmbCases EmbParts swap_emb pad pad_size pad_emb)
variable {w:ℕ} [NeZero w] (C : Data w)

def Upper (d:ℕ) (H:Tree) := ∀ i:Fin w, Emb (C.pat i) H → d.testBit i=true
def Contains (t:ℕ) (H:Tree) := ∀ i:ℕ,t.testBit i=true → ∃j:Fin w,j.val=i ∧ Emb (C.pat j) H

theorem contains_at {t H} (h:Contains C t H) (i:Fin w) (b:t.testBit i=true) : Emb (C.pat i) H := by
  obtain ⟨j,eq,e⟩:=h i b
  exact (Fin.ext eq : j=i) ▸ e

theorem fields {x:Entry} (pr:projected C x=true) {r:ChildRule w} (m:r∈C.rules) :
    (x.d.testBit r.l=true → x.a.testBit r.i=true) ∧
    (x.d.testBit r.r=true → x.b.testBit r.i=true) := by
  have z:=List.all_eq_true.mp pr r m
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at z
  exact ⟨fun y=>z.1.resolve_left (by simp [y]),fun y=>z.2.resolve_left (by simp [y])⟩

theorem join_bound {A B:Tree} {x y:Entry} (ax:Upper C x.d A) (by':Upper C y.d B)
    (px:projected C x=true) (py:projected C y=true) : Upper C (join x y) (.node A B) := by
  intro i e
  simp only [join,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  rcases C.index_covered i with rfl|⟨r,m,rfl⟩
  · exact .inl (.inl (.inl (ax 0 (C.zero_leaf ▸ Emb.leaf _))))
  · have id:=C.rows_correct r m
    rcases EmbCases (id ▸ e) with ha|hb|⟨al,br⟩|⟨ar,bl⟩
    · exact .inl (.inl (.inl (ax _ (id ▸ ha))))
    · exact .inl (.inl (.inr (by' _ (id ▸ hb))))
    · exact .inl (.inr ⟨(fields C px m).1 (ax _ al),(fields C py m).2 (by' _ br)⟩)
    · exact .inr ⟨(fields C px m).2 (ax _ ar),(fields C py m).1 (by' _ bl)⟩

theorem must_sound {A B:Tree} {x:Entry} (up:Upper C x.d A) (px:projected C x=true)
    {r:ChildRule w} (mem:r∈C.rules) (demand:Emb (C.pat r.i) (.node A B))
    {j:Fin w} (selected:must x r=some j) : Emb (C.pat j) B := by
  have shape:=C.rows_correct r mem
  obtain ⟨pl,pr⟩:=fields C px mem
  unfold must at selected
  split at selected
  · contradiction
  · rename_i nothere
    have options:= (EmbCases (shape ▸ demand)).resolve_left (fun h=>nothere (up r.i (shape ▸ h)))
    split at selected
    · split at selected
      · split at selected
        · rename_i equal
          simp only [Option.some.injEq] at selected;subst j
          rcases options with e|⟨_,e⟩|⟨_,e⟩
          · exact (EmbParts e).2
          · exact e
          · rwa [equal]
        · contradiction
      · rename_i noR
        simp only [Option.some.injEq] at selected;subst j
        rcases options with e|⟨_,e⟩|⟨bad,_⟩
        · exact (EmbParts e).2
        · exact e
        · exact (noR (pr (up _ bad))).elim
    · rename_i noL
      split at selected
      · simp only [Option.some.injEq] at selected;subst j
        rcases options with e|⟨bad,_⟩|⟨_,e⟩
        · exact (EmbParts e).1
        · exact (noL (pl (up _ bad))).elim
        · exact e
      · rename_i noR
        simp only [Option.some.injEq] at selected;subst j
        rcases options with e|⟨bad,_⟩|⟨bad,_⟩
        · rwa [shape]
        · exact (noL (pl (up _ bad))).elim
        · exact (noR (pr (up _ bad))).elim

theorem forced_bound {A B:Tree} {x:Entry} (up:Upper C x.d A) (px:projected C x=true)
    {rs:List (ChildRule w)} (good:∀r∈rs,r∈C.rules)
    (has:∀r∈rs,Emb (C.pat r.i) (.node A B)) : Contains C (forced x rs) B := by
  induction rs with
  | nil=>intro j bit;simp [forced] at bit
  | cons r rs ih=>
    have lo:=ih (fun s m=>good s (List.mem_cons_of_mem _ m)) (fun s m=>has s (List.mem_cons_of_mem _ m))
    rw [forced]
    split
    · exact lo
    · rename_i i eq
      intro j bit
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
      rcases bit with bit|rfl
      · exact lo j bit
      · exact ⟨i,rfl,must_sound C up px (good r List.mem_cons_self) (has r List.mem_cons_self) eq⟩

/-- The cutoff 14 suffices through either 28 or 29 host leaves,
since the smaller daughter of any 29-leaf host has at most 14 leaves. -/
def Safe (H:Tree) :=
  (leaves H≤14 → ∃x∈C.smallFront (leaves H), Upper C x.d H) ∧
  (leaves H≤29 → ∀ t∈C.forb (leaves H), ¬Contains C t H)

theorem projected_member (cert : ∀n≤29,layer C n=true) {i:ℕ} (small:i≤14)
    {x:Entry} (m:x∈C.smallFront i) : projected C x=true := by
  have ck:=cert i (by omega)
  simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
  exact List.all_eq_true.mp ck.1.1 x m

theorem safe_join (cert:∀n≤29,layer C n=true) {A B:Tree} (ord:leaves A≤leaves B)
    (ha:Safe C A) (hb:Safe C B) : Safe C (.node A B) := by
  let a:=leaves A
  let b:=leaves B
  let n:=a+b
  have an:a≤b:=ord
  have pos:0<a:=leaves_pos _
  have eq:n-a=b:=by dsimp [n];omega
  have mem:a∈List.range (n/2+1):=by simp only [List.mem_range];dsimp [n];omega
  have nonzero:(a==0)=false:=by simp [show a≠0 by omega]
  have good (small:n≤14) : ∃x∈C.smallFront n, Upper C x.d (.node A B) := by
    have al:a≤14:=by dsimp [n] at small;omega
    have bl:b≤14:=by dsimp [n] at small;omega
    obtain ⟨x,xm,xu⟩:=ha.1 al
    obtain ⟨y,ym,yu⟩:=hb.1 bl
    have ck:=cert n (by omega)
    simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
    have step:=List.all_eq_true.mp ck.2 a mem
    simp only [nonzero,Bool.false_or,eq] at step
    obtain ⟨z,zm,sub'⟩:=List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp step x xm) y ym)
    exact ⟨z,zm,fun i e=>sub_iff.mp sub' i (join_bound C xu yu (projected_member C cert al xm)
          (projected_member C cert bl ym) i e)⟩
  refine ⟨good,?_⟩
  change n≤29 → ∀t∈C.forb n,¬Contains C t (.node A B)
  intro ns t tm both
  have ck:=cert n ns
  by_cases small:n≤14
  · obtain ⟨x,xm,xu⟩:=good small
    simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
    have fail:=List.all_eq_true.mp (List.all_eq_true.mp ck.1.2 t tm) x xm
    have inc:sub t x.d=true:=sub_iff.mpr (fun i bit=>by obtain ⟨j,rfl,e⟩:=both i bit;exact xu j e)
    simp [inc] at fail
  · have al:a≤14:=by dsimp [n] at ns;omega
    have bl:b≤29:=by dsimp [n] at ns;omega
    obtain ⟨x,xm,xu⟩:=ha.1 al
    simp only [layer,ite_eq_right small] at ck
    have step:=List.all_eq_true.mp ck a mem
    simp only [nonzero,Bool.false_or,eq] at step
    obtain ⟨s,sm,inc⟩:=List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp step t tm) x xm)
    have nec:=forced_bound C xu (projected_member C cert al xm)
      (rs:=C.rules.filter (fun r=>t.testBit r.i)) (fun r hr=>(List.mem_filter.mp hr).1)
      (fun r hr=>contains_at C both r.i (List.mem_filter.mp hr).2)
    exact hb.2 bl s sm (fun i bit=>nec i (sub_iff.mp inc i bit))

theorem safe_all (cert:∀n≤29,layer C n=true) (base:Safe C .leaf) (H:Tree) : Safe C H := by
  induction H with
  | leaf=>exact base
  | node a b ha hb=>
    rcases le_total (leaves a) (leaves b) with h|h
    · exact safe_join C cert h ha hb
    have rev:=safe_join C cert h hb ha
    have eq:leaves (.node a b)=leaves (.node b a):=Nat.add_comm ..
    constructor
    · intro lim;obtain ⟨x,xm,xu⟩:=rev.1 (eq ▸ lim)
      exact ⟨x,eq ▸ xm,fun i e=>xu i (swap_emb.mp e)⟩
    · intro lim t m both
      apply rev.2 (eq ▸ lim) t (eq ▸ m)
      intro i bit;obtain ⟨j,v,e⟩:=both i bit
      exact ⟨j,v,swap_emb.mp e⟩

end UniversalHeight.ProfileCertificate
