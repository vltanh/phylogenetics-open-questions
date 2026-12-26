import RotationSpread

namespace ConditionalColless
open Finset

private theorem same_on_refinements {w : ℕ→ℕ} {D : Finset ℕ} (hD : D.Nonempty) :
    variance (Subsets.state w D)=0 ↔
      ∀ t u, Valid ∅ D t → Valid ∅ D u → colless w t=colless w u := by
  let g := Subsets.state w D
  have hd := card_pos.mpr hD
  have mass_pos : 0 < mass g := by rw [show mass g=Subsets.N D.card from Subsets.mass_state _ _ hd]; exact Subsets.N_pos hd
  change (0:ℚ)<(Fintype.card (Outcome g):ℚ) at mass_pos
  letI : Nonempty (Outcome g) := Fintype.card_pos_iff.mp (by exact_mod_cast mass_pos)
  rw [show variance (Subsets.state w D)=variance g from rfl,variance_zero_iff]
  constructor
  · intro same t u ht hu
    obtain ⟨x,hx⟩ := complete ∅ w D.card D (by omega) t ht
    obtain ⟨y,hy⟩ := complete ∅ w D.card D (by omega) u hu
    have es := (realizes ∅ w D.card D hd (by omega) x).2
    have fs := (realizes ∅ w D.card D hd (by omega) y).2
    exact (hx ▸ es.symm).trans ((same x y).trans (hy ▸ fs))
  · intro same x y
    obtain ⟨hx,es⟩ := realizes ∅ w D.card D hd (by omega) x
    obtain ⟨hy,fs⟩ := realizes ∅ w D.card D hd (by omega) y
    exact es.trans ((same _ _ hx hy).trans fs.symm)

private theorem weighted_three (D : Finset ℕ) (w : ℕ→ℕ) (t : Binary) (ht : Valid ∅ D t)
    (small : D.card≤3) (v : ℕ) (uniform : ∀ i∈D,w i=v) :
    colless w t = if D.card=3 then (v:ℚ) else 0 := by
  induction t generalizing D with
  | tip x => change D={x} at ht; simp [ht,colless]
  | fork l r il ir =>
    obtain ⟨A,root,hl,hr⟩ := ht
    obtain ⟨sub,na,nb,_⟩ := Finset.mem_filter.mp root
    have ad := mem_powerset.mp sub
    have ct := card_sdiff_add_card_eq_card ad
    have al := card_pos.mpr na; have bl := card_pos.mpr nb
    have sa := il A hl (by omega) (fun i hi => uniform i (ad hi))
    have sb := ir (D\A) hr (by omega) (fun i hi => uniform i (mem_sdiff.mp hi).1)
    have wt (T : Finset ℕ) (sub : T⊆D) : weight w T = (T.card:ℚ)*v := by
      unfold weight
      rw [sum_congr rfl (g:=fun _ => (v:ℚ)) (fun x hx => by rw [uniform x (sub hx)])]
      simp
    simp only [colless,valid_labels hl,valid_labels hr,wt _ ad,wt _ sdiff_subset,sa,sb]
    rcases (show (A.card=1 ∧ (D\A).card=1 ∧ D.card=2) ∨
        (A.card=1 ∧ (D\A).card=2 ∧ D.card=3) ∨
        (A.card=2 ∧ (D\A).card=1 ∧ D.card=3) by omega) with
      ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> simp [x,y,z] <;>
      first | rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℚ) v])]; ring
            | rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℚ) v])]; ring

private theorem isolated_triple {D : Finset ℕ} (w : ℕ→ℕ) (a b c : ℕ)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (set : D={a,b,c}) :
    ∃ t, Valid ∅ D t ∧ colless w t=|(w a:ℚ)-(w b+w c)|+|(w b:ℚ)-w c| := by
  let l := Binary.tip a; let m := Binary.tip b; let r := Binary.tip c
  have vl : Valid ∅ {a} l := rfl
  have vm : Valid ∅ {b} m := rfl
  have vr : Valid ∅ {c} r := rfl
  have dbc : Disjoint ({b} : Finset ℕ) {c} := by simp [bc,Ne.symm bc]
  have da : Disjoint ({a} : Finset ℕ) ({b} ∪ {c}) := by simp [ab,ac,Ne.symm ab,Ne.symm ac]
  have valid := valid_join vl (valid_join vm vr (singleton_nonempty _) (singleton_nonempty _) dbc)
    (singleton_nonempty _) ((singleton_nonempty b).mono subset_union_left) da
  refine ⟨joinByMin l (joinByMin m r),by simpa only [set,←Finset.insert_eq] using valid,?_⟩
  simp only [join_score,join_labels,l,m,r,labels,colless,weight,Finset.sum_union dbc,sum_singleton]
  ring

private theorem three_equal {a b c : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (same : |a-(b+c)|+|b-c|=|b-(a+c)|+|a-c| ∧
      |b-(a+c)|+|a-c|=|c-(a+b)|+|a-b|) : a=b ∧ b=c := by
  have sorted (x y z : ℚ) (pos : 0<x) (xy : x≤y) (yz : y≤z)
      (h : |x-(y+z)|+|y-z|=|y-(x+z)|+|x-z| ∧
        |y-(x+z)|+|x-z|=|z-(x+y)|+|x-y|) : x=y ∧ y=z := by
    obtain ⟨s1,s2,s3⟩ := ternary_scores _ _ _ pos xy yz
    rw [s1,s2,s3] at h; exact (ternary_equal_iff _ _ _ pos xy yz).1 h
  let F := fun x y z : ℚ => |x-(y+z)|+|y-z|
  have sym (x y z : ℚ) : F x z y = F x y z := by dsimp [F]; rw [add_comm z y,abs_sub_comm z y]
  change F a b c=F b a c ∧ F b a c=F c a b at same
  have sa := sym a b c
  have sb := sym b a c
  have sc := sym c a b
  have h1 := same.1
  have h2 := same.2
  rcases le_total a b with ab|ba <;> rcases le_total b c with bc|cb <;> rcases le_total a c with ac|ca
  all_goals first
    | exact sorted _ _ _ ha ab bc same
    | have e := sorted a c b ha ac cb (by change F a c b=F c a b ∧ F c a b=F b a c; constructor <;> linarith only [sa,sb,sc,h1,h2]); obtain ⟨h3,h4⟩ := e; constructor <;> linarith
    | have e := sorted c a b hc ca ab (by change F c a b=F a c b ∧ F a c b=F b c a; constructor <;> linarith only [sa,sb,sc,h1,h2]); obtain ⟨h3,h4⟩ := e; constructor <;> linarith
    | have e := sorted b a c hb ba ac (by change F b a c=F a b c ∧ F a b c=F c b a; constructor <;> linarith only [sa,sb,sc,h1,h2]); obtain ⟨h3,h4⟩ := e; constructor <;> linarith
    | have e := sorted b c a hb bc ca (by change F b c a=F c b a ∧ F c b a=F a b c; constructor <;> linarith only [sa,sb,sc,h1,h2]); obtain ⟨h3,h4⟩ := e; constructor <;> linarith
    | have e := sorted c b a hc cb ba (by change F c b a=F b c a ∧ F b c a=F a c b; constructor <;> linarith only [sa,sb,sc,h1,h2]); obtain ⟨h3,h4⟩ := e; constructor <;> linarith

theorem triple_variance_zero (D : Finset ℕ) (w : ℕ→ℕ) (three : D.card=3)
    (pos : ∀ i∈D,0<w i) : variance (Subsets.state w D)=0 ↔ ∃ v, ∀ i∈D,w i=v := by
  rw [same_on_refinements (card_pos.mp (by omega))]
  constructor
  · intro constant
    obtain ⟨a,b,c,ab,ac,bc,set⟩ := card_eq_three.mp three
    obtain ⟨t,h1,e1⟩ := isolated_triple w a b c ab ac bc set
    obtain ⟨u,h2,e2⟩ := isolated_triple (D:=D) w b a c ab.symm bc ac (by rw [set,Finset.insert_comm a b])
    obtain ⟨v,h3,e3⟩ := isolated_triple (D:=D) w c a b ac.symm bc.symm ab (by ext i; simp [set]; tauto)
    have e := three_equal (a:=(w a:ℚ)) (b:=(w b:ℚ)) (c:=(w c:ℚ))
      (by exact_mod_cast pos a (by simp [set])) (by exact_mod_cast pos b (by simp [set]))
      (by exact_mod_cast pos c (by simp [set])) (by rw [←e1,←e2,←e3]; exact ⟨constant t u h1 h2,constant u v h2 h3⟩)
    have eq1 : w a=w b := by exact_mod_cast e.1
    have eq2 : w b=w c := by exact_mod_cast e.2
    refine ⟨w c,fun i hi => ?_⟩
    simp only [set,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all
  · rintro ⟨v,same⟩ t u ht hu
    exact (weighted_three D w t ht (by omega) v same).trans (weighted_three D w u hu (by omega) v same).symm

/-- Complete local classification on actual PDA refinements. -/
theorem block_variance_zero (D : Finset ℕ) (w : ℕ→ℕ) (hd : 0<D.card)
    (pos : ∀ i∈D, 0<w i) :
    variance (Subsets.state w D)=0 ↔
      D.card≤2 ∨ (D.card=3 ∧ ∃ v, ∀ i∈D,w i=v) := by
  by_cases small : D.card≤2
  · have m := Subsets.mass_state w D hd
    have one : Subsets.N D.card=1 := by
      rcases (show D.card=1 ∨ D.card=2 by omega) with eq|eq <;> norm_num [eq,Subsets.N]
    rw [one] at m
    unfold mass at m
    have c : Fintype.card (Outcome (Subsets.state w D))=1 := by exact_mod_cast m
    letI : Subsingleton (Outcome (Subsets.state w D)) := Fintype.card_le_one_iff_subsingleton.mp c.le
    letI : Nonempty (Outcome (Subsets.state w D)) := Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun _ => Or.inl small,fun _ => variance_zero_iff _ |>.2 (fun x y => congrArg _ (Subsingleton.elim x y))⟩
  · by_cases three : D.card=3
    · rw [or_iff_right small, and_iff_right three]
      exact triple_variance_zero D w three pos
    · obtain ⟨_,_,_,_,_,_,positive,bound⟩ := large_block_variance D w (by omega) pos
      have ne : variance (Subsets.state w D)≠0 := by rintro eq; rw [eq,mul_zero] at bound; linarith
      simp [ne,small,three]

/-- Independent local resolutions have deterministic total score precisely
under the stated degree and weight conditions at every vertex. -/
theorem hierarchy_variance_zero (bs : List Subsets.Block)
    (pos : ∀ b∈bs, ∀ x∈b.children, 0 < b.weight x) :
    Subsets.var (Subsets.configScore bs)=0 ↔ ∀ b∈bs, b.children.card≤2 ∨
        (b.children.card=3 ∧ ∃ v, ∀ i∈b.children,b.weight i=v) := by
  let v := fun b : Subsets.Block => variance (Subsets.state b.weight b.children)
  have hsum (ls : List Subsets.Block) : Subsets.var (Subsets.configScore ls)=(ls.map v).sum := by
    rw [(Subsets.hierarchy_moments ls).2]
    congr 1
    apply List.map_congr_left
    intro b _
    exact (Subsets.state_variance b.children b.weight b.positive).symm
  have nonneg (b : Subsets.Block) : 0≤v b := by dsimp [v,variance,mass]; positivity
  rw [hsum]
  induction bs with
  | nil => simp
  | cons a bs ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons,forall_eq_or_imp]
    have hbs : 0≤(bs.map v).sum := List.sum_nonneg (by simpa using fun x (_ : x∈bs) => nonneg x)
    have both : v a+(bs.map v).sum=0 ↔ v a=0 ∧ (bs.map v).sum=0 := by
      have := nonneg a; constructor
      · intro e; constructor <;> linarith
      · rintro ⟨e,f⟩; rw [e,f,zero_add]
    exact both.trans (and_congr (block_variance_zero _ _ a.positive (pos a (by simp)))
      (ih (fun b hb => pos _ (List.mem_cons_of_mem _ hb))))

end ConditionalColless
