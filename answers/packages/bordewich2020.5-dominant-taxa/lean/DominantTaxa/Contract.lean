module
public import DominantTaxa.Graft
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {A : Nodes} {J : ℕ → ℕ}

theorem Dense.on (m : Dense P X) (s : Y ⊆ X) : Dense P Y :=
  ⟨fun _ i _ j _ k => m.1 _ (s i) _ (s j) _ (s k),
    fun _ i _ j _ k => m.2.1 _ (s i) _ (s j) _ (s k),
    fun _ i _ j _ k => m.2.2 _ (s i) _ (s j) _ (s k)⟩

theorem Bridge.fits (t : Bridge V W E F r (L x) s)
    (p : Loose V E r (insert x A) L) (q : Loose W F s B J)
    (g : realizes V E r (insert x A) L P) (y : realizes W F s B J P)
    (h : Dense P X) (u : A ∪ B ⊆ X) (v : SN P X B) (w : Represents P X B x) :
    realizes (V ∪ W) (attach E F (L x) s) r (A ∪ B) (graft B L J) P := by
  intro a i b j c l obs
  have other {z} (m : z ∈ A ∪ B) (o : z ∉ B) : z ∈ X \ B := mem_sdiff.mpr ⟨u m,o⟩
  have top {z} (m : z ∈ A ∪ B) (o : z ∉ B) : z ∈ insert x A :=
    mem_insert_of_mem ((mem_union.mp m).resolve_right o)
  have lift (z) (m : z ∈ A ∪ B) : replaceLabel B x z ∈ insert x A := by
    unfold replaceLabel
    split
    · exact mem_insert_self _ _
    next e => exact top m e
  have outer (e : P (replaceLabel B x a) (replaceLabel B x b) (replaceLabel B x c)) :=
    t.outer p q i j l (g _ (lift _ i) _ (lift _ j) _ (lift _ l) e)
  by_cases ac : a ∈ B
  · by_cases bc : b ∈ B
    · by_cases cc : c ∈ B
      · obtain ⟨z,H,h,m,n,o⟩ := y a ac b bc c cc obs
        obtain ⟨K,k,_,f⟩ := t.below h
        simp only [graft,ite_eq_left ac,ite_eq_left bc,ite_eq_left cc]
        exact ⟨_,K,k,(f _ (q.sinks _ ac).1).mpr m,(f _ (q.sinks _ bc).1).mpr n,
          fun g => o ((f _ (q.sinks _ cc).1).mp g)⟩
      simp only [graft,ite_eq_left ac,ite_eq_left bc,ite_eq_right cc]
      exact t.inside (q.sinks _ ac).1 (q.sinks _ bc).1 (p.sinks _ (top l cc)).1
    by_cases cc : c ∈ B
    · exact (v.2.2 _ ac _ cc _ (other j bc) obs).elim
    apply outer
    simpa [replaceLabel,ac,bc,cc] using (w.2 a ac b (other j bc) c (other l cc)).1 obs
  by_cases bc : b ∈ B
  · have e := (h.1 a (u i) b (u j) c (u l)).mp obs
    by_cases cc : c ∈ B
    · exact (v.2.2 _ bc _ cc _ (other i ac) e).elim
    apply outer
    have y' := (w.2 b bc a (other i ac) c (other l cc)).1 e
    simpa [replaceLabel,ac,bc,cc] using (h.1 x (v.2.1 w.1) a (u i) c (u l)).mp y'
  apply outer
  by_cases cc : c ∈ B
  · simpa [replaceLabel,ac,bc,cc] using (w.2 c cc a (other i ac) b (other j bc)).2 obs
  simpa [replaceLabel,ac,bc,cc] using obs

theorem feasible.expand (p : feasible k P (insert x A)) (q : feasible k P B)
    (d : Disjoint A B) (h : Dense P X) (u : A ∪ B ⊆ X) (v : SN P X B)
    (w : Represents P X B x) : feasible k P (A ∪ B) := by
  by_cases z : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp z,empty_union]
    exact q
  obtain ⟨a,i⟩ := z
  have ne : a ≠ x := fun e => disjoint_left.mp d i (e.symm ▸ w.1)
  have n : 1 < (insert x A).card :=
    one_lt_card.mpr ⟨a,mem_insert_of_mem i,x,mem_insert_self _ _,ne⟩
  by_cases m : 1 < B.card
  case neg =>
    have y : B = {x} := by
      ext j
      exact ⟨fun h => mem_singleton.mpr (card_le_one.mp (by omega : B.card ≤ 1) _ h _ w.1),
        fun h => (mem_singleton.mp h).symm ▸ w.1⟩
    rw [y,union_singleton]
    exact p
  obtain ⟨V,E,r,L,l,c,g⟩ := p.model n
  have nz : V.Nonempty := ⟨_,l.root⟩
  obtain ⟨W,F,s,J,t,b,y,above⟩ := (q.model m).above (V.max' nz + 1)
  have j : Bridge V W E F r (L x) s := by
    refine ⟨l.toRooted,t.toRooted,(l.sinks _ (mem_insert_self _ _)).1,?_⟩
    intro i p j m
    have := le_max' V _ p
    have := above _ m
    omega
  exact model.feasible ⟨_,_,_,_,j.loose x l t d w.1,j.level c b,j.fits l t g y h u v w⟩

end DominantTaxa
