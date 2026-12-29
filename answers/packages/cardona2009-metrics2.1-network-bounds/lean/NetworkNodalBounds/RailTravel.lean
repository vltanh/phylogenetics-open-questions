module

public import NetworkNodalBounds.RailCosts

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


theorem simple_path {G : Network n} (v : G.Vertex) : G.IsPath v v [v] :=
  ⟨rfl,rfl,by simp⟩

theorem edge_path {G : Network n} {u v : G.Vertex} (h : G.arc u v = true) :
    G.IsPath u v [u,v] := ⟨rfl,rfl,by simp [h]⟩

theorem path_lower (hn : 3 ≤ n) {t : List (familyNetwork p).Vertex}
    (ht : (familyNetwork p).IsPath x (tip j) t) : sees x j ∧ cost x j + 1 ≤ t.length := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp ht.1
  induction l generalizing x with
  | nil =>
    rw [show x = tip j from Option.some.inj ht.2.1]
    exact ⟨rfl,le_rfl⟩
  | cons a l ih =>
    have hc := List.isChain_cons_cons.mp ht.chain
    obtain ⟨hs,hc'⟩ := ih (x:=a) ⟨rfl,ht.2.1,(chain_iff _).mp hc.2⟩
    obtain ⟨hx,hx'⟩ := lower hn (x:=x) (y:=a) hc.1 hs
    exact ⟨hx,by change cost x j + 1 ≤ (a::l).length + 1;omega⟩

theorem path_exact (hn : 3 ≤ n) (h : sees x j) :
    ∃ t, (familyNetwork p).IsPath x (tip j) t ∧ cost x j + 1 = t.length := by
  induction x using (measure (fun v => cost v j)).wf.induction with
  | h x ih =>
    by_cases he : x = tip j
    · rw [he]
      exact ⟨_,simple_path _,rfl⟩
    obtain ⟨y,a,hy,e⟩ := next hn h he
    obtain ⟨t,ht,hl⟩ := ih y (show cost y j < cost x j by omega) hy
    obtain ⟨r,hr,hrl,_⟩ := path_join
      (edge_path (G:=familyNetwork p) (u:=x) (v:=y) a) ht
    exact ⟨r,hr,by change r.length + 1 = 2 + t.length at hrl; omega⟩

theorem reaches_iff (hn : 3 ≤ n) {x : FamilyVertex n} {i : Fin n} :
    (familyNetwork p).Reaches x (tip i) ↔ sees x i := by
  constructor
  · rintro ⟨t,ht⟩;exact (path_lower p hn ht).1
  intro h
  obtain ⟨t,ht,_⟩ := path_exact p hn h
  exact ⟨t,ht⟩

theorem split_at (hn : 3 ≤ n) (h : (familyNetwork p).IsLCSA i j x) :
    (familyNetwork p).split i j = cost x (p i) := by
  apply Nat.le_antisymm
  · obtain ⟨t,ht,hl⟩ := path_exact p hn ((reaches_iff p hn (i:=p i)).mp h.1.1)
    unfold Network.split
    exact Nat.sInf_le (show cost x (p i) ∈ {d : ℕ | ∃ u t,
      (familyNetwork p).IsLCSA i j u ∧ (familyNetwork p).IsPath u
        ((familyNetwork p).label i) t ∧ d = t.length - 1} from ⟨x,t,h,ht,by omega⟩)
  obtain ⟨u,t,hu,ht,e⟩ := split_entry (valid p hn) i j
  have eq : u = x := reaches_antisymm (valid p hn) (h.2 _ hu.1) (hu.2 _ h.1)
  subst u
  have := (path_lower p hn (j:=p i) ht).2
  omega


end Family

end NetworkNodalBoundsChallenge
