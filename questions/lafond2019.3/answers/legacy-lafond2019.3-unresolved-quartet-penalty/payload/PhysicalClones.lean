module
public import RankReduction

@[expose] public section
namespace QuartetPenalty
open Finset

def withinBase (s M:ℕ) (F p:ℚ) := (s:ℚ)*(pairs M).card*(2*p*F)

def expanded {n M:ℕ} (F p b:ℚ) (d:Fin n→Fin n→ℚ) (a:Fin (n*n)→Fin M→ℤ) (v:Fin n→ℤ) :=
    (∑x:Fin n,∑j:Fin (n*n),∑c:Fin M,price F p (adjust (flag n x) j.val) (v x) (a j c))+
    (∑e∈pairs (n*n),∑c:Fin M,∑c':Fin M,price F p b (a e.1 c) (a e.2 c'))+
    (∑j:Fin (n*n),∑e∈pairs M,price F p 0 (a j e.1) (a j e.2))+
    itemPrice F p d v

theorem expanded_lumped {n M:ℕ} (F p b:ℚ) (d:Fin n→Fin n→ℚ) (a:Fin (n*n)→ℤ) (v:Fin n→ℤ) :
    expanded (M:=M) F p b d (fun j _=>a j) v =withinBase (n*n) M F p+grouped F p b M d a v := by
  unfold expanded withinBase grouped slotCost anchorPrice
  have eq (x:Fin n): (∑j:Fin (n*n),∑_:Fin M,price F p (adjust (flag n x) j.val) (v x) (a j))=
      M*(∑j:Fin (n*n),price F p (adjust (flag n x) j.val) (v x) (a j)):=by simp [mul_sum]
  simp only [eq,←mul_sum]
  have eq2 (e:Fin (n*n)×Fin (n*n)):(∑_:Fin M,∑_:Fin M,price F p b (a e.1) (a e.2))=
      (M:ℚ)^2*price F p b (a e.1) (a e.2):=by simp;ring
  simp only [eq2,←mul_sum]
  simp [price];ring

theorem expanded_normalize {n M:ℕ} (hM:0<M) (F p b:ℚ) (low:2*p*F≤F)
    (d:Fin n→Fin n→ℚ) (a:Fin (n*n)→Fin M→ℤ) (v:Fin n→ℤ) :
    ∃u:Fin (n*n)→ℤ,withinBase (n*n) M F p+grouped F p b M d u v≤expanded F p b d a v := by
  let : NeZero M:=⟨Nat.ne_of_gt hM⟩
  let unary (j:Fin (n*n)) (c:Fin M):=∑x:Fin n,price F p (adjust (flag n x) j.val) (v x) (a j c)
  let binary (j k:Fin (n*n)) (c c':Fin M):=price F p b (a j c) (a k c')
  obtain ⟨f,le⟩:=lump_clones (S:=Fin (n*n)) (C:=Fin M) (pairs (n*n))
    (fun e he=>ne_of_lt (mem_filter.mp he).2) unary binary
  refine ⟨fun j=>a j (f j),?_⟩
  simp only [Fintype.card_fin,unary,binary] at le
  have regroup (g:Fin (n*n)→Fin M→Fin n→ℚ):
    (∑j,∑c,∑x,g j c x)=∑x,∑j,∑c,g j c x:=by
      calc
        _=∑j,∑x,∑c,g j c x:=sum_congr rfl (fun j _=>sum_comm)
        _=_:=sum_comm
  rw [regroup,sum_comm (f:=fun j x=>price F p (adjust (flag n x) j.val) (v x) (a j (f j)))] at le
  have within (j:Fin (n*n)) (e:Fin M×Fin M):2*p*F≤price F p 0 (a j e.1) (a j e.2):=by
    unfold price;split_ifs <;> simp_all
  have bounded:=sum_le_sum (s:=univ) (fun j _=>sum_le_sum (s:=pairs M) (fun e _=>within j e))
  simp at bounded
  unfold withinBase grouped anchorPrice slotCost expanded
  push_cast;linarith only [le,bounded]

/-- Exact decision equivalence for literal arbitrary weak ranks of all cloned
items, at the calibrated half-profile score (each refined ballot is doubled). -/
theorem physical_threshold {n m M:ℕ} (F p b K:ℚ) (votes:Fin m→Equiv.Perm (Fin n))
    (hp:0≤p) (hP:p≤1) (low:2*p*F≤F) (large:(n*n:ℕ)≤F) (hm:(m:ℚ)≤F)
    (room:(n*n:ℕ)+1 ≤ F-2*p*F) (rev:1≤2*b) (tie:1≤2*p*F-(F-b))
    (positive:0<M) (dominates:2*F*n*(n*n:ℕ)+2*F*(pairs n).card<M) :
    (∃a v,expanded (M:=M) F p b (ballotMargin votes) a v≤withinBase (n*n) M F p+
      (overhead n F p b M+(pairs n).card*(F-m)+2*K)) ↔ ∃ord,mistakes votes ord≤K := by
  rw [←grouped_threshold F p b M K votes hp hP large hm room rev tie (by exact_mod_cast positive) dominates]
  constructor
  · rintro ⟨a,v,le⟩;obtain ⟨u,better⟩:=expanded_normalize positive F p b low _ a v
    exact ⟨u,v,by linarith only [le,better]⟩
  · rintro ⟨u,v,le⟩;refine ⟨fun j _=>u j,v,?_⟩;rw [expanded_lumped];linarith

end QuartetPenalty
