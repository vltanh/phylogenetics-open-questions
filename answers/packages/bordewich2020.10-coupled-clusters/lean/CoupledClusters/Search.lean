module

public import CoupledClusters.Decode

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

variable {H : Host} {ans : Bool} {out : List Bool}

/-- `thm:index` A choice of bounded-width hosts exists on every feasible relaxation. -/
theorem Proof.index_exists : ∃ select, indexed select := by
  have ex (P : Profile) (k : ℕ) : ∃ H, good P → SeparatelyFeasible P k →
      ValidHost P k H ∧ width P H ≤ 2^k*(k+2)-1+(coupled P).card := by
    by_cases h : good P ∧ SeparatelyFeasible P k
    · obtain ⟨H,m,w⟩ := Proof.host_bound h.1 h.2
      refine ⟨H,fun _ _ => ⟨m,?_⟩⟩
      have e : ∃ q, WidthAtMost (hostVertices P H) (hostEdges P H) q := ⟨_,w⟩
      rw [width,dite_eq_left e]
      exact Nat.find_min' _ w
    exact ⟨⟨[],fun _ => (0,.inr 0),fun _ => 0⟩,fun x y => (h ⟨x,y⟩).elim⟩
  exact ⟨fun P k => (ex P k).choose,fun P k => (ex P k).choose_spec⟩

lemma decoded_equiv (hp : good P) (ok : ValidHost P k H) (r : ℕ) :
    Feasible P r ↔ Feasible (decoded P H) r := by
  have d := (Proof.read_host hp ok).2
  constructor
  · rintro ⟨N,n,c,h⟩
    exact ⟨N,n,c,(d _).mp h⟩
  rintro ⟨N,n,c,h⟩
  exact ⟨N,n,c,(d _).mpr h⟩

/-- `thm:search` Every host search admits an answer and every accepted output is optimal. -/
theorem Proof.search {P : Profile} {H : Host} {k : ℕ} (hp : good P)
    (ok : SeparatelyFeasible P k → ValidHost P k H) :
    (∃ ans out, searchAnswer P k H ans out) ∧
    (∀ ans out, searchAnswer P k H ans out → answerSpec P k ans out) := by
  by_cases sep : SeparatelyFeasible P k
  · have h := ok sep
    have g := (Proof.read_host hp h).1
    have e : Feasible P k ↔ ∃ K, wins (decoded P H) k K :=
      (decoded_equiv hp h k).trans (Proof.assembly_iff g)
    constructor
    · by_cases yes : ∃ K, wins (decoded P H) k K
      · let possible := (range (k+1)).filter (fun r =>
          ∃ K, wins (decoded P H) k K ∧ K.rank = r)
        have mem {K} (h : wins (decoded P H) k K) : K.rank ∈ possible :=
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.1),K,h,rfl⟩
        obtain ⟨J,j⟩ := yes
        obtain ⟨r,m,l⟩ := exists_min_image possible id ⟨_,mem j⟩
        obtain ⟨K,w,rfl⟩ := (mem_filter.mp m).2
        obtain ⟨N,n,c,d⟩ := Proof.assemble g w.2
        exact ⟨true,encodeNet N,by
          rw [searchAnswer,ite_eq_left sep]
          exact ⟨iff_of_true rfl ⟨K,w⟩,fun _ => ⟨K,N,w,fun _ t => l _ (mem t),n,d,c,rfl⟩⟩⟩
      exact ⟨false,[],by simp [searchAnswer,sep,yes]⟩
    intro ans out p
    rw [searchAnswer,ite_eq_left sep] at p
    refine ⟨p.1.trans e.symm,?_⟩
    intro a
    obtain ⟨K,N,w,min,n,d,c,eq⟩ := p.2 a
    refine ⟨N,n,((Proof.read_host hp h).2 _).mpr d,c.trans w.1,?_,eq⟩
    intro r hr
    by_cases le : r ≤ k
    · obtain ⟨J,m,j⟩ := (Proof.assembly_iff g).mp ((decoded_equiv hp h r).mp hr)
      exact c.trans ((min J ⟨m.trans le,j⟩).trans m)
    exact c.trans (w.1.trans (le_of_not_ge le))
  have no := mt (Proof.cluster_relaxation hp) sep
  refine ⟨⟨false,[],by simp [searchAnswer,sep]⟩,?_⟩
  intro ans out p
  rw [searchAnswer,ite_eq_right sep] at p
  simp [answerSpec,p,no]

lemma packed_answer (hp : good P) (near : 2 ^ k - 1 ≤ (anchors P).card)
    (ok : (anchors P).card ≤ 2 ^ k ∧ good (packed P))
    (p : answerSpec (packed P) k ans out) : answerSpec P k ans out := by
  have e := Proof.packing hp near (le_refl k)
  refine ⟨p.1.trans ⟨fun h => e.mpr ⟨ok.1,ok.2,h⟩,fun h => (e.mp h).2.2⟩,?_⟩
  intro a
  obtain ⟨N,n,h,c,min,m⟩ := p.2 a
  refine ⟨N,n,packed_display h,c,?_,m⟩
  intro r hr
  by_cases le : r ≤ k
  · exact min r ((Proof.packing hp near le).mp hr).2.2
  exact c.trans (le_of_not_ge le)

end
end CoupledClustersChallenge
