module
public import PrimeDeletion

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The active prefixes of the chains. Positions are numbered from one. -/
def chains (r : State V) : Finset (V×ℕ) :=
  univ.biUnion fun i => (Icc 1 (r i)).image fun k => (i,k)

@[simp] theorem mem_chains (r : State V) (i : V) (k : ℕ) :
    (i,k)∈chains r ↔ 0<k ∧ k≤r i := by simp [chains]; omega

def blowArc (port : V→V→ℕ) (a b : V×ℕ) : Prop :=
  (a.1=b.1 ∧ b.2=a.2+1) ∨ (0<port a.1 b.1 ∧ port a.1 b.1=a.2 ∧ b.2=1)

omit [Fintype V] [DecidableEq V] in
theorem blow_irrefl (port : V→V→ℕ) (diag : ∀ i,port i i=0) (u : V×ℕ) : ¬blowArc port u u := by
  simp [blowArc,diag]

theorem erase_top (r : State V) (i : V) :
    (chains r).erase (i,r i)=chains (dec r i) := by
  ext ⟨j,k⟩
  simp only [mem_erase,mem_chains]
  by_cases same : j=i
  · subst j; simp [dec]; omega
  · simp [dec,same]

theorem terminal_blow (port : V→V→ℕ) (S : Finset V) (r : State V) (active : ∀j,j∈S ↔ 0<r j)
    (i : V) (k : ℕ) (haveK : (i,k)∈chains r) :
    terminal (blowArc port) (chains r) (i,k) ↔ k=r i ∧ allowed port S i k := by
  obtain ⟨hk,le⟩ := (mem_chains r i k).mp haveK
  constructor
  · intro last
    have eq : k = r i := by
      by_contra h
      have next := last (i,k+1) ((mem_chains _ _ _).mpr ⟨by omega,by omega⟩)
      exact next (Or.inl ⟨rfl,rfl⟩)
    refine ⟨eq,hk,?_⟩
    intro j hj hit
    have one : (j,1)∈chains r := (mem_chains _ _ _).mpr ⟨by decide,(active j).mp hj⟩
    exact last (j,1) one (Or.inr ⟨by simpa [hit] using hk,hit,rfl⟩)
  · rintro ⟨rfl,_,avoid⟩ ⟨j,t⟩ mem (⟨h,ht⟩|⟨_,hit,ht⟩)
    · have size := ((mem_chains _ _ _).mp mem).2
      change i=j at h
      change t = r i+1 at ht
      subst j; omega
    · exact avoid j ((active j).mpr (by have := (mem_chains _ _ _).mp mem; omega)) hit

def chainCount (p : ℕ) (port : V→V→ℕ) (r : State V) : ZMod p :=
  ((words (blowArc port) (chains r)).card : ℕ)

theorem literal_chain_equation (p : ℕ) (port : V→V→ℕ) (diag : ∀ i,port i i=0) :
    ChainEquation p port (chainCount p port) := by
  intro S nonempty r active _
  have ne : (chains r).Nonempty := by
    obtain ⟨u,hu⟩ := nonempty
    exact ⟨(u,1),(mem_chains _ _ _).mpr ⟨by decide,(active u).mp hu⟩⟩
  let T := S.filter fun i => allowed port S i (r i)
  have exact_set : (chains r).filter (terminal (blowArc port) (chains r)) =
      T.image (fun i => (i,r i)) := by
    ext ⟨i,k⟩
    simp only [T,mem_filter,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨h,term⟩
      obtain ⟨eq,ok⟩ := (terminal_blow port S r active i k h).mp term
      subst k
      exact ⟨i,⟨(active i).mpr ok.1,ok⟩,rfl,rfl⟩
    · rintro ⟨j,⟨_,ok⟩,rfl,rfl⟩
      have h := (mem_chains _ _ _).mpr ⟨ok.1,le_rfl⟩
      exact ⟨h,(terminal_blow port S r active _ _ h).mpr ⟨rfl,ok⟩⟩
  unfold chainCount
  rw [count_remove _ (blow_irrefl port diag) _ ne,←Finset.sum_filter,exact_set,Finset.sum_image]
  · simp only [erase_top,Nat.cast_sum,T,sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  · intro a _ b _ eq
    exact (Prod.mk.inj eq).1

/-- Modular equality for actual finite lists of topological orders in the
p-chain blowup and the original graph. Zero port means no arc. -/
theorem blowup_congruence (p : ℕ) (hp : p.Prime) (port : V→V→ℕ)
    (small : ∀ i j,port i j≤p) (diag : ∀ i,port i i=0) (S : Finset V) :
    (words (blowArc port) (chains (full S p))).card ≡ (words (live port) S).card [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change chainCount p port (full S p) = _
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · rw [block_cancellation p hp port small _ (literal_chain_equation p port diag) S ne,
        count_remove _ (by intro i; simp [live,diag]) S ne,Nat.cast_sum]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp [ih _ (erase_ssubset hi)]
    · have emp : S=∅ := not_nonempty_iff_eq_empty.mp ne
      subst S
      have empty : chains (full (∅ : Finset V) p) = ∅ := by
        ext ⟨i,k⟩
        simp [full]; omega
      simp [chainCount,empty,words_empty]

end NetworkRankings
