import CompatibleEdges.Moves

universe u v w z
namespace CompatibleEdges

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [Fintype I] [DecidableEq I]
variable (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)

/- The simultaneous induction below aligns the local cell at a root and then
   aligns each child subtree. Its only boundary hypothesis is equality of
   actual incoming colours, supplied by the parent-edge matching equations. -/
mutual
  theorem connectT (t : Tree L) (a b : I → TConfig A t)
      (ha : ∀ i, ValidT cin cout allowed t (a i))
      (hb : ∀ i, ValidT cin cout allowed t (b i))
      (hm : MarginsT t a b)
      (hc : ∀ i, cin (root (a i)) = cin (root (b i))) :
      ∃ k ≤ tNodes t * (Fintype.card I - 1), TReach cin t a b k := by
    cases t with
    | node l f =>
      obtain ⟨σ, hσ⟩ := hm.1
      have hcin : ∀ i, cin (root (a (σ i))) = cin (root (a i)) := by
        intro i
        exact (congrArg cin (hσ i)).trans (hc i).symm
      obtain ⟨k₀, hk₀, hr₀⟩ := realize_permutation cin a σ hcin
      have hmf : MarginsF f (fun i => (a (σ i)).2) (fun i => (b i).2) :=
        marginsF_trans f (marginsF_symm f (marginsF_reindex f (fun i => (a i).2) σ)) hm.2
      have hcf : ∀ i, colors cin f (a (σ i)).2 = colors cin f (b i).2 := by
        intro i
        exact (ha (σ i)).2.2 |>.trans ((congrArg cout (hσ i)).trans (hb i).2.2.symm)
      obtain ⟨k₁, hk₁, hr₁⟩ := connectF cin cout allowed f
        (fun i => (a (σ i)).2) (fun i => (b i).2)
        (fun i => (ha (σ i)).2.1) (fun i => (hb i).2.1) hmf hcf
      have he : (fun i => a (σ i)) = (fun i => ((b i).1, (a (σ i)).2)) := by
        funext i
        exact Prod.ext (hσ i) rfl
      have hd : TReach cin (.node l f) (fun i => a (σ i)) b k₁ := by
        rw [he]
        exact TReach.below (cin := cin) (fun i => (b i).1) hr₁
      refine ⟨k₀ + k₁, ?_, TReach.trans hr₀ hd⟩
      simp only [tNodes]
      nlinarith
  theorem connectF (f : Forest L) (a b : I → FConfig A f)
      (ha : ∀ i, ValidF cin cout allowed f (a i))
      (hb : ∀ i, ValidF cin cout allowed f (b i))
      (hm : MarginsF f a b)
      (hc : ∀ i, colors cin f (a i) = colors cin f (b i)) :
      ∃ k ≤ fNodes f * (Fintype.card I - 1), FReach cin f a b k := by
    cases f with
    | nil => exact ⟨0, by simp [fNodes], FReach.nil (cin := cin) a b⟩
    | cons t f =>
      have hhead : ∀ i, cin (root (a i).1) = cin (root (b i).1) :=
        fun i => (List.cons.inj (hc i)).1
      have htail : ∀ i, colors cin f (a i).2 = colors cin f (b i).2 :=
        fun i => (List.cons.inj (hc i)).2
      obtain ⟨k₀, hk₀, hr₀⟩ := connectT cin cout allowed t
        (fun i => (a i).1) (fun i => (b i).1)
        (fun i => (ha i).1) (fun i => (hb i).1) hm.1 hhead
      obtain ⟨k₁, hk₁, hr₁⟩ := connectF cin cout allowed f
        (fun i => (a i).2) (fun i => (b i).2)
        (fun i => (ha i).2) (fun i => (hb i).2) hm.2 htail
      refine ⟨k₀ + k₁, ?_, FReach.cons hr₀ hr₁⟩
      simp only [fNodes]
      nlinarith
end

/-- Main finite certificate theorem. Equal vertex-cell marginals are equivalent
to a certificate with at most (number of non-root vertices) times (rows minus one)
two-row subtree swaps. The first whole-table reordering costs no edge move. -/
theorem tree_margin_iff_certificate (t : Tree L) (a b : I → TConfig A t)
    (ha : ∀ i, ValidT cin cout allowed t (a i))
    (hb : ∀ i, ValidT cin cout allowed t (b i)) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate cin t a b k := by
  cases t with
  | node l f =>
    constructor
    · intro hm
      obtain ⟨σ, hσ⟩ := hm.1
      have hmf : MarginsF f (fun i => (a (σ i)).2) (fun i => (b i).2) :=
        marginsF_trans f (marginsF_symm f (marginsF_reindex f (fun i => (a i).2) σ)) hm.2
      have hcf : ∀ i, colors cin f (a (σ i)).2 = colors cin f (b i).2 := by
        intro i
        exact (ha (σ i)).2.2 |>.trans ((congrArg cout (hσ i)).trans (hb i).2.2.symm)
      obtain ⟨k, hk, hr⟩ := connectF cin cout allowed f
        (fun i => (a (σ i)).2) (fun i => (b i).2)
        (fun i => (ha (σ i)).2.1) (fun i => (hb i).2.1) hmf hcf
      exact ⟨k, by simpa [tNodes] using hk, σ, hσ, hr⟩
    · rintro ⟨k, _, σ, hσ, hr⟩
      exact ⟨⟨σ, hσ⟩,
        marginsF_trans f (marginsF_reindex f (fun i => (a i).2) σ) (reachF_margins cin hr)⟩

end CompatibleEdges
