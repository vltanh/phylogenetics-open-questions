module

public import NelpRecognition.Table
public import NelpRecognition.Size
public import NelpRecognition.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open NelpRecognition.Metric NelpRecognition.Metric.Trace Finset
open scoped Classical

variable {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {u v : Vert n} {p q : Metric.WeightedPath n}

private theorem has_map (N : Network n m) (D : FullTreeCode m) :
    Displays N D ↔ ∃ p, pathsMap N p ∧ labelsCode p = D := by
  constructor
  · rintro ⟨p,h,c,e,f⟩
    refine ⟨p,⟨h,c⟩,Prod.ext ?_ ?_⟩
    · exact funext fun i => (e i).symm
    · exact funext fun i => funext fun j => (f i j).symm
  · rintro ⟨p,h,rfl⟩
    exact displayed_code h

theorem bounded_witness (hf : FunnelFree N) (hs : isSignature N S)
    (R : Finset (FullTreeCode m)) (sub : R ⊆ S) :
    ∃ E : Finset (Step n), E.card ≤ R.card * (m * (S.card * (m - 1) + 1)) ∧
      (∀ e ∈ E, e.2.1 ∈ alphabet S) ∧
      ∃ F : Finset (FullTreeCode m), R ⊆ F ∧ F ⊆ S ∧
        ∀ D, restrictedImage N (fun e => decide (e ∈ E)) D ↔ D ∈ F := by
  have all : exactImage (templates N) S (fun _ => true) := by
    intro D
    rw [← hs D,has_map]
    constructor
    · rintro ⟨_,⟨p,hp,e⟩,_⟩
      exact ⟨p,hp,(Prod.mk.inj e).2.symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,fun _ _ => rfl⟩
  have pick (D) : ∃ p : Fin m → Metric.WeightedPath n,
      D ∈ R → pathsMap N p ∧ labelsCode p = D := by
    by_cases e : D ∈ R
    · obtain ⟨p,h⟩ := (has_map N D).mp ((hs D).mpr (sub e))
      exact ⟨p,fun _ => h⟩
    exact ⟨fun _ => [],fun h => (e h).elim⟩
  choose P h using pick
  obtain ⟨size,vals⟩ := support_limit hf hs R P (fun D hd => (h D hd).1)
  obtain ⟨F,hf',hs',ok⟩ := trim_image _ _ R _ all (fun D => footprint (P D))
    (fun D hd => ⟨⟨P D,(h D hd).1,by rw [(h D hd).2]⟩,fun _ _ => rfl⟩)
  exact ⟨_,size,vals,F,hf',hs',fun D => (embedding_table ..).symm.trans (ok D)⟩

end NelpRecognition
