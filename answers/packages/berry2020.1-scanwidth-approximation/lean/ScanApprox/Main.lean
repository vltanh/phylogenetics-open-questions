module

public import ScanApprox.Defs

@[expose] public section

namespace ScanApprox

variable {n : ℕ}

open Relation

private def suffix (σ : Order n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => σ v ≤ σ u

private noncomputable def component (E : Arcs n) (S : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact S.filter fun u => InComponent E S v u

private theorem mem_suffix {σ : Order n} {u v : Fin n} :
    u ∈ suffix σ v ↔ σ v ≤ σ u := by
  simp [suffix]

private theorem component_symm {E : Arcs n} {S : Finset (Fin n)} {u v : Fin n}
    (h : InComponent E S u v) : InComponent E S v u := by
  obtain ⟨hu, hv, path⟩ := h
  refine ⟨hv, hu, ?_⟩
  clear hu hv
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.head ⟨edge.2.1, edge.1, edge.2.2.symm⟩

private theorem component_trans {E : Arcs n} {S : Finset (Fin n)} {u v w : Fin n}
    (h : InComponent E S u v) (h' : InComponent E S v w) : InComponent E S u w :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

private theorem component_mono {E : Arcs n} {S S' : Finset (Fin n)} {u v : Fin n}
    (hsub : S ⊆ S') (h : InComponent E S u v) : InComponent E S' u v := by
  obtain ⟨hu, hw, path⟩ := h
  refine ⟨hsub hu, hsub hw, ?_⟩
  clear hw
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨hsub e.1, hsub e.2.1, e.2.2⟩

private theorem mem_component {E : Arcs n} {S : Finset (Fin n)} {v u : Fin n} :
    u ∈ component E S v ↔ InComponent E S v u := by
  classical
  simp only [component, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

private theorem component_connected (E : Arcs n) (S : Finset (Fin n)) (v : Fin n) :
    Connected E (component E S v) := by
  have inside (w : Fin n) (h : InComponent E S v w) :
      InComponent E (component E S v) v w := by
    have hv : v ∈ component E S v := mem_component.mpr ⟨h.1, h.1, .refl⟩
    refine ⟨hv, mem_component.mpr h, ?_⟩
    obtain ⟨hvS, hwS, path⟩ := h
    clear hwS
    induction path with
    | refl => exact .refl
    | tail path edge ih =>
      exact ih.tail ⟨mem_component.mpr ⟨hvS, edge.1, path⟩,
        mem_component.mpr ⟨hvS, edge.2.1, path.tail edge⟩, edge.2.2⟩
  intro u hu w hw
  exact component_trans (component_symm (inside u (mem_component.mp hu)))
    (inside w (mem_component.mp hw))

private noncomputable def scanTree (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (σ : Order n) (hσ : Topological E σ) :
    TreeExtension E where
  root := σ.symm ⟨0, hn⟩
  anc u v := InComponent E (suffix σ u) u v
  refl v := ⟨mem_suffix.mpr le_rfl, mem_suffix.mpr le_rfl, .refl⟩
  antisymm h h' := σ.injective (le_antisymm (mem_suffix.mp h.2.1) (mem_suffix.mp h'.2.1))
  trans h h' :=
    component_trans h (component_mono
      (fun _ hw => mem_suffix.mpr ((mem_suffix.mp h.2.1).trans (mem_suffix.mp hw))) h')
  fromRoot v := by
    have hfull : suffix σ (σ.symm ⟨0, hn⟩) = Finset.univ := by
      ext w
      simp [suffix]
      exact Nat.zero_le _
    rw [hfull]
    exact hconn _ (Finset.mem_univ _) _ (Finset.mem_univ _)
  comparable := by
    intro u v w hu hv
    rcases le_total (σ u) (σ v) with huv | hvu
    · exact Or.inl (component_trans hu (component_mono
        (fun _ hx => mem_suffix.mpr (huv.trans (mem_suffix.mp hx))) (component_symm hv)))
    · exact Or.inr (component_trans hv (component_mono
        (fun _ hx => mem_suffix.mpr (hvu.trans (mem_suffix.mp hx))) (component_symm hu)))
  respectArc := by
    intro u v huv
    have hlt := hσ u v huv
    have hu : u ∈ suffix σ u := mem_suffix.mpr le_rfl
    have hv : v ∈ suffix σ u := mem_suffix.mpr hlt.le
    exact ⟨⟨hu, hv, .single ⟨hu, hv, Or.inl huv⟩⟩, fun heq => hlt.ne (congrArg σ heq)⟩

theorem canonical_extension_from_order (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (σ : Order n) (hσ : Topological E σ) :
    ∃ T : TreeExtension E, Canonical T ∧ TreeWidth T = OrderScanwidth E σ := by
  classical
  let T := scanTree E hn hconn σ hσ
  have hDesc (v : Fin n) :
      Descendants T v = component E (suffix σ v) v := by
    ext w
    simp only [Descendants, Finset.mem_filter, Finset.mem_univ, true_and, mem_component]
    rfl
  exact ⟨T, fun v => hDesc v ▸ component_connected E (suffix σ v) v, by
    simp only [TreeWidth, hDesc]
    rfl⟩

theorem order_scanwidth_le_cutwidth (E : Arcs n) (σ : Order n) :
    OrderScanwidth E σ ≤ OrderCutwidth E σ := by
  classical
  apply Finset.sup_le
  intro v hv
  refine le_trans ?_ (Finset.le_sup (f := fun w => Boundary E (suffix σ w)) hv)
  apply Finset.card_le_card
  intro e he
  have he' := Finset.mem_filter.mp he
  have hhead := mem_component.mp he'.2.2
  refine Finset.mem_filter.mpr ⟨he'.1, ?_, hhead.2.1⟩
  intro htail
  apply he'.2.1
  apply mem_component.mpr
  exact component_trans hhead ⟨hhead.2.1, htail, .single ⟨hhead.2.1, htail, Or.inr he'.1⟩⟩

theorem scanwidth_le_directedCutwidth (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (hdag : ∃ σ : Order n, Topological E σ) :
    Scanwidth E ≤ DirectedCutwidth E := by
  have hnonempty : {w : ℕ | ∃ σ : Order n, Topological E σ ∧
      OrderCutwidth E σ = w}.Nonempty := by
    obtain ⟨σ,hσ⟩ := hdag
    exact ⟨_, σ, hσ, rfl⟩
  obtain ⟨σ, hσ, heq⟩ := csInf_mem hnonempty
  obtain ⟨T, _, hw⟩ := canonical_extension_from_order E hn hconn σ hσ
  calc
    Scanwidth E ≤ TreeWidth T := csInf_le (OrderBot.bddBelow _) ⟨T, rfl⟩
    _ = OrderScanwidth E σ := hw
    _ ≤ OrderCutwidth E σ := order_scanwidth_le_cutwidth E σ
    _ = DirectedCutwidth E := heq

theorem halving_steps_le_log (sizes : ℕ → ℕ) (depth : ℕ) (hpos : 0 < sizes depth)
    (hhalf : ∀ i < depth, 2 * sizes (i + 1) ≤ sizes i) :
    depth ≤ Nat.log 2 (sizes 0) := by
  have hprod (i : ℕ) (hi : i ≤ depth) : 2 ^ i * sizes i ≤ sizes 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        2 ^ (i + 1) * sizes (i + 1) = 2 ^ i * (2 * sizes (i + 1)) := by ring
        _ ≤ 2 ^ i * sizes i := Nat.mul_le_mul_left _ (hhalf i (by omega))
        _ ≤ sizes 0 := ih (by omega)
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ depth ≤ 2 ^ depth * sizes depth := by
      simpa using Nat.mul_le_mul_left (2 ^ depth) (show 1 ≤ sizes depth by omega)
    _ ≤ sizes 0 := hprod depth le_rfl

end ScanApprox
