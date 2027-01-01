module

public import LikelihoodMST.Main

@[expose] public noncomputable section

open LikelihoodMST

namespace LikelihoodMSTChallenge

theorem log_mixture {A : Type} [Fintype A] (p f : A → ℝ) (hp : Law p)
    (hf : ∀ b, 0 ≤ f b) (h : 0 < ∑ b, p b * f b) :
    ∃ (q : A → ℝ) (c : ℝ), Law q ∧ (∀ b, 0 < q b → 0 < f b) ∧
      0 ≤ c ∧ -Real.log (∑ b, p b * f b) = c + ∑ b, q b * -Real.log (f b) ∧
      ∀ g : A → ℝ, (∀ b, 0 ≤ g b) → (∀ b, 0 < f b → 0 < g b) →
        0 < (∑ b, p b * g b) ∧
        -Real.log (∑ b, p b * g b) ≤ c + ∑ b, q b * -Real.log (g b) := by
  exact @LikelihoodMST.log_mixture A _ p f hp hf h

theorem column_allocation {I E A : Type} [Fintype I] [Fintype E] [Fintype A]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (x : I → A) (i : I) (u : Tree I E)
    (h : 0 < mass K x Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, (∀ s, 0 < mass K x s (.join (.here i) u)) ∧
      Allocated (.join (.here i) u) (fun s => -Real.log (mass K x s (.join (.here i) u))) w := by
  exact @LikelihoodMST.column_allocation I E A _ _ _ _ _ _ K hK x i u h

theorem allocate {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u) (fun s => loss K X s (.join (.here i) u)) w := by
  exact @LikelihoodMST.allocate I E A J _ _ _ _ _ _ _ K hK X i u h

theorem counted_allocation {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) (n : J → ℕ) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u)
      (fun s => ∑ j, (n j : ℝ) * -Real.log (mass K (X j) s (.join (.here i) u))) w := by
  exact @LikelihoodMST.counted_allocation I E A J _ _ _ _ _ _ _ K hK X i u h n

theorem mesh_entry (a b η : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hη : 0 ≤ η) (hsmall : η ≤ 1) (hgap : a - b ≤ η / 2 * min b (1-b)) :
    a * (1 - 2 * η * (1-a)) ≤ b := by
  exact @LikelihoodMST.mesh_entry a b η hb hba ha hη hsmall hgap

theorem rounded_column {E U : Type} [Fintype E] [Fintype U]
    (a b : U → E → ℝ) (η : ℝ) (hη : 0 ≤ η) (hD : 4 * η * Fintype.card E ≤ 1)
    (ha : ∀ u e, 0 ≤ a u e ∧ a u e ≤ 1)
    (hb : ∀ u e, a u e * (1 - 2 * η * (1 - a u e)) ≤ b u e)
    (hp : 0 < ∑ u, ∏ e, a u e) (h1 : (∑ u, ∏ e, a u e) ≤ 1)
    [DecidableEq E]
    (hcut : ∀ e, (∑ u, ∏ i ∈ Finset.univ.erase e, a u i) ≤ 1) :
    0 < (∑ u, ∏ e, b u e) ∧
      -Real.log (∑ u, ∏ e, b u e) ≤
        (1 + 8 * η * Fintype.card E) * -Real.log (∑ u, ∏ e, a u e) := by
  exact @LikelihoodMST.rounded_column E U _ _ a b η hη hD ha hb hp h1 _ hcut

theorem graph_transfer {I E G V : Type} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [DecidableEq G] (t : Tree I E) (L : Finset I → ℝ)
    (w : E → ℝ) (ha : Allocated t L w) (q : ℕ) (ξ β : ℝ) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β)
    (hres : Restricted t q ξ)
    (endpts : G → V × V) (label : I → V) (price : G → ℝ) (hprice : ∀ g, 0 ≤ price g)
    (hblocks : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ q →
      ∃ D : Finset G, Links endpts label D s ∧
        (∑ g ∈ D, price g) ≤ (1 + ξ) * L s + ξ / Fintype.card I)
    (out : Finset G) (hgraph : ∀ D : Finset G, Links endpts label D Finset.univ →
      (∑ g ∈ out, price g) ≤ β * ∑ g ∈ D, price g) :
    (∑ g ∈ out, price g) ≤ β * ((1 + ξ)^2 * L Finset.univ + ξ) := by
  exact @LikelihoodMST.graph_transfer I E G V _ _ _ _ _ t L w ha q ξ β hξ hβ hres endpts label price hprice hblocks out hgraph

theorem decode_parts {G B J : Type} [DecidableEq G] [Fintype B] [Fintype J]
    (price : G → ℝ) (out : Finset G) (part : B → Finset G)
    (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g) :
    (∑ j, -Real.log (∏ b, P b j)) ≤ ∑ g ∈ out, price g := by
  exact @LikelihoodMST.decode_parts G B J _ _ _ price out part split hd P hpos hpaid

theorem budget_feasible {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] (t : Tree I E) (L b : Finset I → ℝ)
    (w : E → ℝ) (ha : Allocated t L w) (δ : ℝ) (hδ : 0 < δ)
    (hspan : ∀ s : Finset I, 2 ≤ s.card → (spanEdges s t).Nonempty)
    (hb : ∀ s : Finset I, 2 ≤ s.card → b s ≤ L s + δ) :
    ∃ y : E → ℝ, (∀ e, δ ≤ y e) ∧
      (∀ s : Finset I, 2 ≤ s.card → b s ≤ ∑ e ∈ spanEdges s t, y e) ∧
      (∑ e, y e) = L Finset.univ + Fintype.card E * δ := by
  exact @LikelihoodMST.budget_feasible I E _ _ _ _ t L b w ha δ hδ hspan hb

theorem marginal_transfer {I E A J G V B F : Type} [Fintype I] [Fintype E] [Fintype A]
    [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq G]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (q : ℕ) (ξ β ε : ℝ) (hξ : 0 ≤ ξ) (hx : ξ ≤ 1) (hβ : 1 ≤ β) (he : 5*β*ξ ≤ ε)
    (hres : Restricted (.join (.here i) u) q ξ)
    (hgap : 1/2 ≤ loss K X Finset.univ (.join (.here i) u))
    (endpts : G → V × V) (label : I → V) (price : G → ℝ) (hprice : ∀ g, 0 ≤ price g)
    (hblocks : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ q →
      ∃ D : Finset G, Links endpts label D s ∧
        (∑ g ∈ D, price g) ≤ (1+ξ) * loss K X s (.join (.here i) u) + ξ / Fintype.card I)
    (out : Finset G) (hlinks : Links endpts label out Finset.univ)
    (hgraph : ∀ D : Finset G, Links endpts label D Finset.univ →
      (∑ g ∈ out, price g) ≤ β * ∑ g ∈ D, price g)
    (part : B → Finset G) (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (_hobs : observations t' = (Finset.univ : Finset I).val) (_hbal : Balanced K')
    (hdecode : ∀ j, mass K' (X j) Finset.univ t' = ∏ b, P b j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links endpts label out Finset.univ ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      (β + ε) * (loss K X Finset.univ (.join (.here i) u) + root) := by
  exact @LikelihoodMST.marginal_transfer I E A J G V B F _ _ _ _ _ _ _ _ _ K hK X i u h q ξ β ε hξ hx hβ he hres hgap endpts label price hprice hblocks out hlinks hgraph part split hd P hpos hpaid t' K' _hobs _hbal hdecode root hroot

theorem symmetric_spanning {I E F A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (hm : 2 ≤ Fintype.card I) (hr : 2 ≤ Fintype.card A) (hk : 0 < Fintype.card J)
    (θ : E → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (X : J → I → A) (i : I) (u : Tree I E)
    (ho : observations (.join (.here i) u) = (Finset.univ : Finset I).val)
    (he : (branches u).Nodup)
    (h : ∀ j, 0 < mass (fun e => symmetric (θ e)) (X j) Finset.univ (.join (.here i) u))
    (W : I × I → ℝ)
    (hw : ∀ g, W g = weight (Fintype.card A) (Fintype.card J) (mismatches X g))
    (D : Finset (I × I)) (hlinks : Links id id D (Finset.univ : Finset I))
    (hmin : ∀ H : Finset (I × I), Links id id H (Finset.univ : Finset I) →
        (∑ g ∈ D, W g) ≤ ∑ g ∈ H, W g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (hobs : observations t' = (Finset.univ : Finset I).val) (hbal : Balanced K')
    (hlift : ∀ j, mass K' (X j) Finset.univ t' =
        ∏ g ∈ D, fittedEntry (Fintype.card A) (Fintype.card J) X g j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links id id D (Finset.univ : Finset I) ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤ factor (Fintype.card I) *
      (loss (fun e => symmetric (θ e)) X Finset.univ (.join (.here i) u) + root) := by
  exact @LikelihoodMST.symmetric_spanning I E F A J _ _ _ _ _ _ _ hm hr hk θ hθ X i u ho he h W hw D hlinks hmin t' K' hobs hbal hlift root hroot

theorem clipped_minimum (r k d : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k)
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ cutoff r) (hdp : d ≠ 0 → 0 < p) :
    weight r k d ≤ pairCost r k d p := by
  exact @LikelihoodMST.clipped_minimum r k d hr hk hd p hp hu hdp

theorem key_order (r k d l : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hd : d ≤ k) (hl : l ≤ k) :
    weight r k d ≤ weight r k l ↔ key r k d ≤ key r k l := by
  exact @LikelihoodMST.key_order r k d l hr hk hd hl

theorem singleton_limit (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Filter.Tendsto (fun k : ℕ =>
      ((m : ℝ)-1) * weight r k 2 / (m * weight r k 1)) Filter.atTop
      (nhds (factor m)) := by
  exact @LikelihoodMST.singleton_limit m r hm hr

theorem tour_bound {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m : ℕ) (hm : 2 ≤ m) (blocks : Fin m → Finset I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges (blocks z) (.join (.here i) u)).card ≤ 2)
    (c : Fin m → ℝ) (hc : ∀ z, c z ≤ loss K X (blocks z) (.join (.here i) u))
    (out root : ℝ) (hroot : 0 ≤ root)
    (hmin : ∀ j, out ≤ ∑ z ∈ Finset.univ.erase j, c z) :
    out ≤ factor m * loss K X Finset.univ (.join (.here i) u) ∧
    out + root ≤ factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  exact @LikelihoodMST.tour_bound I E A J _ _ _ _ _ _ _ K hK X i u h m hm blocks hload c hc out root hroot hmin

theorem broken_tour {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (order : Fin m ≃ I) (j : Fin m) :
    Links id id ((Finset.univ.erase j).image (around order)) (Finset.univ : Finset I) := by
  exact @LikelihoodMST.broken_tour I _ _ m order j

theorem spanning_bound {I E F A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m r k : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (hk : 0 < k)
    (_hrA : r = Fintype.card A) (hkJ : k = Fintype.card J)
    (order : Fin m ≃ I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} (.join (.here i) u)).card ≤ 2)
    (hpair : ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff r ∧ (mismatches X g ≠ 0 → 0 < p) ∧
      loss K X {g.1, g.2} (.join (.here i) u) = pairCost r k (mismatches X g) p)
    (W : I × I → ℝ) (hw : ∀ g, W g = weight r k (mismatches X g))
    (D : Finset (I × I)) (hlinks : Links id id D (Finset.univ : Finset I))
    (hmin : ∀ H : Finset (I × I), Links id id H (Finset.univ : Finset I) →
        (∑ g ∈ D, W g) ≤ ∑ g ∈ H, W g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (_hobs : observations t' = (Finset.univ : Finset I).val) (_hbal : Balanced K')
    (hlift : ∀ j, mass K' (X j) Finset.univ t' = ∏ g ∈ D, fittedEntry r k X g j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links id id D (Finset.univ : Finset I) ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  exact @LikelihoodMST.spanning_bound I E F A J _ _ _ _ _ _ _ K hK X i u h m r k hm hr hk _hrA hkJ order hload hpair W hw D hlinks hmin t' K' _hobs _hbal hlift root hroot

theorem tour_exists {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (t : Tree I E) (ho : observations t = (Finset.univ : Finset I).val)
    (he : (branches t).Nodup) :
    ∃ order : Fin (Fintype.card I) ≃ I, ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} t).card ≤ 2 := by
  exact @LikelihoodMST.tour_exists I E _ _ _ t ho he

theorem symmetric_pair {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A] (hr : 2 ≤ Fintype.card A)
    (θ : E → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (X : J → I → A) (i : I) (u : Tree I E)
    (ho : observations (.join (.here i) u) = (Finset.univ : Finset I).val)
    (h : ∀ j, 0 < mass (fun e => symmetric (θ e)) (X j) Finset.univ (.join (.here i) u)) :
    Balanced (fun e => symmetric (A := A) (θ e)) ∧
    ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff (Fintype.card A) ∧
      (mismatches X g ≠ 0 → 0 < p) ∧
      loss (fun e => symmetric (θ e)) X {g.1, g.2} (.join (.here i) u) =
        pairCost (Fintype.card A) (Fintype.card J) (mismatches X g) p := by
  exact @LikelihoodMST.symmetric_pair I E A J _ _ _ _ _ _ _ hr θ hθ X i u ho h

theorem fill_deficits {A : Type} [Fintype A] (L : A → A → ℝ)
    (hn : ∀ a b, 0 ≤ L a b) (hr : ∀ a, ∑ b, L a b ≤ 1) (hc : ∀ b, ∑ a, L a b ≤ 1) :
    (∀ a b, L a b ≤ completeRows L a b) ∧
    (∀ a, Law (completeRows L a)) ∧ (∀ b, ∑ a, completeRows L a b = 1) := by
  exact @LikelihoodMST.fill_deficits A _ L hn hr hc

theorem fit_component {E U J : Type} [Fintype E] [Fintype U] [Fintype J] [DecidableEq E]
    (a s b : J → U → E → ℝ) (δ η ξ m : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hm : 0 < m)
    (hD : 16 * η * Fintype.card E ≤ ξ)
    (hK : 16 * δ * Fintype.card J * Fintype.card E ≤ ξ/m)
    (ha : ∀ j u e, 0 ≤ a j u e)
    (hφ : ∀ j, 0 < (∑ u, ∏ e, a j u e) ∧ (∑ u, ∏ e, a j u e) ≤ 1)
    (hs : ∀ j u e, (1-δ) * a j u e ≤ s j u e ∧ s j u e ≤ 1)
    (h1 : ∀ j, (∑ u, ∏ e, s j u e) ≤ 1)
    (hb : ∀ j u e, ∃ z, 0 ≤ z ∧ z ≤ s j u e ∧ s j u e - z ≤ η / 2 * min z (1-z) ∧ z ≤ b j u e)
    (hcut : ∀ j e, (∑ u, ∏ i ∈ Finset.univ.erase e, s j u i) ≤ 1) :
    (∀ j, 0 < (∑ u, ∏ e, b j u e)) ∧
    (∑ j, -Real.log (∑ u, ∏ e, b j u e)) ≤
      (1+ξ) * (∑ j, -Real.log (∑ u, ∏ e, a j u e)) + ξ/(4*m) := by
  exact @LikelihoodMST.fit_component E U J _ _ _ _ a s b δ η ξ m hδ hδ' hη hη' hξ hξ' hm hD hK ha hφ hs h1 hb hcut

end LikelihoodMSTChallenge
