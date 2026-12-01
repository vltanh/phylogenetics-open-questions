module
public import TerminalCompression.Defs
public noncomputable section

namespace TerminalCompression

theorem intervals {n} {G : Net n} (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) {v : ℕ} (hv : v ∈ G.verts) :
    consecutive (R v) (ins (augment G (apex G)).arcs v) := by
  sorry

theorem compress_rooted {n} {G : Net n} (hg : rooted G) :
    rooted (comp G) ∧ eligible (comp G)=∅ := by
  sorry

theorem push_spherical {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) :
    sphere (augment (comp G) (apex G)) (project G R) := by
  sorry

theorem unique_lift {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {S : Rotation}
    (hs : sphere (augment (comp G) (apex G)) S) :
    ∃ R, sphere (augment G (apex G)) R ∧ rotationEq (augment (comp G) (apex G)) (project G R) S ∧
       ∀ R', sphere (augment G (apex G)) R' →
         rotationEq (augment (comp G) (apex G)) (project G R') S →
         rotationEq (augment G (apex G)) R' R := by
  sorry

theorem terminal_order {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {S : Rotation}
    (hs : sphere (augment (comp G) (apex G)) S) :
    ∃ R, sphere (augment G (apex G)) R ∧ cyclicEq ((R (apex G)).map (headOf G)) (S (apex G)) := by
  sorry

theorem terminal_equivalent {n} {G : Net n} (hg : rooted G) :
    terminalPlanar G ↔ terminalPlanar (comp G) := by
  sorry

theorem cluster_preservation {n} {G : Net n} (hg : rooted G) :
    clusters (comp G)=clusters G := by
  sorry

theorem normal_pyramid {n} {G : Net n} (hn : 2≤n) (hg : normal G) :
    terminalPlanar G ↔ pyramid (clusters G) := by
  sorry

end TerminalCompression
