module
public import TerminalCompression.Results
public noncomputable section

namespace TerminalCompressionChallenge
open TerminalCompression Filter

theorem intervals {n} {G : Net n} (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) {v : ℕ} (hv : v ∈ G.verts) :
    consecutive (R v) (ins (augment G (apex G)).arcs v) := by
  exact TerminalCompression.intervals hg hr hv

theorem compress_rooted {n} {G : Net n} (hg : rooted G) :
    rooted (comp G) ∧ eligible (comp G)=∅ := by
  exact TerminalCompression.compress_rooted hg

theorem push_spherical {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) :
    sphere (augment (comp G) (apex G)) (project G R) := by
  exact TerminalCompression.push_spherical hn hg hr

theorem unique_lift {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {S : Rotation}
    (hs : sphere (augment (comp G) (apex G)) S) :
    ∃ R, sphere (augment G (apex G)) R ∧ rotationEq (augment (comp G) (apex G)) (project G R) S ∧
       ∀ R', sphere (augment G (apex G)) R' →
         rotationEq (augment (comp G) (apex G)) (project G R') S →
         rotationEq (augment G (apex G)) R' R := by
  exact TerminalCompression.unique_lift hn hg hs

theorem terminal_order {n} {G : Net n} (hn : 2≤n) (hg : rooted G) {S : Rotation}
    (hs : sphere (augment (comp G) (apex G)) S) :
    ∃ R, sphere (augment G (apex G)) R ∧ cyclicEq ((R (apex G)).map (headOf G)) (S (apex G)) := by
  exact TerminalCompression.terminal_order hn hg hs

theorem terminal_equivalent {n} {G : Net n} (hg : rooted G) :
    terminalPlanar G ↔ terminalPlanar (comp G) := by
  exact TerminalCompression.terminal_equivalent hg

theorem cluster_preservation {n} {G : Net n} (hg : rooted G) :
    clusters (comp G)=clusters G := by
  exact TerminalCompression.cluster_preservation hg

theorem normal_pyramid {n} {G : Net n} (hn : 2≤n) (hg : normal G) :
    terminalPlanar G ↔ pyramid (clusters G) := by
  exact TerminalCompression.normal_pyramid hn hg

end TerminalCompressionChallenge
