module

public import TerminalCompression.Results

public section

namespace TerminalCompressionChallenge

open TerminalCompression

theorem eligible_heads_eq {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (he : (u,v) ∈ eligible G) : headOf G u = headOf G v :=
  TerminalCompression.eligible_heads_eq hg he

theorem cluster_at_representative {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ}
    (hv : v ∈ G.verts) : cluster (comp G) (headOf G v) = cluster G v :=
  TerminalCompression.cluster_at_representative hg hv

theorem cluster_preservation {n : ℕ} {G : Net n} (hg : rooted G) :
    clusters (comp G) = clusters G :=
  TerminalCompression.cluster_preservation hg

theorem terminal_classes_injective {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) :
    Set.InjOn (headOf G) (↑(insert G.root (Finset.univ.image G.leaf)) : Set ℕ) :=
  TerminalCompression.terminal_classes_injective hn hg

theorem splice_lift (headPorts tailPorts : List ℕ) (next prev : ℕ)
    (hn : next ∉ headPorts) (hp : prev ∉ tailPorts) :
    after (headPorts ++ [next]) next ++ after (tailPorts ++ [prev]) prev = headPorts ++ tailPorts :=
  TerminalCompression.splice_lift headPorts tailPorts next prev hn hp

theorem lift_splice_endpoint (w : List ℕ) (marker : ℕ) (has : marker ∈ w) :
    cyclicEq w (after w marker ++ [marker]) :=
  TerminalCompression.lift_splice_endpoint w marker has

theorem project_apex_order {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) {R : Rotation}
    (hr : sphere (augment G (apex G)) R) :
    project G R (apex G) = (R (apex G)).map (headOf G) ∧
      (project G R (apex G)).Nodup ∧
      (project G R (apex G)).toFinset = insert (comp G).root (Finset.univ.image (comp G).leaf) :=
  TerminalCompression.project_apex_order hn hg hr

end TerminalCompressionChallenge
