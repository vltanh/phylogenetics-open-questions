module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

/-- The two forcing support indices occupy one byte per row and position. -/
def anchorPairBits : Fin 6 → ℕ :=
  ![0x764321201099887766554433221100865321201099887766554433221100764321201099887766554433221100764321401099887766554433221100964351403099887766554433221100764321401099887766554433221100865351201099887766554433221100965351403099887766554433221100765351201099887766554433221100764321201099887766554433221100865321201099887766554433221100964351403099887766554433221100764321206099887766554433221100764321206099887766554433221100764321206099887766554433221100764321201099887766554433221100865321201099887766554433221100764321201099887766554433221100764321701099887766554433221100769381706099887766554433221100764321701099887766554433221100865381201099887766554433221100869381706099887766554433221100864381201099887766554433221100764321201099887766554433221100865321201099887766554433221100769381706099887766554433221100764321203099887766554433221100764321203099887766554433221100764321203099887766554433221100764321401099887766554433221100964351403099887766554433221100764321401099887766554433221100764321701099887766554433221100769381706099887766554433221100764321701099887766554433221100969351403099887766554433221100969381706099887766554433221100969321201099887766554433221100764321201099887766554433221100964351403099887766554433221100769381706099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100865351201099887766554433221100965351403099887766554433221100765351201099887766554433221100865381201099887766554433221100869381706099887766554433221100864381201099887766554433221100969351403099887766554433221100969381706099887766554433221100969321201099887766554433221100865321201099887766554433221100964351403099887766554433221100769381706099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100865321201099887766554433221100764321201099887766554433221100764321401099887766554433221100964351403099887766554433221100764321401099887766554433221100865351201099887766554433221100965351403099887766554433221100765351201099887766554433221100764321701099887766554433221100769381706099887766554433221100764321701099887766554433221100865381201099887766554433221100869381706099887766554433221100864381201099887766554433221100969351403099887766554433221100969381706099887766554433221100969321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100865321201099887766554433221100865321201099887766554433221100865321201099887766554433221100964351403099887766554433221100964351403099887766554433221100964351403099887766554433221100769381706099887766554433221100769381706099887766554433221100769381706099887766554433221100764321203099887766554433221100764321203099887766554433221100764321203099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321201099887766554433221100764321206099887766554433221100764321206099887766554433221100764321206099887766554433221100,
    0xbaddccbbaa43212030554433221100baddccbbaa43212030554433221100baddccbbaa43212030554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa432120a0554433221100baddccbbaa432120a0554433221100baddccbbaa432120a0554433221100baddccbbaa43212030554433221100baddccbbaa43212030554433221100baddccbbaa43212030554433221100baddccbbaa4321b010554433221100baddccbbaad3c1b0a0554433221100baddccbbaa4321b010554433221100caddccbbaa43c12010554433221100caddccbbaad3c1b0a0554433221100caddccbbaa53c12010554433221100caddccbbaa53212010554433221100baddccbbaa43212010554433221100baddccbbaad3c1b0a0554433221100baddccbbaa43212010554433221100caddccbbaa53212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa4321b010554433221100baddccbbaad3c1b0a0554433221100baddccbbaa4321b010554433221100daddccbbaad3212010554433221100daddccbbaad3c1b0a0554433221100daddccbbaad3514030554433221100daddccbbaa43514030554433221100baddccbbaa43212010554433221100baddccbbaad3c1b0a0554433221100baddccbbaa43214010554433221100daddccbbaa43514030554433221100baddccbbaa43214010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100caddccbbaa43c12010554433221100caddccbbaad3c1b0a0554433221100caddccbbaa53c12010554433221100daddccbbaad3212010554433221100daddccbbaad3c1b0a0554433221100daddccbbaad3514030554433221100daddccbbaa43514030554433221100caddccbbaa53212010554433221100baddccbbaad3c1b0a0554433221100caddccbbaa53512010554433221100daddccbbaa53514030554433221100baddccbbaa53512010554433221100daddccbbaa43514030554433221100daddccbbaa43514030554433221100daddccbbaa43514030554433221100caddccbbaa53212010554433221100caddccbbaa53212010554433221100caddccbbaa53212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa43212010554433221100baddccbbaa4321b010554433221100baddccbbaad3c1b0a0554433221100baddccbbaa4321b010554433221100caddccbbaa43c12010554433221100caddccbbaad3c1b0a0554433221100caddccbbaa53c12010554433221100daddccbbaad3212010554433221100daddccbbaad3c1b0a0554433221100daddccbbaad3514030554433221100caddccbbaa53512010554433221100daddccbbaa53514030554433221100baddccbbaa53512010554433221100baddccbbaa43214010554433221100daddccbbaa43514030554433221100baddccbbaa43214010554433221100baddccbbaa43212010554433221100caddccbbaa53212010554433221100baddccbbaa43212010554433221100baddccbbaad3c1b0a0554433221100baddccbbaad3c1b0a0554433221100baddccbbaad3c1b0a0554433221100baddccbbaa43212010554433221100caddccbbaa53212010554433221100baddccbbaa43212010554433221100baddccbbaa43214010554433221100daddccbbaa43514030554433221100baddccbbaa43214010554433221100caddccbbaa53512010554433221100daddccbbaa53514030554433221100baddccbbaa53512010554433221100baddccbbaa43212010554433221100caddccbbaa53212010554433221100daddccbbaa43514030554433221100baddccbbaa432120a0554433221100baddccbbaa432120a0554433221100baddccbbaa432120a0554433221100,
    0xeebaccbbaa76887766212060221100eebaccbbaa76887766212060221100eebaccbbaa76887766212060221100eebaccbbaa7688776621b010221100eebaccbbaae6887766c1b0a0221100eebaccbbaa7688776621b010221100eecaccbbaa76887766c12010221100eecaccbbaae6887766c1b0a0221100eecaccbbaa86887766c12010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100eebaccbbaae6887766c1b0a0221100eebaccbbaa76887766212010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212060221100eebaccbbaa76887766212060221100eebaccbbaa76887766212060221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa768877662120a0221100eebaccbbaa768877662120a0221100eebaccbbaa768877662120a0221100eebaccbbaa7688776621b010221100eebaccbbaae6887766c1b0a0221100eebaccbbaa7688776621b010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eeeaccbbaae6887766c1b0a0221100eeeaccbbaae6887766212010221100eeeaccbbaae6887766817060221100eeeaccbbaa76887766817060221100eebaccbbaae6887766c1b0a0221100eebaccbbaa76887766212010221100eebaccbbaa76887766217010221100eeeaccbbaa76887766817060221100eebaccbbaa76887766217010221100eecaccbbaa76887766c12010221100eecaccbbaae6887766c1b0a0221100eecaccbbaa86887766c12010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eeeaccbbaae6887766c1b0a0221100eeeaccbbaae6887766212010221100eeeaccbbaae6887766817060221100eeeaccbbaa76887766817060221100eebaccbbaae6887766c1b0a0221100eecaccbbaa86887766212010221100eebaccbbaa86887766812010221100eeeaccbbaa86887766817060221100eecaccbbaa86887766812010221100eeeaccbbaa76887766817060221100eeeaccbbaa76887766817060221100eeeaccbbaa76887766817060221100eebaccbbaa7688776621b010221100eebaccbbaae6887766c1b0a0221100eebaccbbaa7688776621b010221100eecaccbbaa76887766c12010221100eecaccbbaae6887766c1b0a0221100eecaccbbaa86887766c12010221100eecaccbbaa86887766212010221100eecaccbbaa86887766212010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eebaccbbaa76887766212010221100eeeaccbbaae6887766c1b0a0221100eeeaccbbaae6887766212010221100eeeaccbbaae6887766817060221100eebaccbbaa86887766812010221100eeeaccbbaa86887766817060221100eecaccbbaa86887766812010221100eebaccbbaa76887766217010221100eeeaccbbaa76887766817060221100eebaccbbaa76887766217010221100eebaccbbaae6887766c1b0a0221100eebaccbbaae6887766c1b0a0221100eebaccbbaae6887766c1b0a0221100eebaccbbaa76887766212010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100eebaccbbaa768877662120a0221100eebaccbbaa768877662120a0221100eebaccbbaa768877662120a0221100eebaccbbaa76887766217010221100eeeaccbbaa76887766817060221100eebaccbbaa76887766217010221100eebaccbbaa86887766812010221100eeeaccbbaa86887766817060221100eecaccbbaa86887766812010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100eeeaccbbaa76887766817060221100eebaccbbaa76887766212010221100eecaccbbaa86887766212010221100eebaccbbaa76887766212010221100,
    0xeeddbabbaa99767766434433b03000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433b03000eeddbabbaa99767766434433406000eeddbabbaa99767766434433406000eeddbabbaa99767766434433406000eedddabbaa99e67766d34433b0a000eedddabbaa99767766d34433403000eedddabbaa99967766d34433403000eedddabbaa99967766434433403000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eedddabbaa99967766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433b03000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433b03000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddeabbaa99e67766d34433b0a000eeddeabbaa99e67766434433403000eeddeabbaa99e67766934433706000eeddeabbaa99767766934433706000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433403000eeddbabbaa99767766434433703000eeddeabbaa99767766934433706000eeddbabbaa99767766434433703000eeddbabbaa99767766434433406000eeddbabbaa99767766434433406000eeddbabbaa99767766434433406000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa9976776643443340a000eeddbabbaa9976776643443340a000eeddbabbaa9976776643443340a000eedddabbaa99e67766d34433b0a000eedddabbaa99767766d34433403000eedddabbaa99967766d34433403000eeddeabbaa99e67766d34433b0a000eeddeabbaa99e67766434433403000eeddeabbaa99e67766934433706000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99e67766d34433b0a000eeddeabbaa99767766934433706000eedddabbaa99967766434433403000eeddeabbaa99967766934433706000eeddbabbaa99967766934433403000eedddabbaa99967766934433403000eeddbabbaa99767766434433b03000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433b03000eeddeabbaa99767766934433706000eeddeabbaa99767766934433706000eeddeabbaa99767766934433706000eedddabbaa99e67766d34433b0a000eedddabbaa99767766d34433403000eedddabbaa99967766d34433403000eedddabbaa99967766434433403000eedddabbaa99967766434433403000eedddabbaa99967766434433403000eeddeabbaa99e67766d34433b0a000eeddeabbaa99e67766434433403000eeddeabbaa99e67766934433706000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eeddeabbaa99967766934433706000eeddbabbaa99967766934433403000eedddabbaa99967766934433403000eeddbabbaa99e67766d34433b0a000eeddbabbaa99e67766d34433b0a000eeddbabbaa99e67766d34433b0a000eeddbabbaa99767766434433703000eeddeabbaa99767766934433706000eeddbabbaa99767766434433703000eeddbabbaa99767766434433403000eedddabbaa99967766434433403000eeddbabbaa99767766434433403000eeddbabbaa99767766434433703000eeddeabbaa99767766934433706000eeddbabbaa99767766434433703000eeddbabbaa9976776643443340a000eeddbabbaa9976776643443340a000eeddbabbaa9976776643443340a000eeddeabbaa99967766934433706000eeddbabbaa99967766934433403000eedddabbaa99967766934433403000eedddabbaa99967766434433403000eeddeabbaa99767766934433706000eeddbabbaa99767766434433403000eeddbabbaa99767766434433403000eedddabbaa99967766434433403000eeddbabbaa99767766434433403000,
    0xeeddcccaaa9988e66655d333c111a1eeddcccaaa99888666555333c11131eeddcccaaa99888666555333c11131eeddccdaaa9988e66655d333c111a1eeddccdaaa9988866655d333511131eeddccdaaa9988966655d333511131eeddcccaaa99888666555333511161eeddcccaaa99888666555333511161eeddcccaaa99888666555333511161eeddcccaaa9988e66655d333c111a1eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa9988e66655d333c111a1eeddcccaaa99888666555333c11131eeddcccaaa99888666555333c11131eeddcceaaa9988e66655d333c111a1eeddcceaaa9988e666555333511131eeddcceaaa9988e666559333811161eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa9988e66655d333c111a1eeddcceaaa99888666559333811161eeddcccaaa99888666555333511131eeddcceaaa99888666559333811161eeddcccaaa99888666555333811131eeddcccaaa99888666555333811131eeddccdaaa9988e66655d333c111a1eeddccdaaa9988866655d333511131eeddccdaaa9988966655d333511131eeddcceaaa9988e66655d333c111a1eeddcceaaa9988e666555333511131eeddcceaaa9988e666559333811161eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa9988e66655d333c111a1eeddcceaaa99888666559333811161eeddccdaaa99889666555333511131eeddcceaaa99889666559333811161eeddcccaaa99889666559333511131eeddccdaaa99889666559333511131eeddcccaaa99888666555333511161eeddcccaaa99888666555333511161eeddcccaaa99888666555333511161eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa998886665553335111a1eeddcccaaa998886665553335111a1eeddcccaaa998886665553335111a1eeddcccaaa9988e66655d333c111a1eeddcccaaa99888666555333c11131eeddcccaaa99888666555333c11131eeddccdaaa9988e66655d333c111a1eeddccdaaa9988866655d333511131eeddccdaaa9988966655d333511131eeddcceaaa99888666559333811161eeddcceaaa99888666559333811161eeddcceaaa99888666559333811161eeddcceaaa9988e66655d333c111a1eeddcceaaa9988e666555333511131eeddcceaaa9988e666559333811161eeddccdaaa99889666555333511131eeddccdaaa99889666555333511131eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcccaaa9988e66655d333c111a1eeddcccaaa9988e66655d333c111a1eeddcccaaa9988e66655d333c111a1eeddcceaaa99889666559333811161eeddcccaaa99889666559333511131eeddccdaaa99889666559333511131eeddcceaaa99888666559333811161eeddcccaaa99888666555333811131eeddcccaaa99888666555333811131eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131eeddcceaaa99888666559333811161eeddcccaaa99888666555333811131eeddcccaaa99888666555333811131eeddcceaaa99889666559333811161eeddcccaaa99889666559333511131eeddccdaaa99889666559333511131eeddcccaaa998886665553335111a1eeddcccaaa998886665553335111a1eeddcccaaa998886665553335111a1eeddcceaaa99888666559333811161eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddccdaaa99889666555333511131eeddcccaaa99888666555333511131eeddcccaaa99888666555333511131,
    0xeeddccbbeb99887797554494228272eeddccbbeb99887797554494228272eeddccbbeb99887797554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb99887787554494228272eeddccbbeb998877e7554494228272eeddccbbeb998877e7554494228272eeddccbbeb998877e7554494228272eeddccbbdb99887797554494225242eeddccbbdb99887797554494225242eeddccbbdb99887797554494225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb99887797554454225242eeddccbbdb998877975544d4225242eeddccbbdb998877975544d4225242eeddccbbdb998877975544d4225242eeddccbbcb99887787554454228242eeddccbbcb99887787554454228242eeddccbbcb99887787554454228242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb9988778755445422c242eeddccbbcb9988778755445422c242eeddccbbcb9988778755445422c242eeddccbbcb99887787554454225272eeddccbbcb99887787554454225272eeddccbbcb99887787554454225272eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb998877875544542252b2eeddccbbcb998877875544542252b2eeddccbbcb998877875544542252b2eeddccbbcb99887797554494225242eeddccbbcb99887797554494225242eeddccbbcb99887797554494225242eeddccbbcb99887787554454228242eeddccbbcb99887787554454228242eeddccbbcb99887787554454228242eeddccbbcb99887787554454225272eeddccbbcb99887787554454225272eeddccbbcb99887787554454225272eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb99887787554454225242eeddccbbcb998877875544542252b2eeddccbbcb998877875544542252b2eeddccbbcb998877875544542252b2eeddccbbcb9988778755445422c242eeddccbbcb9988778755445422c242eeddccbbcb9988778755445422c242eeddccbbdb998877875544d4225242eeddccbbdb998877875544d4225242eeddccbbdb998877875544d4225242eeddccbbeb998877e7554454225242eeddccbbeb998877e7554454225242eeddccbbeb998877e7554454225242eeddccbbdb998877e75544d422c2b2eeddccbbdb998877e75544d422c2b2eeddccbbdb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbcb998877e75544d422c2b2eeddccbbeb998877e75544d422c2b2eeddccbbeb998877e75544d422c2b2eeddccbbeb998877e75544d422c2b2]

def anchorPair (a : Fin 6) (r : Fin 105) (i : Fin 15) : Fin 15 × Fin 15 :=
  let word := (anchorPairBits a) >>> (8 * (15 * r.val + i.val))
  (⟨word % 16 % 15, Nat.mod_lt _ (by decide)⟩,
   ⟨(word >>> 4) % 16 % 15, Nat.mod_lt _ (by decide)⟩)

private def forcingAt (a : Fin 6) (r : Fin 105) : Prop :=
  ∀ i, i ∉ anchorDomain a →
    (anchorPair a r i).1 ∈ anchorDomain a ∧
    (anchorPair a r i).2 ∈ anchorDomain a ∧
    ∀ s, sixRows s (anchorPair a r i).1 = sixRows r (anchorPair a r i).1 →
      sixRows s (anchorPair a r i).2 = sixRows r (anchorPair a r i).2 →
      sixRows s i = sixRows r i

private instance (a : Fin 6) (r : Fin 105) : Decidable (forcingAt a r) := by
  unfold forcingAt
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing0_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 0 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing1_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 1 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing2_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 2 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing3_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 3 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing4_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 4 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_0 :
    ∀ r : Fin 105, r.val / 5 = 0 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_1 :
    ∀ r : Fin 105, r.val / 5 = 1 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_2 :
    ∀ r : Fin 105, r.val / 5 = 2 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_3 :
    ∀ r : Fin 105, r.val / 5 = 3 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_4 :
    ∀ r : Fin 105, r.val / 5 = 4 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_5 :
    ∀ r : Fin 105, r.val / 5 = 5 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_6 :
    ∀ r : Fin 105, r.val / 5 = 6 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_7 :
    ∀ r : Fin 105, r.val / 5 = 7 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_8 :
    ∀ r : Fin 105, r.val / 5 = 8 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_9 :
    ∀ r : Fin 105, r.val / 5 = 9 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_10 :
    ∀ r : Fin 105, r.val / 5 = 10 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_11 :
    ∀ r : Fin 105, r.val / 5 = 11 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_12 :
    ∀ r : Fin 105, r.val / 5 = 12 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_13 :
    ∀ r : Fin 105, r.val / 5 = 13 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_14 :
    ∀ r : Fin 105, r.val / 5 = 14 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_15 :
    ∀ r : Fin 105, r.val / 5 = 15 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_16 :
    ∀ r : Fin 105, r.val / 5 = 16 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_17 :
    ∀ r : Fin 105, r.val / 5 = 17 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_18 :
    ∀ r : Fin 105, r.val / 5 = 18 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_19 :
    ∀ r : Fin 105, r.val / 5 = 19 → forcingAt 5 r := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem forcing5_20 :
    ∀ r : Fin 105, r.val / 5 = 20 → forcingAt 5 r := by
  decide +kernel

theorem anchorPair_valid :
    ∀ a r i, i ∉ anchorDomain a →
      (anchorPair a r i).1 ∈ anchorDomain a ∧
      (anchorPair a r i).2 ∈ anchorDomain a ∧
      ∀ s, sixRows s (anchorPair a r i).1 = sixRows r (anchorPair a r i).1 →
        sixRows s (anchorPair a r i).2 = sixRows r (anchorPair a r i).2 →
        sixRows s i = sixRows r i := by
  intro a r
  have hb : r.val / 5 < 21 := by have h := r.isLt; omega
  fin_cases a
  · interval_cases h : r.val / 5
    · exact forcing0_0 r h
    · exact forcing0_1 r h
    · exact forcing0_2 r h
    · exact forcing0_3 r h
    · exact forcing0_4 r h
    · exact forcing0_5 r h
    · exact forcing0_6 r h
    · exact forcing0_7 r h
    · exact forcing0_8 r h
    · exact forcing0_9 r h
    · exact forcing0_10 r h
    · exact forcing0_11 r h
    · exact forcing0_12 r h
    · exact forcing0_13 r h
    · exact forcing0_14 r h
    · exact forcing0_15 r h
    · exact forcing0_16 r h
    · exact forcing0_17 r h
    · exact forcing0_18 r h
    · exact forcing0_19 r h
    · exact forcing0_20 r h
  · interval_cases h : r.val / 5
    · exact forcing1_0 r h
    · exact forcing1_1 r h
    · exact forcing1_2 r h
    · exact forcing1_3 r h
    · exact forcing1_4 r h
    · exact forcing1_5 r h
    · exact forcing1_6 r h
    · exact forcing1_7 r h
    · exact forcing1_8 r h
    · exact forcing1_9 r h
    · exact forcing1_10 r h
    · exact forcing1_11 r h
    · exact forcing1_12 r h
    · exact forcing1_13 r h
    · exact forcing1_14 r h
    · exact forcing1_15 r h
    · exact forcing1_16 r h
    · exact forcing1_17 r h
    · exact forcing1_18 r h
    · exact forcing1_19 r h
    · exact forcing1_20 r h
  · interval_cases h : r.val / 5
    · exact forcing2_0 r h
    · exact forcing2_1 r h
    · exact forcing2_2 r h
    · exact forcing2_3 r h
    · exact forcing2_4 r h
    · exact forcing2_5 r h
    · exact forcing2_6 r h
    · exact forcing2_7 r h
    · exact forcing2_8 r h
    · exact forcing2_9 r h
    · exact forcing2_10 r h
    · exact forcing2_11 r h
    · exact forcing2_12 r h
    · exact forcing2_13 r h
    · exact forcing2_14 r h
    · exact forcing2_15 r h
    · exact forcing2_16 r h
    · exact forcing2_17 r h
    · exact forcing2_18 r h
    · exact forcing2_19 r h
    · exact forcing2_20 r h
  · interval_cases h : r.val / 5
    · exact forcing3_0 r h
    · exact forcing3_1 r h
    · exact forcing3_2 r h
    · exact forcing3_3 r h
    · exact forcing3_4 r h
    · exact forcing3_5 r h
    · exact forcing3_6 r h
    · exact forcing3_7 r h
    · exact forcing3_8 r h
    · exact forcing3_9 r h
    · exact forcing3_10 r h
    · exact forcing3_11 r h
    · exact forcing3_12 r h
    · exact forcing3_13 r h
    · exact forcing3_14 r h
    · exact forcing3_15 r h
    · exact forcing3_16 r h
    · exact forcing3_17 r h
    · exact forcing3_18 r h
    · exact forcing3_19 r h
    · exact forcing3_20 r h
  · interval_cases h : r.val / 5
    · exact forcing4_0 r h
    · exact forcing4_1 r h
    · exact forcing4_2 r h
    · exact forcing4_3 r h
    · exact forcing4_4 r h
    · exact forcing4_5 r h
    · exact forcing4_6 r h
    · exact forcing4_7 r h
    · exact forcing4_8 r h
    · exact forcing4_9 r h
    · exact forcing4_10 r h
    · exact forcing4_11 r h
    · exact forcing4_12 r h
    · exact forcing4_13 r h
    · exact forcing4_14 r h
    · exact forcing4_15 r h
    · exact forcing4_16 r h
    · exact forcing4_17 r h
    · exact forcing4_18 r h
    · exact forcing4_19 r h
    · exact forcing4_20 r h
  · interval_cases h : r.val / 5
    · exact forcing5_0 r h
    · exact forcing5_1 r h
    · exact forcing5_2 r h
    · exact forcing5_3 r h
    · exact forcing5_4 r h
    · exact forcing5_5 r h
    · exact forcing5_6 r h
    · exact forcing5_7 r h
    · exact forcing5_8 r h
    · exact forcing5_9 r h
    · exact forcing5_10 r h
    · exact forcing5_11 r h
    · exact forcing5_12 r h
    · exact forcing5_13 r h
    · exact forcing5_14 r h
    · exact forcing5_15 r h
    · exact forcing5_16 r h
    · exact forcing5_17 r h
    · exact forcing5_18 r h
    · exact forcing5_19 r h
    · exact forcing5_20 r h

end LinearQuartets
