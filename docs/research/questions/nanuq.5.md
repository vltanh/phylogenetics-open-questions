# An exact finite-count test for a quartet three-cycle

An exact finite-sample likelihood-ratio test calibrates the singular quartet three-cycle null by maximizing one Bernstein polynomial. A rational sign certificate decides equality even at an irrational maximizer. An optional NANUQ screen controls false four-cycle calls under dependence between quartets and allows a budget of incorrect resolutions. Finite power bounds quantify separation. The competing four-cycle images are dense, so a single quartet cannot reliably identify the presence of a three-cycle.

NANUQ32 offers the optional test for the truncated $3_2$ segments through the public NANUQ function in MSCquartets 3.3. It ships as a separate R wrapper with a Python calibration engine. The assumption is multinomial latent counts for each prespecified quartet. A substitution budget contributes the risk of exceeding it to the false-call bound. Ambiguous rows receive unresolved distances. This is a draft method and working integration, without a claim of adoption in upstream releases.

[Paper](../../../answers/packages/nanuq.5-exact-cycle-test/docs/paper.pdf) · [Proof map](../../../answers/packages/nanuq.5-exact-cycle-test/docs/FORMALIZATION.md) · [NANUQ wrapper](../../../answers/packages/nanuq.5-exact-cycle-test/NANUQ32.R)
