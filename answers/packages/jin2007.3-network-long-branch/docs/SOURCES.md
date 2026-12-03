# Source audit

Jin, Nakhleh, Snir and Tuller, Section 6, p. e128, ask whether the
long-branch attraction pathology extends from trees to networks.
Definition 1, p. e124, takes a minimum over displayed trees separately
at each site and sums the resulting Hamming-edge scores.
Section 4 describes fixed-tree parsimony with a given backbone and
the addition of transfer edges. The draft supplies the true backbone
and event count. It compares scores using the actual sitewise criterion,
with the exact optimal displays identifiable from quartet pattern counts.
[Jin et al. 2007](https://doi.org/10.1093/bioinformatics/btl313) and
[author PDF](https://www.cs.tau.ac.il/research/tamir.tuller/Publications/eccb06.pdf).

Jin et al. 2006, Section 2 and Eq. (4), specify weighted mixtures over
the per-site displayed-tree likelihoods, with branch substitution
probabilities and an instantaneous transfer. The draft uses this as
a generating model, with both switch weights positive, and applies the
2007 parsimony criterion for estimation. A four-state equal-input model
in the example is exactly Jukes–Cantor.
[Jin et al. 2006](https://doi.org/10.1093/bioinformatics/btl452).

Felsenstein, Figure 3, pp. 406–407, establishes positively misleading
tree parsimony under a two-state model with two long branches.
The draft keeps the true backbone fixed and demonstrates a strict preference
for a different possible one-transfer network. Fischer et al. distinguish
hardwired and softwired parsimony. Bryant et al., Section 3.2, analyze
optimum softwired networks and unrestricted search; they cite the fixed-tree
studies separately. Pardi and Scornavacca's blockwise parsimony objective
uses one best displayed tree per nonrecombining alignment block and their
identifiability arguments concern equal display sets. The new score
separation arises between unequal sets and persists for each fixed block
length under either independent sites or independent block switchings.
[Felsenstein](https://doi.org/10.1093/sysbio/27.4.401),
[Fischer et al.](https://doi.org/10.1137/140959948),
[Bryant et al.](https://doi.org/10.1016/j.jtbi.2017.01.013),
and [Pardi–Scornavacca](https://doi.org/10.1371/journal.pcbi.1004135).

The all-state repository audit checked the question ID and the network
parsimony, long-branch and quartet-mixture formulations. The construction
uses only synthetic taxa and model inputs. The estimate concerns the
displayed split set and does not distinguish several networks that happen
to share that set.
