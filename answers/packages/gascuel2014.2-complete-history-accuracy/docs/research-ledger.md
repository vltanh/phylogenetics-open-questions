# Reconstruction models

[Steel](https://doi.org/10.1016/0166-218X(90)90058-K) gives binary score enumeration. A likelihood maximum over hidden assignments converts the weighted score distribution into the average optimal probability of recovering every hidden state.

[Pupko et al.](https://doi.org/10.1093/oxfordjournals.molbev.a026369) give the joint reconstruction recursion. [Felsenstein](https://doi.org/10.1007/BF01734359) gives likelihood pruning. The heterogeneous algorithm groups observation patterns by these messages. For a marked edge it propagates the event kernel and its complement separately.

The complete binary endpoint-change vector is equivalent to the hidden states given observed leaves. For general known finite-state transitions the individual edge calculation uses joint event and transition probabilities. This handles additive edge loss. Joint recovery of a vector of within-edge events and inference with unknown parameters remain outside the result.
