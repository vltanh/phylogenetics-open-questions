# Placement from filtered matches

[The question](../../../questions/app-spam.1.json) asks for placement and uncertainty from paired summaries. The candidate set consists of attachment edges on a fixed tree. The method presumes a fixed collection protocol and the same reference names across queries.

The theoretical method starts at the per-reference summaries on a fixed tree. It uses exchangeable labelled queries with fixed bins and offsets or a supplied joint model. Rank coverage is conditional on the group, with no guarantee for fixed training data or a fixed true edge. Biological performance and integration with a sequence collector remain untested.
