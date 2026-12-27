# Mismatch profiles and relatedness

[Chan et al.](https://doi.org/10.1038/srep06504) discuss conversion of profile similarity into evolutionary relatedness on page 7. Their [supplementary note](https://static-content.springer.com/esm/art%3A10.1038%2Fsrep06504/MediaObjects/41598_2014_BFsrep06504_MOESM1_ESM.pdf) defines the Hamming-ball expansion including the observed word. Their normalized logarithmic score uses the cross score and self scores. A projected score uses more information from each underlying profile.

[Leslie et al.](https://doi.org/10.1093/bioinformatics/btg431) describe mismatch kernels. [Allman, Rhodes and Sullivant](https://doi.org/10.1089/cmb.2015.0216), Theorem 2.1, give the ordinary word-count correction recovered at radius zero. [Morgenstern et al.](https://doi.org/10.1186/s13015-015-0032-x) estimate distances using spaced-word matches. [O’Donnell](https://arxiv.org/abs/2105.10386) gives background on product characters and noise stability.

[Fan, Legried and Roch](https://doi.org/10.1214/22-AAP1805) prove an obstruction for topology recovery from fixed-length word counts in a two-state model. The estimator in Theorem 7.1 requires growing word length and growing window count under a uniform DNA model.
