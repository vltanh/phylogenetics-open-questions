# Witness scales and open cases

For shapes from 1/2 to 4 the geometric law in Theorem 6 works at every positive support size with R = 2²⁰. At tᵢ the scaled moments lie between 1/e and 1/e + p, where p = 25/(R−1). The scaled curvature numerator is at least 1/9 − 4(2p + p²).

At sᵢ put c = 1/4 and d = 22/R + 1/(R−1) + 720R/(R³−1). Since log(R/c) = 22 log 2 lies strictly between 1 and 22, the scaled first moment is at most c + d and the product of the scaled zeroth and second moments is at least (1 + c − d)c. This product exceeds (c + d)². The upper bound for the numerator therefore decreases with shape and is negative even at 1/2. The exact inequalities are in `checks/verify.py`.

The support argument does not give an exact root-isolation algorithm for noncommensurable real input. It leaves open which restrictions on continuous rate densities force a uniform bound on sign changes.
