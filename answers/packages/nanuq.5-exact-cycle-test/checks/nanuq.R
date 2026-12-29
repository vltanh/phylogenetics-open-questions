args <- commandArgs(trailingOnly = TRUE)
source("NANUQ32.R")
if (length(args)) {
    # Exercise the release's matrix path without loading tree parsing and graphics packages.
    path <- args[[1]]
    files <- file.path(path, c("TreeQuartetHypTest.R", "StarQuartetHypTest.R", "NANUQ.R", "sysdata.rda"))
    hashes <- c("09d9ba133ee4ef950a967603688cbcc7d467ec089a8371385a08a4fce39638f5",
                "a989ab461e1b389ddba1a32d7cd0e97e79776d70ab626254576d711089892072",
                "aa7005a05c5dfe50aedf552c72e4bb28b45aca883b4620399618105aa60a34db",
                "1520453c2ec5a1e0349e7cb45ede9e59a7de00913365f7a9ce706225dc0164e1")
    stopifnot(all(unname(tools::sha256sum(files)) == hashes))
    env <- new.env()
    load(files[4], envir = env)
    for (file in files[1:3]) sys.source(file, envir = env)
    base <- env$NANUQ
} else {
    stopifnot(as.character(packageVersion("MSCquartets")) == "3.3")
    base <- MSCquartets::NANUQ
}
set.seed(1165)
taxa <- 1 - diag(5)
colnames(taxa) <- LETTERS[1:5]
counts <- rbind(c(60, 60, 30), c(40, 40, 0), c(20, 20, 20), c(50, 5, 5), c(42, 39, 0))
colnames(counts) <- c("12|34", "13|24", "14|23")
data <- cbind(taxa, counts)
out <- NANUQ32(data, nanuq = base)
expected <- c("ambiguous", "four_cycle", "star", "tree", "four_cycle")
stopifnot(identical(out$screen32$call, expected), all(out$screen32$level == "1/100"),
          out$pTable[1, "p_T3"] < .05, out$pTable[1, "p_star"] < .8,
          out$screen32$lower[1] == "1", out$screen32$upper[1] == "1")
plain <- NANUQ32(out$pTable, test32 = FALSE, nanuq = base)
stopifnot(identical(plain$pTable, out$pTable), identical(plain$dist, out$baseline))
delta <- matrix(0, 5, 5, dimnames = dimnames(out$dist))
delta[2:5, 2:5] <- rbind(c(0, 3, 3, 2), c(3, 0, 2, 3), c(3, 2, 0, 3), c(2, 3, 3, 0))
stopifnot(identical(out$dist - out$baseline, delta))
one <- out$pTable[1, -1, drop = FALSE]
one[1, 5:7] <- c(10, 9, 1)
one[1, c("p_T3", "p_star")] <- 0
tied <- NANUQ32(one, level32 = "11/50", budget = 0, nanuq = base)
stopifnot(tied$screen32$decision == "reject", tied$screen32$call == "four_cycle")
sensitive <- NANUQ32(one, level32 = "11/50", budget = 0, nanuq = base, errors = 1L)
stopifnot(sensitive$screen32$decision == "retain", sensitive$screen32$call == "ambiguous",
          sensitive$screen32$errors == 1L, identical(sensitive$pTable, tied$pTable))
limited <- NANUQ32(one, level32 = "11/50", budget = 0, exact = FALSE, nanuq = base)
stopifnot(limited$screen32$decision == "undecided", limited$screen32$call == "ambiguous")
one[1, 5:7] <- c(9.5, 9.5, 1)
stopifnot(inherits(try(NANUQ32(one, nanuq = base), silent = TRUE), "try-error"))
message("NANUQ tests passed for counts, screening, distance changes and bounded decisions.")
