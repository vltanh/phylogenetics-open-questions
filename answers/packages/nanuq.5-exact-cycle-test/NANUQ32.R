# Extra test for the truncated three-cycle model in the NANUQ workflow.
NANUQ32 <- function(genedata, alpha = .05, beta = .80, level32 = "1/20",
                    test32 = TRUE, family = TRUE, exact = TRUE, budget = 100L,
                    epsilon = 0, taxonnames = NULL, python = "python3",
                    engine = "nanuq32.py", nanuq = MSCquartets::NANUQ,
                    errors = 0L) {
    level <- function(x) is.numeric(x) && length(x) == 1 && is.finite(x) && 0 < x && x < 1
    flag <- function(x) is.logical(x) && length(x) == 1 && !is.na(x)
    stopifnot(level(alpha), level(beta), flag(test32), flag(family), flag(exact))
    get_counts <- function(tab) {
        cols <- c("12|34", "13|24", "14|23")
        stopifnot(is.matrix(tab), is.numeric(tab), nrow(tab) > 0,
                  !anyDuplicated(colnames(tab)), all(cols %in% colnames(tab)))
        counts <- tab[, cols, drop = FALSE]
        if (any(!is.finite(counts)) || any(counts != trunc(counts)) ||
            any(counts < 0) || any(rowSums(counts) <= 0) || any(rowSums(counts) >= 2^53)) {
            stop("Supply resolved integer counts, with each total positive and below 2^53.")
        }
        counts
    }
    run <- function(tab) nanuq(tab, alpha = alpha, beta = beta, plot = FALSE, outfile = NULL)
    if (is.matrix(genedata)) {
        if (test32) get_counts(genedata)
        out <- run(genedata)
    } else {
        out <- nanuq(genedata, alpha = alpha, beta = beta, plot = FALSE, outfile = NULL,
                     omit = TRUE, epsilon = epsilon, taxonnames = taxonnames)
    }
    if (!test32) return(invisible(out))
    tab <- out$pTable
    counts <- get_counts(tab)
    stopifnot(length(level32) == 1, is.numeric(budget), length(budget) == 1,
              is.finite(budget), budget >= 0, budget == trunc(budget),
              is.numeric(errors), length(errors) == 1, is.finite(errors),
              errors >= 0, errors < 2^53, errors == trunc(errors),
              all(is.finite(tab[, c("p_star", "p_T3")])))
    rows <- apply(counts, 1, function(y) paste(sprintf("%.0f", y), collapse = "\t"))
    args <- c("-B", shQuote(normalizePath(engine, mustWork = TRUE)),
              "--level", shQuote(as.character(level32)), "--budget", sprintf("%.0f", budget),
              "--errors", sprintf("%.0f", errors))
    if (!family) args <- c(args, "--per-row")
    if (!exact) args <- c(args, "--bounded")
    reply <- system2(python, args, input = rows, stdout = TRUE)
    if (!is.null(attr(reply, "status"))) stop("Three-cycle test failed.")
    screen <- read.delim(text = reply, colClasses = "character", quote = "")
    stopifnot(nrow(screen) == nrow(tab), all(screen$decision %in% c("reject", "retain", "undecided")))
    star <- tab[, "p_star"] > beta
    tree <- !star & tab[, "p_T3"] > alpha
    ambiguous <- !star & !tree & screen$decision != "reject"
    screen$call <- ifelse(star, "star", ifelse(tree, "tree",
                          ifelse(ambiguous, "ambiguous", "four_cycle")))
    screen$errors <- errors
    out$screen32 <- screen
    out$baseline <- out$dist
    if (any(ambiguous)) {
        # Route ambiguous rows through the unresolved-distance branch on a private copy.
        tab[ambiguous, "p_star"] <- 1
        out$dist <- run(tab)$dist
    }
    invisible(out)
}
