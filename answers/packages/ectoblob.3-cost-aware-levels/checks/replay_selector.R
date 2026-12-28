# Execute the score-list assignments and selector expressions from MSCquartets 3.3.
args <- commandArgs(trailingOnly = TRUE)
stopifnot(length(args) == 1L)
digest <- "db11468fa4c5d7da8c226a4968e936ca2c4dd90163e87232f47df6b23ec8a1b1"
stopifnot(tools::sha256sum(args[[1L]]) == digest)
file_code <- parse(file = args[[1L]])

for (kind in c("bi", "quad", "mul")) {
    fn <- paste0("ECToBlob_", kind)
    location <- which(vapply(as.list(file_code), function(expr) {
        identical(expr[[2L]], as.name(fn))
    }, logical(1)))
    stopifnot(length(location) == 1L)
    statements <- as.list(file_code[[location]][[3L]][[3L]])
    heads <- vapply(statements, function(expr) deparse(expr)[[1L]], character(1))
    initial <- which(heads == "pTreeList = c(pTree)")
    after <- which(heads == "pTreeList = c(pTreeList, pTree)")
    select <- which(heads == "if (!is.na(alpha)) {")
    stopifnot(length(initial) == 1L, length(after) == 1L, length(select) == 1L,
              initial < after, after < select)

    indices <- function(before, terminal, level) {
        env <- new.env(parent = baseenv())
        env$pTree <- before
        env$alpha <- level
        env$out <- list()
        eval(statements[[initial]], env)
        env$pTree <- terminal
        eval(statements[[after]], env)
        eval(statements[[select]], env)
        stopifnot(identical(env$pTreeList, c(before, terminal)))
        c(env$out$indexEarly, env$out$indexLate)
    }

    stopifnot(all(indices(0.4, 1, 0.05) == c(1, 1)),
              all(indices(0.05, 1, 0.05) == c(2, 1)),
              all(indices(0.001, 1, 0.05) == c(2, 2)))
    message(fn, " selector replay passed")
}
