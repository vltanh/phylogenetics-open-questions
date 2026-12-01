//! Sparse replacement for WITCH-NG's `src/matching.rs` at
//! 301643d86d5eca66d294ac8a2dc2dd119fa3ef42.
//!
//! Source-reviewed research draft; this Rust file has not been compiled.
//! The accompanying Python implementation and independent dense oracle exercise
//! the algorithm, including the diagonal/up/left tie rule.  Inputs must have
//! finite weights, in-range coordinates, and finite accumulated scores.

use ahash::AHashMap;

#[derive(Clone, Copy)]
struct Endpoint {
    row: u32,
    col: u32,
    value: f64,
    parent: Option<usize>,
}

fn value(endpoints: &[Endpoint], endpoint: Option<usize>) -> f64 {
    endpoint.map_or(0.0, |index| endpoints[index].value)
}

// General prefix winner: largest score, smallest row, largest column.
fn general_better(
    endpoints: &[Endpoint],
    left: Option<usize>,
    right: Option<usize>,
) -> Option<usize> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(a), Some(b)) => {
            let x = endpoints[a];
            let y = endpoints[b];
            if x.value > y.value
                || (x.value == y.value
                    && (x.row < y.row || (x.row == y.row && x.col >= y.col)))
            {
                Some(a)
            } else {
                Some(b)
            }
        }
    }
}

// Exact-column winner: largest score, then largest row.
fn column_better(
    endpoints: &[Endpoint],
    left: Option<usize>,
    right: Option<usize>,
) -> Option<usize> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(a), Some(b)) => {
            let x = endpoints[a];
            let y = endpoints[b];
            if x.value > y.value || (x.value == y.value && x.row >= y.row) {
                Some(a)
            } else {
                Some(b)
            }
        }
    }
}

fn prefix(
    boundary: usize,
    tree: &[Option<usize>],
    exact_column: &[Option<usize>],
    endpoints: &[Endpoint],
) -> Option<usize> {
    let mut index = boundary;
    let mut best = None;
    while index > 0 {
        best = general_better(endpoints, best, tree[index]);
        index -= index & index.wrapping_neg();
    }
    // The dense traceback first follows its boundary column.  Its last
    // optimum endpoint there wins over the general prefix winner.
    if boundary > 0 {
        if let Some(candidate) = exact_column[boundary] {
            if endpoints[candidate].value == value(endpoints, best) {
                return Some(candidate);
            }
        }
    }
    best
}

fn insert(
    mut column: usize,
    endpoint: usize,
    tree: &mut [Option<usize>],
    exact_column: &mut [Option<usize>],
    endpoints: &[Endpoint],
) {
    exact_column[column] =
        column_better(endpoints, exact_column[column], Some(endpoint));
    while column < tree.len() {
        tree[column] = general_better(endpoints, tree[column], Some(endpoint));
        let step = column & column.wrapping_neg();
        match column.checked_add(step) {
            Some(next) => column = next,
            None => break,
        }
    }
}

/// Return query-to-backbone matches, preserving the upstream output type.
///
/// All supplied keys participate in coordinate compression, including keys
/// whose weights are nonpositive.  Only strictly positive weights can match.
/// This distinction is necessary for reproducing upstream ties.
pub fn solve_matching_problem(
    shape: (usize, usize),
    weights: AHashMap<(u32, u32), f64>,
) -> Vec<i32> {
    for (&(row, col), &weight) in &weights {
        assert!(weight.is_finite(), "non-finite input weight");
        assert!((row as usize) < shape.0 && (col as usize) < shape.1,
                "coordinate outside alignment dimensions");
        assert!(col <= i32::MAX as u32, "column exceeds output coordinate range");
    }

    let mut columns: Vec<u32> = weights.keys().map(|&(_, col)| col).collect();
    columns.sort_unstable();
    columns.dedup();
    let mut items: Vec<((u32, u32), f64)> = weights.into_iter().collect();
    items.sort_unstable_by_key(|&(coordinate, _)| coordinate);

    let mut tree = vec![None; columns.len() + 1];
    let mut exact_column = vec![None; columns.len() + 1];
    let mut endpoints: Vec<Endpoint> = Vec::with_capacity(items.len());
    let mut start = 0;
    while start < items.len() {
        let row = items[start].0.0;
        let mut stop = start + 1;
        while stop < items.len() && items[stop].0.0 == row {
            stop += 1;
        }

        // Delay every update until the complete row has been queried.
        // Consequently, a chain cannot reuse a query position.
        let mut pending = Vec::with_capacity(stop - start);
        for &((query, col), weight) in &items[start..stop] {
            if weight <= 0.0 {
                continue;
            }
            let rank = columns.binary_search(&col).expect("indexed column") + 1;
            let parent = prefix(rank - 1, &tree, &exact_column, &endpoints);
            let score = value(&endpoints, parent) + weight;
            assert!(score.is_finite(), "accumulated score overflow");
            let endpoint = endpoints.len();
            endpoints.push(Endpoint { row: query, col, value: score, parent });
            pending.push((rank, endpoint));
        }
        for (rank, endpoint) in pending {
            insert(rank, endpoint, &mut tree, &mut exact_column, &endpoints);
        }
        start = stop;
    }

    let mut result = vec![-1; shape.0];
    let mut current = prefix(columns.len(), &tree, &exact_column, &endpoints);
    while let Some(index) = current {
        let endpoint = endpoints[index];
        result[endpoint.row as usize] = endpoint.col as i32;
        current = endpoint.parent;
    }
    result
}
