//! Sparse replacement for WITCH-NG's `src/matching.rs` at
//! 301643d86d5eca66d294ac8a2dc2dd119fa3ef42.
//!
//! The score recurrence uses binary64 arithmetic with finite inputs and
//! finite candidate sums. The tests compare complete mappings with a dense
//! implementation on the same compressed coordinates.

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

// The prefix winner has largest score, then smallest row and largest column.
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

// An exact column breaks ties in favor of the largest row.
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

#[cfg(test)]
mod tests {
    use super::*;

    fn dense(n: usize, map: &AHashMap<(u32, u32), f64>) -> Vec<i32> {
        let mut rows: Vec<_> = map.keys().map(|k| k.0).collect();
        let mut cols: Vec<_> = map.keys().map(|k| k.1).collect();
        rows.sort_unstable();
        cols.sort_unstable();
        rows.dedup();
        cols.dedup();
        let (mut i, mut j) = (rows.len(), cols.len());
        let mut dp = vec![vec![0.0; j+1]; i+1];
        let mut back = vec![vec![0u8; j+1]; i+1];
        for (r, &row) in rows.iter().enumerate() {
            for (c, &col) in cols.iter().enumerate() {
                let weight = map.get(&(row,col)).copied().unwrap_or(0.0);
                let diag = if weight > 0.0 { dp[r][c] + weight } else { -1.0 };
                let up = dp[r][c+1];
                let left = dp[r+1][c];
                let (score, dir) = if diag >= up && diag >= left {
                    (diag, 0)
                } else if up >= left {
                    (up, 1)
                } else {
                    (left, 2)
                };
                dp[r+1][c+1] = score;
                back[r+1][c+1] = dir;
            }
        }
        let mut result = vec![-1; n];
        while i > 0 && j > 0 {
            match back[i][j] {
                0 => {
                    i -= 1;
                    j -= 1;
                    result[rows[i] as usize] = cols[j] as i32;
                }
                1 => i -= 1,
                _ => j -= 1,
            }
        }
        result
    }

    fn check(shape: (usize, usize), map: AHashMap<(u32, u32), f64>) {
        let expected = dense(shape.0, &map);
        let got = solve_matching_problem(shape, map.clone());
        assert_eq!(expected, got, "shape {shape:?}, weights {map:?}");
    }

    #[test]
    fn compressed_ties() {
        for (r,c,values) in [
            (2,3,&[-1.0,0.0,1.0,2.0][..]),
            (3,3,&[0.0,1.0][..]),
        ] {
            let base = values.len()+1;
            for mut code in 0..base.pow(r*c) {
                let mut weights = AHashMap::new();
                for k in 0..r*c {
                    if let Some(&weight) = values.get(code%base) {
                        weights.insert((2*(k/c)+1, 3*(k%c)),weight);
                    }
                    code /= base;
                }
                check(((2*r+1) as usize,(3*c) as usize), weights);
            }
        }
    }

    #[test]
    fn absorbed_and_zero_boundary() {
        let mut data = AHashMap::new();
        data.insert((0, 0), (1u64 << 53) as f64);
        data.insert((1, 1), 1.0);
        data.insert((1, 2), 0.5);
        check((2, 3), data.clone());
        assert_eq!(solve_matching_problem((2, 3), data), vec![0, 2]);

        // A zero key moves the right boundary without admitting a diagonal.
        let mut data = AHashMap::new();
        data.insert((0, 0), 1.0);
        data.insert((1, 0), 1.0);
        check((2, 2), data.clone());
        assert_eq!(solve_matching_problem((2, 2), data.clone()), vec![-1, 0]);
        data.insert((0, 1), 0.0);
        check((2, 2), data.clone());
        assert_eq!(solve_matching_problem((2, 2), data), vec![0, -1]);
    }

    #[test]
    fn rounded_ties() {
        let mut state = 506u64;
        let mut draw = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as usize
        };
        let values = [-0.0, 0.1, 0.2, 0.3, 1.0, 2.0, (1u64<<53) as f64,
                      f64::from_bits(1), f64::MIN_POSITIVE];
        for _ in 0..5000 {
            let shape = (draw()%18, draw()%19);
            let mut map = AHashMap::new();
            for i in 0..shape.0 {
                for j in 0..shape.1 {
                    if draw()%3 == 0 {
                        map.insert((i as u32,j as u32),values[draw()%values.len()]);
                    }
                }
            }
            check(shape, map);
        }
    }

    #[test]
    #[should_panic(expected = "accumulated score overflow")]
    fn reject_overflow() {
        let mut map = AHashMap::new();
        map.insert((0,0),f64::MAX);
        map.insert((1,1),f64::MAX);
        solve_matching_problem((2,2),map);
    }
}
