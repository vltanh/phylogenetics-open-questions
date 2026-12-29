// Included inside the public part of the pinned ProbabilisticModel class.
// Only the pair-posterior calculation is replaced. The native code supplies
// all states, transition/endpoint weights, and emission parameters.
VF *ComputeBoundaryPosteriorMatrix(Sequence *x, Sequence *y, bool local) const {
  const int n = x->GetLength(), m = y->GetLength();
  auto a = x->GetDataPtr(), b = y->GetDataPtr();
  const size_t row = static_cast<size_t>(m) + 1;
  const size_t cells = (static_cast<size_t>(n) + 1) * row;
  auto index = [row](int i, int j, int k) {
    return (static_cast<size_t>(i) * row + j) * NumMatrixTypes + k;
  };
  auto xstep = [](int k) { return k == 0 || k % 2 == 1; };
  auto ystep = [](int k) { return k == 0 || k % 2 == 0; };

  // Factoring out the independent background of the whole word pair
  // leaves insertion emissions and independent flanks at relative weight one.
  VF emission(cells, LOG_ZERO);
  for (int i = 1; i <= n; ++i) {
    const unsigned char ai = a[i];
    for (int j = 1; j <= m; ++j) {
      const unsigned char bj = b[j];
      emission[static_cast<size_t>(i) * row + j] =
        matchProb[ai][bj] - insProb[ai][0] - insProb[bj][0];
    }
  }
  VF forward(cells * NumMatrixTypes, LOG_ZERO);
  VF backward(cells * NumMatrixTypes, LOG_ZERO);
  float total = LOG_ZERO;
  for (int i = 0; i <= n; ++i) {
    for (int j = 0; j <= m; ++j) {
      for (int k = 0; k < NumMatrixTypes; ++k) {
        const int p = i - xstep(k), q = j - ystep(k);
        if (p < 0 || q < 0)
          continue;
        float score = (local || (p == 0 && q == 0)) ? initialDistribution[k] : LOG_ZERO;
        for (int h = 0; h < NumMatrixTypes; ++h) {
          if (transProb[h][k] > LOG_ZERO)
            LOG_PLUS_EQUALS(score, forward[index(p, q, h)] + transProb[h][k]);
        }
        if (k == 0)
          score += emission[static_cast<size_t>(i) * row + j];
        forward[index(i, j, k)] = score;
        if (local || (i == n && j == m))
          LOG_PLUS_EQUALS(total, score + initialDistribution[k]);
      }
    }
  }
  for (int i = n; i >= 0; --i) {
    for (int j = m; j >= 0; --j) {
      for (int h = 0; h < NumMatrixTypes; ++h) {
        float score = (local || (i == n && j == m)) ? initialDistribution[h] : LOG_ZERO;
        for (int k = 0; k < NumMatrixTypes; ++k) {
          const int p = i + xstep(k), q = j + ystep(k);
          if (p <= n && q <= m && transProb[h][k] > LOG_ZERO) {
            const float match = k == 0 ? emission[static_cast<size_t>(p) * row + q] : 0;
            LOG_PLUS_EQUALS(score, transProb[h][k] + match + backward[index(p, q, k)]);
          }
        }
        backward[index(i, j, h)] = score;
      }
    }
  }
  auto posterior = new VF(cells, 0);
  for (int i = 1; i <= n; ++i) {
    for (int j = 1; j <= m; ++j) {
      const auto state = index(i, j, 0);
      (*posterior)[static_cast<size_t>(i) * row + j] =
        EXP(min(LOG_ONE, forward[state] + backward[state] - total));
    }
  }
  return posterior;
}
