// Test that the factored kernel at fixed endpoints agrees with the native
// forward-backward implementation on every nonempty binary word of length ≤5.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

#include "ProbabilisticModel.h"

static std::unique_ptr<Sequence> input(const std::string &text) {
  auto data = new SafeVector<char>();
  data->push_back('@');
  data->insert(data->end(), text.begin(), text.end());
  return std::make_unique<Sequence>(data, text, static_cast<int>(text.size()), 0, 0);
}

int main() {
  VF start(NumMatrixTypes, 0.1f);
  start[0] = 1 - 0.1f * (NumMatrixTypes - 1);
  VF gapOpen(NumInsertStates * 2, 0.08f), gapExtend(NumInsertStates * 2, 0.55f);
  VVF match(256, VF(256, 0.12f));
  match['A']['A'] = match['B']['B'] = 0.38f;
  VF background(256, 0.5f);
  const ProbabilisticModel model(start, gapOpen, gapExtend, match, background);
  std::vector<std::string> texts;
  for (int n = 1; n <= 5; ++n) {
    for (int bits = 0; bits < (1 << n); ++bits) {
      std::string text(n, 'A');
      for (int i = 0; i < n; ++i)
        if (bits & (1 << i))
          text[i] = 'B';
      texts.push_back(text);
    }
  }

  float maxError = 0;
  for (const auto &xText : texts) {
    for (const auto &yText : texts) {
      auto x = input(xText), y = input(yText);
      std::unique_ptr<VF> f(model.ComputeForwardMatrix(x.get(), y.get()));
      std::unique_ptr<VF> b(model.ComputeBackwardMatrix(x.get(), y.get()));
      std::unique_ptr<VF> native(model.ComputePosteriorMatrix(x.get(), y.get(), *f, *b));
      std::unique_ptr<VF> wrapped(model.ComputeBoundaryPosteriorMatrix(x.get(), y.get(), false));
      for (size_t i = 0; i < native->size(); ++i)
        maxError = std::max(maxError, std::abs((*native)[i] - (*wrapped)[i]));
    }
  }

  std::cout << NumInsertStates << " insertion pair(s): " << texts.size() * texts.size()
            << " native/factored word pairs, max posterior error " << maxError << "\n";
  return (maxError < 0.002f) ? 0 : 1;
}
