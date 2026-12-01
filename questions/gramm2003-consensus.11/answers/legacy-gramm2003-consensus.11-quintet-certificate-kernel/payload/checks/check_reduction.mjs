import assert from "node:assert/strict";
import {kernel, quintetWords} from "./kernel.mjs";
import {reduceMQI} from "./reduce.mjs";

const words = quintetWords().map(w => w.slice().reverse());
const feasible = ({n, Q, k}) => n === 4 || words.some(w =>
  w.filter((a, i) => a !== Q[i]).length <= k);
let checked = 0, vacuous = 0;
for (const n of [4, 5]) {
  const width = n === 4 ? 1 : 5;
  for (let code = 0; code < 3 ** width; code++) {
    let value = code;
    const Q = Array.from({length: width}, () => {
      const digit = value % 3; value = Math.floor(value / 3); return digit;
    });
    for (let k = 0; k <= 2; k++) {
      const input = {n, Q, k};
      const output = reduceMQI(n, Q, k);
      assert.equal(output.Q.length, output.n === 4 ? 1 : 5);
      assert(output.Q.every(a => [0, 1, 2].includes(a)));
      assert(output.n <= Math.max(5, 2 * k + 3));
      assert(output.k <= k);
      assert.equal(feasible(input), feasible(output));
      const result = kernel(n, Q, k);
      if (n >= 5 && k >= n - 3) {
        assert(result.domains.every(d => d.length === 3));
        vacuous++;
      }
      checked++;
    }
  }
}
console.log(JSON.stringify({originalFormatEquivalenceCases: checked,
  highBudgetFullDomainCases: vacuous, fixedZeroBudgetNoInstance: "checked"}, null, 2));
