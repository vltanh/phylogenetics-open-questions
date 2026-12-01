import {kernel} from "./kernel.mjs";

// Complete unweighted MQI: one 0/1/2 entry per lexicographic four-subset.
// Return an instance of the same problem, including when preprocessing decides it.
export function reduceMQI(n, Q, k) {
  const result = kernel(n, Q, k);
  if (result.status === "YES") return {n: 4, Q: [0], k: 0};
  // One error from the all-zero quintet cannot be a valid quintet word:
  // the table's minimum distance is two. This fixed instance is NO at k=0.
  if (result.status === "NO") return {n: 5, Q: [0, 0, 0, 0, 1], k: 0};
  return {n, Q: Q.slice(), k};
}
