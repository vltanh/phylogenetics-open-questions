"""Post-filter adaptive selection using a local-alignment distance callback."""

import heapq


def eager_threshold(initial, distance, threshold):
    """Reference method; smaller input index breaks ties."""
    remaining = {i: score for i, score in enumerate(initial) if score >= threshold}
    chosen = []
    while remaining:
        pivot = max(remaining, key=lambda i: (remaining[i], -i))
        chosen.append(pivot)
        del remaining[pivot]
        for candidate, score in list(remaining.items()):
            refined = min(score, distance(candidate, pivot))
            if refined < threshold:
                del remaining[candidate]
            else:
                remaining[candidate] = refined
    return chosen


def lazy_threshold(initial, distance, threshold):
    """Return exactly the reference list while delaying expensive pair scores."""
    heap = [(-score, candidate, 0) for candidate, score in enumerate(initial)
            if score >= threshold]
    heapq.heapify(heap)
    chosen = []
    while heap:
        neg_bound, candidate, stamp = heapq.heappop(heap)
        if stamp == len(chosen):
            chosen.append(candidate)
            continue
        score = -neg_bound
        for offset in range(len(chosen) - 1, stamp - 1, -1):
            score = min(score, distance(candidate, chosen[offset]))
            if score < threshold:
                break
        if score >= threshold:
            heapq.heappush(heap, (-score, candidate, len(chosen)))
    return chosen


def greedy_cover(initial, distance, threshold):
    """Minimize the number added approximately, allowing any pool item as a center."""
    uncovered = {i for i, score in enumerate(initial) if score >= threshold}
    if not uncovered:
        return []
    neighborhoods = [
        {candidate for candidate in uncovered
         if candidate == center or distance(candidate, center) < threshold}
        for center in range(len(initial))
    ]
    chosen = []
    while uncovered:
        center = max(range(len(neighborhoods)), key=lambda i: len(neighborhoods[i] & uncovered))
        covered = neighborhoods[center] & uncovered
        chosen.append(center)
        uncovered -= covered
    return chosen
