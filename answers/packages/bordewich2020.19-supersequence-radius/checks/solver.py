"""Shortest common supersequence by bounded, single-insertion search."""

def subsequence(word, text):
    it = iter(text)
    return all(any(symbol == wanted for symbol in it) for wanted in word)


def insertions(word, target, cap):
    """Yield candidates for a target not covered by word, when both fit the cap."""
    i = j = skips = 0
    while j < len(target) and skips <= cap - len(target):
        if i == len(word):
            yield word + target[j]
            return
        if word[i] == target[j]:
            i += 1
            j += 1
        else:
            yield word[:i] + target[j] + word[i:]
            i += 1
            skips += 1


def search(words, cap):
    """Return a witness of length at most cap, or None. Words are strings."""
    if cap < 0:
        return None
    words = tuple(words)
    anchor = max(words, key=len, default="")
    if len(anchor) > cap:
        return None
    # Use an iterator stack to generate unvisited siblings on demand.
    stack = [iter((anchor,))]
    while stack:
        word = next(stack[-1], None)
        if word is None:
            stack.pop()
            continue
        missing = next((t for t in words if not subsequence(t, word)), None)
        if missing is None:
            return word
        if len(word) < cap:
            stack.append(insertions(word, missing, cap))
    return None


def shortest(words):
    words = tuple(words)
    for cap in range(max(map(len, words), default=0), sum(map(len, words)) + 1):
        result = search(words, cap)
        if result is not None:
            return result
    raise AssertionError("concatenation is a common supersequence")
