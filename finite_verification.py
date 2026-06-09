"""Finite verifier for the amazon-threshold constructions.

This script accompanies the paper
"A Closed-Form Proof of the Sharp Independence Threshold for the Amazon
Chessboard Graph". It uses only the Python standard library. The finite
seed permutations are stored separately in seeds.json.
"""

from itertools import combinations


def is_amazon_permutation(pi):
    """Check that a permutation gives a non-attacking amazon placement."""
    n = len(pi)
    if sorted(pi) != list(range(n)):
        return False
    if len({pi[i] - i for i in range(n)}) != n:
        return False
    if len({pi[i] + i for i in range(n)}) != n:
        return False
    for i in range(n - 1):
        if abs(pi[i + 1] - pi[i]) == 2:
            return False
    for i in range(n - 2):
        if abs(pi[i + 2] - pi[i]) == 1:
            return False
    return True


def independence_number(n):
    """Exact branch-and-bound computation used only for n <= 9."""
    squares = [(r, c) for r in range(n) for c in range(n)]
    adj = {v: set() for v in squares}
    for x, y in combinations(squares, 2):
        dr = abs(x[0] - y[0])
        dc = abs(x[1] - y[1])
        same_line = (x[0] == y[0] or x[1] == y[1] or dr == dc)
        knight = (sorted((dr, dc)) == [1, 2])
        if same_line or knight:
            adj[x].add(y)
            adj[y].add(x)

    best = 0

    def search(candidates, chosen):
        nonlocal best
        if chosen + len(candidates) <= best:
            return
        if not candidates:
            best = max(best, chosen)
            return
        v = max(candidates, key=lambda u: len(adj[u] & candidates))
        search(candidates - {v}, chosen)
        search(candidates - adj[v] - {v}, chosen + 1)

    search(set(squares), 0)
    return best


def affine(n):
    """Affine construction used for odd n coprime to 6."""
    return [(3 * i) % n for i in range(n)]


def deletion_affine(n):
    """Deletion shortcut for n == 0 or 4 (mod 6), deleting (0, 0) from order n+1."""
    pi = affine(n + 1)
    return [pi[i] - 1 for i in range(1, n + 1)]


def mult3_odd(m):
    """Construction for n = 3m, m odd, m >= 7."""
    pi = [None] * (3 * m)
    for t in range(3):
        for a in range(m):
            pi[t * m + a] = 3 * ((a + t + 2) % m) + t
    return pi


def class_30k2(k):
    """Three-block construction for n = 30k + 2."""
    m, n = 10 * k + 1, 30 * k + 2
    pi = [None] * n
    # s is the wrap position in block B; t is the wrap position in block C.
    s, t = (4 * k - 1, 2 * k - 1) if k % 2 else (4 * k + 1, 10 * k - 1)
    for a in range(m):
        pi[a] = 3 * (m - 1 - a)
        pi[m + a] = 3 * ((s - a) % m) + 1
    for a in range(m - 1):
        pi[2 * m + a] = 3 * ((t - a) % (m - 1)) + 2
    return pi


def class_30k8(k):
    """Three-block construction for n = 30k + 8."""
    m, n = 10 * k + 3, 30 * k + 8
    pi = [None] * n
    if k % 2:
        # s is the wrap position in block B; t=m-2 means no wrap in block C.
        s = 5 * k if k % 4 == 1 else 5 * k + 2
        t = m - 2
    else:
        # s is the wrap position in block B; t is the wrap position in block C.
        s, t = 4 * k - 1, 2 * k - 3
    for a in range(m):
        pi[a] = 3 * (m - 1 - a)
        pi[m + a] = 3 * ((s - a) % m) + 1
    for a in range(m - 1):
        pi[2 * m + a] = 3 * ((t - a) % (m - 1)) + 2
    return pi


def class_30k14(k):
    """Three-block construction for n = 30k + 14, k >= 2."""
    m, n = 10 * k + 5, 30 * k + 14
    pi = [None] * n
    # s is the wrap position in block B; t is the wrap position in block C.
    s, t = (4 * k + 1, m - 2) if k % 2 == 0 else (4 * k - 1, 2 * k - 1)
    for a in range(m):
        pi[a] = 3 * (m - 1 - a)
        pi[m + a] = 3 * ((s - a) % m) + 1
    for a in range(m - 1):
        pi[2 * m + a] = 3 * ((t - a) % (m - 1)) + 2
    return pi


def class_30k20(k):
    """Three-block construction for n = 30k + 20, k odd or k >= 4."""
    m, n = 10 * k + 7, 30 * k + 20
    pi = [None] * n
    # s is the wrap position in block B; t is the wrap position in block C.
    if k % 2:
        s, t = 4 * k + 1, m - 2
    else:
        s, t = 4 * k - 1, 2 * k - 3
    for a in range(m):
        pi[a] = 3 * (m - 1 - a)
        pi[m + a] = 3 * ((s - a) % m) + 1
    for a in range(m - 1):
        pi[2 * m + a] = 3 * ((t - a) % (m - 1)) + 2
    return pi


def class_30k26(k):
    """Three-block construction for n = 30k + 26, k >= 2."""
    m, n = 10 * k + 9, 30 * k + 26
    pi = [None] * n
    if k % 2 == 0:
        # s=4k+1 is the wrap position in block B; block C has no wrap.
        for a in range(m):
            pi[a] = 3 * (m - 1 - a)
            pi[m + a] = 3 * ((4 * k + 1 - a) % m) + 1
        for a in range(m - 1):
            pi[2 * m + a] = 3 * (m - 2 - a) + 2
    else:
        # The wrap positions are in block A, block B, and block C respectively.
        for a in range(m):
            pi[a] = 3 * ((6 * k + 6 - a) % m)
            pi[m + a] = 3 * ((1 - a) % m) + 1
        for a in range(m - 1):
            pi[2 * m + a] = 3 * ((2 * k + 1 - a) % (m - 1)) + 2
    return pi

def load_seeds(path=None):
    """Load the finite seed permutations from seeds.json."""
    import json
    from pathlib import Path

    if path is None:
        path = Path(__file__).with_name("seeds.json")
    else:
        path = Path(path)
    data = json.loads(path.read_text(encoding="utf-8"))
    return {int(n): values for n, values in data.items()}


seeds = load_seeds()


def construct(n):
    """Return the construction used in the coverage table for n >= 10."""
    if n in seeds:
        return seeds[n]
    if n % 2 == 1 and n % 3 != 0 and n >= 11:
        return affine(n)
    if n % 6 in (0, 4) and n >= 10:
        return deletion_affine(n)
    if n % 6 == 3:
        m = n // 3
        if m % 2 == 1 and m >= 7:
            return mult3_odd(m)
    k, r = divmod(n, 30)
    if r == 2 and k >= 1:
        return class_30k2(k)
    if r == 8 and k >= 1:
        return class_30k8(k)
    if r == 14 and k >= 2:
        return class_30k14(k)
    if r == 20 and (k % 2 == 1 or k >= 4):
        return class_30k20(k)
    if r == 26 and k >= 2:
        return class_30k26(k)
    raise ValueError(f"no construction available for n={n}")


def main():
    """Run the finite and parametric checks quoted in the paper."""
    assert [independence_number(n) for n in range(1, 10)] == [1, 1, 1, 2, 4, 4, 5, 6, 8]

    for n, pi in seeds.items():
        assert is_amazon_permutation(pi), n

    # For n >= 10, the script certifies the lower-bound constructions.
    # The matching upper bound alpha(M_n) <= n is the row-bound proposition in the paper.
    for n in range(10, 501):
        assert is_amazon_permutation(construct(n)), n

    for m in range(7, 102, 2):
        assert is_amazon_permutation(mult3_odd(m)), m
    for k in range(1, 51):
        assert is_amazon_permutation(class_30k2(k)), k
        assert is_amazon_permutation(class_30k8(k)), k
    for k in range(2, 51):
        assert is_amazon_permutation(class_30k14(k)), k
        assert is_amazon_permutation(class_30k26(k)), k
    for k in [k for k in range(1, 51) if k != 2]:
        assert is_amazon_permutation(class_30k20(k)), k

    print("finite and parametric verification passed")


if __name__ == "__main__":
    main()
