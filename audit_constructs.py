"""Auxiliary consistency audit for the amazon-threshold constructions.

This script is not a proof ingredient. It imports the verifier functions and
checks the same constructions on a wider finite sample of orders. It also
compares the diagonal endpoint ranges and boundary columns in the table-driven
proof for the classes n == 2 (mod 6) with the actual constructed placements.
"""

from finite_verification import (
    affine,
    class_30k2,
    class_30k8,
    class_30k14,
    class_30k20,
    class_30k26,
    construct,
    deletion_affine,
    is_amazon_permutation,
    mult3_odd,
)


def diagonal_values(pi):
    """Return the ordinary d^- and d^+ values of a row-order placement."""
    return ({pi[i] - i for i in range(len(pi))},
            {pi[i] + i for i in range(len(pi))})


def boundary_columns(pi, m):
    """Return the four boundary column pairs in the 3m-1 block split."""
    return {
        "A_end": (pi[m - 2], pi[m - 1]),
        "B_start": (pi[m], pi[m + 1]),
        "B_end": (pi[2 * m - 2], pi[2 * m - 1]),
        "C_start": (pi[2 * m], pi[2 * m + 1]),
    }


def branch_ranges(pi, m, r, s, t):
    """Return actual d^-/d^+ endpoint data for the table branches."""
    n = len(pi)
    assert n == 3 * m - 1
    specs = [("A", 0, m, r), ("B", m, m, s), ("C", 2 * m, m - 1, t)]
    out = {}
    for name, start, size, wrap in specs:
        if wrap >= size - 1:
            parts = [(name, range(start, start + size))]
        else:
            parts = [
                (f"{name}_lo", range(start, start + wrap + 1)),
                (f"{name}_hi", range(start + wrap + 1, start + size)),
            ]
        for label, rows in parts:
            rows = list(rows)
            dm = [pi[i] - i for i in rows]
            dp = [pi[i] + i for i in rows]
            out[label] = {
                "dm_range": (min(dm), max(dm)),
                "dp_range": (min(dp), max(dp)),
                "dm_mod4": {x % 4 for x in dm},
                "dp_mod2": {x % 2 for x in dp},
                "size": len(rows),
            }
    return out


def check_boundary_certificate(pi, m):
    """Check all possible cross-boundary knight pairs in the 3m-1 split."""
    for left, right in [(m - 1, m), (2 * m - 1, 2 * m)]:
        for i in range(left - 1, left + 1):
            for j in range(right, right + 2):
                if 0 <= i < len(pi) and 0 <= j < len(pi):
                    if abs(i - j) in (1, 2):
                        assert abs(pi[i] - pi[j]) > 2, (len(pi), i, j, pi[i], pi[j])


def check_diagonal_certificate(pi):
    """Check that the ordinary diagonal invariants are pairwise distinct."""
    d_minus, d_plus = diagonal_values(pi)
    n = len(pi)
    assert len(d_minus) == n, (n, "d-")
    assert len(d_plus) == n, (n, "d+")


def check_table_style_certificate(pi, m):
    """Check the diagonal and boundary facts used in the table-driven proof."""
    assert sorted(pi) == list(range(len(pi)))
    check_diagonal_certificate(pi)
    check_boundary_certificate(pi, m)
    return boundary_columns(pi, m)


def item(dm, dp, dm_mod4, dp_mod2):
    """Compact expected branch record for the table audit."""
    return {
        "dm_range": dm,
        "dp_range": dp,
        "dm_mod4": {dm_mod4},
        "dp_mod2": {dp_mod2},
    }


def check_expected_table_row(label, pi, m, r, s, t, expected_branches, expected_boundary):
    """Compare one printed table row with the actual construction."""
    actual = branch_ranges(pi, m, r, s, t)
    assert set(actual) == set(expected_branches), (label, sorted(actual), sorted(expected_branches))
    for branch, expected in expected_branches.items():
        got = actual[branch]
        for key in ["dm_range", "dp_range", "dm_mod4", "dp_mod2"]:
            assert got[key] == expected[key], (label, branch, key, got[key], expected[key])
    got_boundary = boundary_columns(pi, m)
    assert got_boundary == expected_boundary, (label, got_boundary, expected_boundary)
    check_table_style_certificate(pi, m)


def table_cases(k):
    """Yield table-audit cases that are valid for the given k."""
    if k % 2 == 1:
        m = 10 * k + 1
        yield (
            f"30k+2 odd k={k}", class_30k2(k), m, 10 * k, 4 * k - 1, 2 * k - 1,
            {
                "A": item((-10 * k, 30 * k), (10 * k, 30 * k), 2, 0),
                "B_lo": item((1 - 14 * k, 2 * k - 3), (14 * k + 1, 22 * k - 1), 3, 1),
                "B_hi": item((-8 * k, 16 * k), (32 * k + 2, 44 * k + 2), 0, 0),
                "C_lo": item((1 - 22 * k, -14 * k - 3), (22 * k + 3, 26 * k + 1), 3, 1),
                "C_hi": item((1 - 24 * k, 8 * k - 3), (36 * k + 3, 52 * k + 1), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (12 * k - 2, 12 * k - 5),
                "B_end": (12 * k + 4, 12 * k + 1), "C_start": (6 * k - 1, 6 * k - 4),
            },
        )
    else:
        m = 10 * k + 1
        yield (
            f"30k+2 even k={k}", class_30k2(k), m, 10 * k, 4 * k + 1, 10 * k - 1,
            {
                "A": item((-10 * k, 30 * k), (10 * k, 30 * k), 0, 0),
                "B_lo": item((-14 * k - 1, 2 * k + 3), (14 * k + 3, 22 * k + 5), 3, 1),
                "B_hi": item((6 - 8 * k, 16 * k - 2), (32 * k + 8, 44 * k + 4), 2, 0),
                "C": item((1 - 30 * k, 10 * k - 3), (30 * k + 3, 50 * k + 1), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (12 * k + 4, 12 * k + 1),
                "B_end": (12 * k + 10, 12 * k + 7), "C_start": (30 * k - 1, 30 * k - 4),
            },
        )

    if k % 2 == 0:
        m = 10 * k + 3
        yield (
            f"30k+8 even k={k}", class_30k8(k), m, 10 * k + 2, 4 * k - 1, 2 * k - 3,
            {
                "A": item((-10 * k - 2, 30 * k + 6), (10 * k + 2, 30 * k + 6), 2, 0),
                "B_lo": item((-14 * k - 1, 2 * k - 5), (14 * k + 3, 22 * k + 1), 3, 1),
                "B_hi": item((-8 * k - 4, 16 * k + 4), (32 * k + 6, 44 * k + 10), 0, 0),
                "C_lo": item((-22 * k - 1, -14 * k - 13), (22 * k + 5, 26 * k - 1), 3, 1),
                "C_hi": item((-24 * k - 11, 8 * k + 1), (36 * k + 3, 52 * k + 9), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (12 * k - 2, 12 * k - 5),
                "B_end": (12 * k + 4, 12 * k + 1), "C_start": (6 * k - 7, 6 * k - 10),
            },
        )
    elif k % 4 == 1:
        m = 10 * k + 3
        yield (
            f"30k+8 k=1 mod 4 k={k}", class_30k8(k), m, 10 * k + 2, 5 * k, 10 * k + 1,
            {
                "A": item((-10 * k - 2, 30 * k + 6), (10 * k + 2, 30 * k + 6), 0, 0),
                "B_lo": item((-15 * k - 2, 5 * k - 2), (15 * k + 4, 25 * k + 4), 3, 1),
                "B_hi": item((-5 * k - 1, 15 * k + 3), (35 * k + 9, 45 * k + 11), 2, 0),
                "C": item((-30 * k - 5, 10 * k - 1), (30 * k + 9, 50 * k + 11), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (15 * k + 1, 15 * k - 2),
                "B_end": (15 * k + 7, 15 * k + 4), "C_start": (30 * k + 5, 30 * k + 2),
            },
        )
    else:
        m = 10 * k + 3
        yield (
            f"30k+8 k=3 mod 4 k={k}", class_30k8(k), m, 10 * k + 2, 5 * k + 2, 10 * k + 1,
            {
                "A": item((-10 * k - 2, 30 * k + 6), (10 * k + 2, 30 * k + 6), 0, 0),
                "B_lo": item((-15 * k - 4, 5 * k + 4), (15 * k + 6, 25 * k + 10), 3, 1),
                "B_hi": item((5 - 5 * k, 15 * k + 1), (35 * k + 15, 45 * k + 13), 2, 0),
                "C": item((-30 * k - 5, 10 * k - 1), (30 * k + 9, 50 * k + 11), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (15 * k + 7, 15 * k + 4),
                "B_end": (15 * k + 13, 15 * k + 10), "C_start": (30 * k + 5, 30 * k + 2),
            },
        )

    if k >= 2:
        if k % 2 == 1:
            m = 10 * k + 5
            yield (
                f"30k+14 odd k={k}", class_30k14(k), m, 10 * k + 4, 4 * k - 1, 2 * k - 1,
                {
                    "A": item((-10 * k - 4, 30 * k + 12), (10 * k + 4, 30 * k + 12), 2, 0),
                    "B_lo": item((-14 * k - 3, 2 * k - 7), (14 * k + 5, 22 * k + 3), 3, 1),
                    "B_hi": item((-8 * k - 8, 16 * k + 8), (32 * k + 10, 44 * k + 18), 0, 0),
                    "C_lo": item((-22 * k - 7, -14 * k - 11), (22 * k + 11, 26 * k + 9), 3, 1),
                    "C_hi": item((-24 * k - 11, 8 * k + 1), (36 * k + 15, 52 * k + 21), 1, 1),
                },
                {
                    "A_end": (3, 0), "B_start": (12 * k - 2, 12 * k - 5),
                    "B_end": (12 * k + 4, 12 * k + 1), "C_start": (6 * k - 1, 6 * k - 4),
                },
            )
        else:
            m = 10 * k + 5
            yield (
                f"30k+14 even k={k}", class_30k14(k), m, 10 * k + 4, 4 * k + 1, 10 * k + 3,
                {
                    "A": item((-10 * k - 4, 30 * k + 12), (10 * k + 4, 30 * k + 12), 0, 0),
                    "B_lo": item((-14 * k - 5, 2 * k - 1), (14 * k + 7, 22 * k + 9), 3, 1),
                    "B_hi": item((-8 * k - 2, 16 * k + 6), (32 * k + 16, 44 * k + 20), 2, 0),
                    "C": item((-30 * k - 11, 10 * k + 1), (30 * k + 15, 50 * k + 21), 1, 1),
                },
                {
                    "A_end": (3, 0), "B_start": (12 * k + 4, 12 * k + 1),
                    "B_end": (12 * k + 10, 12 * k + 7), "C_start": (30 * k + 11, 30 * k + 8),
                },
            )

    if k % 2 == 1:
        m = 10 * k + 7
        yield (
            f"30k+20 odd k={k}", class_30k20(k), m, 10 * k + 6, 4 * k + 1, 10 * k + 5,
            {
                "A": item((-10 * k - 6, 30 * k + 18), (10 * k + 6, 30 * k + 18), 0, 0),
                "B_lo": item((-14 * k - 7, 2 * k - 3), (14 * k + 9, 22 * k + 11), 3, 1),
                "B_hi": item((-8 * k - 6, 16 * k + 10), (32 * k + 20, 44 * k + 28), 2, 0),
                "C": item((-30 * k - 17, 10 * k + 3), (30 * k + 21, 50 * k + 31), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (12 * k + 4, 12 * k + 1),
                "B_end": (12 * k + 10, 12 * k + 7), "C_start": (30 * k + 17, 30 * k + 14),
            },
        )
    elif k >= 4:
        m = 10 * k + 7
        yield (
            f"30k+20 even k={k}", class_30k20(k), m, 10 * k + 6, 4 * k - 1, 2 * k - 3,
            {
                "A": item((-10 * k - 6, 30 * k + 18), (10 * k + 6, 30 * k + 18), 2, 0),
                "B_lo": item((-14 * k - 5, 2 * k - 9), (14 * k + 7, 22 * k + 5), 3, 1),
                "B_hi": item((-8 * k - 12, 16 * k + 12), (32 * k + 14, 44 * k + 26), 0, 0),
                "C_lo": item((-22 * k - 9, -14 * k - 21), (22 * k + 13, 26 * k + 7), 3, 1),
                "C_hi": item((-24 * k - 23, 8 * k + 5), (36 * k + 15, 52 * k + 29), 1, 1),
            },
            {
                "A_end": (3, 0), "B_start": (12 * k - 2, 12 * k - 5),
                "B_end": (12 * k + 4, 12 * k + 1), "C_start": (6 * k - 7, 6 * k - 10),
            },
        )

    if k >= 2:
        if k % 2 == 1:
            m = 10 * k + 9
            yield (
                f"30k+26 odd k={k}", class_30k26(k), m, 6 * k + 6, 1, 2 * k + 1,
                {
                    "A_lo": item((-6 * k - 6, 18 * k + 18), (6 * k + 6, 18 * k + 18), 0, 0),
                    "A_hi": item((8 * k + 13, 24 * k + 17), (28 * k + 29, 36 * k + 31), 1, 1),
                    "B_lo": item((-10 * k - 9, -10 * k - 5), (10 * k + 11, 10 * k + 13), 1, 1),
                    "B_hi": item((-20 * k - 10, 20 * k + 14), (20 * k + 24, 40 * k + 36), 2, 0),
                    "C_lo": item((-22 * k - 17, -14 * k - 13), (22 * k + 21, 26 * k + 23), 1, 1),
                    "C_hi": item((-24 * k - 17, 8 * k + 3), (36 * k + 33, 52 * k + 43), 3, 1),
                },
                {
                    "A_end": (18 * k + 24, 18 * k + 21), "B_start": (4, 1),
                    "B_end": (10, 7), "C_start": (6 * k + 5, 6 * k + 2),
                },
            )
        else:
            m = 10 * k + 9
            yield (
                f"30k+26 even k={k}", class_30k26(k), m, 10 * k + 8, 4 * k + 1, 10 * k + 7,
                {
                    "A": item((-10 * k - 8, 30 * k + 24), (10 * k + 8, 30 * k + 24), 0, 0),
                    "B_lo": item((-14 * k - 9, 2 * k - 5), (14 * k + 11, 22 * k + 13), 3, 1),
                    "B_hi": item((-8 * k - 10, 16 * k + 14), (32 * k + 24, 44 * k + 36), 2, 0),
                    "C": item((-30 * k - 23, 10 * k + 5), (30 * k + 27, 50 * k + 41), 1, 1),
                },
                {
                    "A_end": (3, 0), "B_start": (12 * k + 4, 12 * k + 1),
                    "B_end": (12 * k + 10, 12 * k + 7), "C_start": (30 * k + 23, 30 * k + 20),
                },
            )



def check_table_case_coverage(max_k=120):
    """Check that the table-audit dispatcher covers exactly the intended rows."""
    for k in range(1, max_k + 1):
        labels = [case[0] for case in table_cases(k)]
        assert len(labels) == len(set(labels)), (k, labels)

        # Always one 30k+2 row and one 30k+8 row.
        assert sum(label.startswith("30k+2 ") for label in labels) == 1, (k, labels)
        assert sum(label.startswith("30k+8 ") for label in labels) == 1, (k, labels)

        # 30k+14 and 30k+26 start at k=2; 30k+20 skips the even seed cases.
        assert sum(label.startswith("30k+14 ") for label in labels) == (1 if k >= 2 else 0), (k, labels)
        expected_20 = 1 if (k % 2 == 1 or k >= 4) else 0
        assert sum(label.startswith("30k+20 ") for label in labels) == expected_20, (k, labels)
        assert sum(label.startswith("30k+26 ") for label in labels) == (1 if k >= 2 else 0), (k, labels)

def run():
    """Run a wider finite consistency audit of the displayed constructions."""
    check_table_case_coverage()

    for n in range(10, 5001):
        assert is_amazon_permutation(construct(n)), n

    samples = [
        10007, 10009, 30000, 30004, 30014, 30020, 30026,
        100000, 100004, 100008, 100014, 100020, 100026,
    ]
    for n in samples:
        assert is_amazon_permutation(construct(n)), n

    for k in [1, 2, 3, 4, 5, 10, 25, 50, 101, 1000]:
        for case in table_cases(k):
            check_expected_table_row(*case)

    for m in [7, 9, 11, 31, 101, 999]:
        assert is_amazon_permutation(mult3_odd(m)), ("3m odd", m)

    # Direct sanity checks for the deletion and affine routes.
    for n in [10, 12, 16, 18, 100, 3000, 3004]:
        assert is_amazon_permutation(deletion_affine(n)), ("deletion", n)
    for n in [11, 13, 17, 19, 10007]:
        assert is_amazon_permutation(affine(n)), ("affine", n)

    print("extended construction and table-certificate audit passed")


if __name__ == "__main__":
    run()
