"""Reproduce the finite coefficient counts in SeparatedPowers.md with Python 3."""

from collections import Counter


def expansion(u, v, s, exponent):
    left, bottom, shift = (max(0, -value) for value in (u, v, s))
    terms = Counter()
    for i, j, h in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (u, v, s)):
        terms[i + left, j + bottom] += 2 ** (h + shift)
    coefficients = {(0, 0): 1}
    for _ in range(exponent):
        result = Counter()
        for (i, j), a in coefficients.items():
            for (k, l), b in terms.items():
                result[i + k, j + l] += a * b
        coefficients = result
    return coefficients


def verify(u, v, s, exponent, expected, width, central=False):
    coefficients = expansion(u, v, s, exponent)
    bits = max(coefficients.values()).bit_length()
    weight = sum(value.bit_count() for value in coefficients.values())
    assert bits <= width and weight == expected and expected % 2 == 1
    if central:
        assert all(max(i, j) <= 22 for i, j in coefficients)
    else:
        assert all(i + j <= 24 for i, j in coefficients)
    print(u, v, s, exponent, len(coefficients), bits, weight)


if __name__ == "__main__":
    for s, m, w in [(-4, 8, 403), (-2, 6, 183), (-1, 8, 315),
                     (0, 2, 9), (1, 8, 315), (2, 6, 183), (4, 8, 403)]:
        verify(1, 1, s, m, w, 42)
    for u, v in [(2, 0), (0, 2), (-1, 2)]:
        for s, (m, w) in enumerate([(5, 139), (5, 133), (4, 53), (3, 33),
                                    (2, 9), (6, 169), (5, 93), (5, 109),
                                    (6, 223), (6, 253), (7, 363), (6, 287)], -5):
            verify(u, v, s, m, w, 42)
    verify(1, 1, -3, 22, 8575, 98, central=True)
    verify(1, 1, 3, 22, 8575, 72, central=True)
