"""Exact finite checks for the digit distributions and Farey multiplicities."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def distribution(k, alphabet, q):
    counts = Counter({3 * (1 + pow(10, 2 * k, q)) % q: 1})
    for j in range(1, k + 1):
        c = pow(10, j, q)
        if j < k:
            c += pow(10, 2 * k - j, q)
        next_counts = Counter()
        for r, count in counts.items():
            for d in alphabet:
                next_counts[(r + c * d) % q] += count
        counts = next_counts
    return counts


def check_palindromes(k, alphabet):
    nums = []
    for middle in product(alphabet, repeat=k):
        word = (3,) + middle + middle[-2::-1] + (3,)
        assert word == word[::-1] and len(word) == 2 * k + 1
        nums.append(int(''.join(map(str, word))))
    assert len(set(nums)) == len(alphabet) ** k
    for q in [3, 7, 9, 11, 33, 81, 97, 99, 121, 209, 221, 297, 1001]:
        assert distribution(k, alphabet, q) == Counter(n % q for n in nums)
    rough = sum(gcd(n, 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31) == 1 for n in nums)
    print(f'k={k}, alphabet={alphabet}, distinct={len(nums)}, least prime factor >31: {rough}')


def check_farey(Q):
    width = 1
    while width < 4 * Q ** 2:
        width *= 10
    for start in [1, 10, 37]:
        image = Counter(Fraction(99 * a * pow(10, start, q) % q, q)
                        for q in range(Q, 2 * Q) if gcd(10, q) == 1
                        for a in range(1, q) if gcd(a, q) == 1)
        assert max(image.values()) <= 99
        assert len({u.numerator * width // u.denominator for u in image}) == len(image)
    print(f'Farey [{Q},{2*Q}): {len(image)} distinct images, maximum multiplicity {max(image.values())}')


if __name__ == '__main__':
    for alphabet in [(0, 2, 3), (0, 2, 3, 4)]:
        check_palindromes(7, alphabet)
    for Q in [16, 64, 128]:
        check_farey(Q)
