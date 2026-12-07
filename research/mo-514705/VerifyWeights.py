"""Exact four-point certificate for the sharp universal weight-spread theorem."""
from itertools import combinations
from functools import reduce
from operator import and_

def intersection_closed(ds):
    return 0 in ds and all(x & y in ds for x,y in combinations(ds,2))

def local_data(ds, k):
    sites = [[d for d in ds if (d >> i) & 1] for i in range(k)]
    closures = [reduce(and_, sets) if sets else 0 for sets in sites]
    balances = [len(ds) - 2*len(sets) for sets in sites]
    weights = []
    for cl in closures:
        size = cl.bit_count()
        high = size >= 4 or (size >= 2 and closures.count(cl) == 1)
        weights.append(3 if high else 1)
    return closures, balances, weights

def main():
    checked = 0
    for code in range(1, 1 << 16, 2):
        family = [s for s in range(16) if (code >> s) & 1]
        if intersection_closed(family):
            c,b,w = local_data(family,4)
            assert sum(a*x for a,x in zip(b,w)) >= 0
            checked += 1
    assert checked == 4542
    assert local_data([0,14,15],4)[1] == [1,-1,-1,-1]
    obstruction = [0,4,8,16,17,18,19,22,23,26,27,30,31]
    assert intersection_closed(obstruction)
    assert local_data(obstruction,5)[:2] == ([17,18,4,8,16],[3,-3,3,3,-7])
    print('Verified all 4542 four-point intersection-closed families containing the empty set.')
    print('Witness for weight spread 3 and five-point obstruction both verified.')

if __name__ == '__main__':
    main()
