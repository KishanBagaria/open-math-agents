"""Enumerate the support sum for the five Frobenius types in size four.

All coefficients are integers. The monomial x[j] stands for q**j-1.
Run with standard Python. No finite-field package is used.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


class Components:
    def __init__(self, items):
        self.parent = {item:item for item in items}

    def root(self, x):
        while x != self.parent[x]:
            x = self.parent[x]
        return x

    def join(self, x, y):
        x, y = self.root(x), self.root(y)
        if x == y:
            return False
        self.parent[x] = y
        return True

    def count(self):
        return len({self.root(x) for x in self.parent})


def terms(permutation):
    n = len(permutation)
    edges = list(combinations(range(n), 2))
    terms_by_dimension = defaultdict(Counter)
    for states in product(range(4), repeat=len(edges)):
        arrows = set()
        chosen = []
        vertices = Components(range(n))
        for (i,j), state in zip(edges, states):
            if not state:
                continue
            if not vertices.join(i,j):
                break
            chosen.append((i,j))
            if state & 1:
                arrows.add((i,j))
            if state & 2:
                arrows.add((j,i))
        else:
            if {(permutation[i],permutation[j]) for i,j in arrows} != arrows:
                continue
            slopes = Components(chosen)
            for i,j in arrows:
                for k,l in arrows:
                    if j==k and i!=l:
                        slopes.join(tuple(sorted((i,j))),tuple(sorted((k,l))))
            dimension = 2*vertices.count()+slopes.count()
            sizes = []
            unseen = arrows.copy()
            while unseen:
                i,j = next(iter(unseen)); size = 0
                while (i,j) in unseen:
                    unseen.remove((i,j)); size += 1
                    i,j = permutation[i],permutation[j]
                sizes.append(size)
            terms_by_dimension[dimension][tuple(sorted(sizes))] += 1
    return terms_by_dimension


def format_term(coefficient, sizes):
    factors = [] if coefficient==1 and sizes else [str(coefficient)]
    for i, exponent in sorted(Counter(sizes).items()):
        factors.append(f'x{i}' if exponent==1 else f'x{i}^{exponent}')
    return '*'.join(factors)


def main():
    representatives = {'1111':(0,1,2,3), '211':(1,0,2,3), '22':(1,0,3,2),
                       '31':(1,2,0,3), '4':(1,2,3,0)}
    for name, sigma in representatives.items():
        print(f'Frobenius type {name}')
        for d, coefficients in sorted(terms(sigma).items()):
            polynomial = ' + '.join(format_term(v,k) for k,v in sorted(coefficients.items()))
            print(f'  d{d}  {polynomial}')


if __name__=='__main__':
    main()
