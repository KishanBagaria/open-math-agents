"""Check the numerical prefix and record the first positions of decimal truncations."""
from argparse import ArgumentParser


def sequence(limit):
    terms = [0]
    seen = {0}
    history = "0"
    least_unused = least_gap = 1
    while len(terms) <= limit:
        previous = terms[-1]
        new = least_unused
        while new + least_gap <= previous and (
                new in seen or str(previous - new) in history):
            new += 1
        if new in seen or str(abs(previous - new)) in history:
            new = max(least_unused, previous + least_gap)
            while new in seen or str(new - previous) in history:
                new += 1
        terms.append(new)
        seen.add(new)
        history += str(new)
        while least_unused in seen:
            least_unused += 1
        while str(least_gap) in history:
            least_gap += 1
    return terms


def check(limit):
    values = sequence(limit)
    positions = {value: i for i, value in enumerate(values)}
    assert len(positions) == len(values)
    assert all(v < 1000 * i * len(str(i)) for i, v in enumerate(values) if i)
    for side in ('left', 'right'):
        obligations = []
        for index, value in enumerate(values):
            digits = str(value)
            retained = (digits[1:] if side == 'left' else digits[:-1])
            child = int(retained or '0')
            if child:
                obligations.append((index, value, child, positions.get(child)))
        later = [row for row in obligations if row[3] is None or row[0] < row[3]]
        unseen = [row for row in obligations if row[3] is None]
        print(f'{side}: {len(obligations)} positive truncations, {len(later)} '
              f'absent when the term arrived, {len(unseen)} absent through n={limit}')
        print(f'first three delayed examples (index, value, truncation, first occurrence): {later[:3]}')
    for digits in (1, 2, 3):
        found = {}
        for index, value in enumerate(values):
            s = str(value)
            for offset in range(len(s) - digits+1):
                found.setdefault(s[offset:offset+digits], index)
        print(f'{digits}-digit blocks seen inside terms: {len(found)}/{10**digits}')
    print(f'maximum {max(values)}, fixed positive indices {[i for i,v in enumerate(values) if i and i==v]}')

if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('limit', type=int, nargs='?', default=3000)
    check(p.parse_args().limit)
