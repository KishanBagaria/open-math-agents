"""Independent finite checks of periodic prefixes and exact stopping times."""

def word(n, k):
    out = []
    for j in range(k):
        n %= 3**(k-j)
        out.append(n % 3)
        n *= n // 3
    return out


def lift(digits):
    n, power = 0, 1
    for k in range(1, len(digits)+1):
        choices = [t for i in range(3) if word(t := n+i*power,k) == digits[:k]]
        assert len(choices) == 1
        n, power = choices[0], 3*power
    return n


def run():
    for m in range(2,25):
        w = [1]*(m-1)+[2]
        n = lift(w*3)
        assert (n-4)%3**(m-1)==0 and (n-4)%3**m!=0
        y = n
        for i in range(m):
            y %= 3**(3*m-i)
            y *= y//3
        assert (y-n)%3**(2*m)==0
    count = 0
    for s in range(1,61):
        for r in [1,2]:
            for u in range(1,25):
                n=3+r+3**s*u
                out=word(n,s+1)
                assert out == [r]*s+[(r+pow(r,s,3)*u)%3]
                count += 1
    print('Periodic classes 2 through 24, checked to three periods each.')
    print(f'{count} fixed-run formulas checked, lengths 1 through 60.')


if __name__ == '__main__':
    run()
