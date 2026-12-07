"""Independent exact replay of both finite digit checks for A131617.R2.H1."""
def first_five(n):
    for position, digit in enumerate(reversed(str(n))):
        if digit == "5":
            return position
    raise AssertionError("No five in the tested block")

def main():
    # pow with three arguments performs modular exponentiation without constructing 3**exponent.
    count = 0
    latest = (-1, 0, 0, 0)
    for j in range(90):
        for a in range(1, 10):
            # r is consecutive, so one modular power suffices per (j,a).
            n = pow(3, a * 10**j, 10**160)
            for r in range(92):
                if r + a * 10**j > 91:
                    count += 1
                    latest = max(latest, (first_five(n), j, a, r))
                n = 3*n % 10**160
    assert (count, latest) == (73359, (154, 89, 4, 3))
    # The modular quotient computes the 85 digits of u_90 that enter the stable block.
    u = (pow(3, 10**90, 10**175) - 1) // 10**90
    assert u == 5564300996166883116727166018267123490019823112848576493439314850693280080844278655220
    positions = [first_five((a * 3**r * u) % 10**85) for a in range(1, 10) for r in range(92)]
    assert len(positions) == 828 and max(positions) < 85
    print(f"{count:,} finite cases; largest first-five position {latest[0]} (from zero).")
    print(f"{len(positions)} stable blocks; largest first-five offset {max(positions)}.")

if __name__ == "__main__":
    main()
