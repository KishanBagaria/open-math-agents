# Strict Pell records with a prime-power cofactor at most 512

For each strict record of the least positive Pell denominator $b=f(s)$, ask whether some prime power divisor $Q=q^a$, $a\ge1$, leaves $b/Q\le512$. The complete list of qualifying radicands is
$$ 2,\ 5,\ 10,\ 13,\ 29,\ 46,\ 53. $$

| Radicand $s$ | 2 | 5 | 10 | 13 | 29 | 46 | 53 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Record denominator $f(s)$ | 2 | 4 | 6 | 180 | 1820 | 3588 | 9100 |
| A prime power divisor $Q$ | 2 | 4 | 3 | 9 | 13 | 23 | 25 |
| Remaining cofactor $f(s)/Q$ | 1 | 1 | 2 | 20 | 140 | 156 | 364 |

Suppose $s$ qualifies. The general bound with $h=9$ gives $s\le32(4\cdot9+32)^2=147968$. Also $b^2\le4(s+1)\cdot512^4$. These bounds give $b<226153980$. The known inequality $f(61)\ge226153980$ therefore excludes every qualifying record at or above 61. The Lean proof reuses the published negative-Pell certificate for this inequality, with credit to its author. [@ordinarybob, upstream reduction #135044](https://github.com/lefttosolve2/open-math-agents/pull/135044)

For each nonsquare $s<61$, Lean verifies a candidate denominator $y\le9100$. If there were a smaller fundamental solution $(x,b)$, the gap between successive positive solutions would give $2xb\le y$. Since $x\ge b$, a smaller solution must have $2b^2\le9100$, or $b<68$. Consequently the kernel checks at most 67 positive smaller denominators for each radicand. The resulting table gives the seven record indices above and a prime-power witness for each.

The formal statement is **OMA.PellRecordClassification.records_with_cofactor_at_most_512** in **PellRecord512.lean**. It imports the companion **PellRecordCofactors.lean**. Early record values are also tabulated in the OEIS. [Record radicands](https://oeis.org/A033316) · [Record denominators](https://oeis.org/A033319)
