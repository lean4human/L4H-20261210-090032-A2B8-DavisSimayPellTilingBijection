# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A bijection for the Davis–Simay Pell tiling sum

## Original statement

    For every integer $n\ge 0$, construct a bijection between the disjoint union, over $0\le i\le\lfloor n/4\rfloor$, of the tilings counted by $a_{2i}(2i+1,n-4i)$ and the tilings of a $1\times n$ board by unit squares and dominoes, with two choices of color for each square and one color for dominoes. Such a bijection gives the corrected form of Proposition 3.45,
    $$
    P(n+1)=\sum_{i=0}^{\lfloor n/4\rfloor}a_{2i}(2i+1,n-4i).
    $$

## Source or original work

    Robert Davis and Greg Simay, “Further Combinatorics and Applications of Two-Toned Tilings,” arXiv:2001.11089v1 (29 January 2020). The Fibonacci Quarterly 58(4), 300–320 (2020), DOI 10.1080/00150517.2020.12427572. §3.6, p. 16 (PDF p. 16), the paragraph immediately before Proposition 3.45 and the proposition. Definitions 1.1 and 2.1 on pp. 1 and 3 specify the source tilings.

## Definitions and assumptions

    For nonnegative integers $r,s,m$, let $a_s(r,m)$ count the tilings of a $1\times(m+r+s)$ board with exactly $r$ red unit squares and white tiles of arbitrary positive integer lengths, subject to the requirement that the last $s$ tiles be white. The suffix requirement is vacuous for $s=0$. Additional white tiles may occur before the required suffix. Set $a_s(r,m)=0$ for $m<0$.
    
    The Pell numbers satisfy $P(0)=0$, $P(1)=1$, and $P(j+2)=2P(j+1)+P(j)$ for $j\ge 0$. Proposition 3.45 prints $P(n)$ on the left. At $n=0$ the right side counts the one-red-square tiling, so its value is $1=P(1)$. The board on the other side of the bijection is empty at $n=0$.
