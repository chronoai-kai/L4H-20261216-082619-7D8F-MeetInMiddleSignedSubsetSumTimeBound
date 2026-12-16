# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The half-exponent time bound for signed Subset Sum

## Original statement

    For $n$ signed binary integers $a_1,\ldots,a_n$ and a signed binary target $b$, a deterministic algorithm can decide whether $\sum_{i\in I}a_i=b$ for some index set $I$ in worst-case time $O(2^{n/2}\operatorname{poly}(L))$.

## Source or original work

    Horowitz and Sahni gave the meet-in-the-middle method. Schroeppel and Shamir reduced space while keeping the exponent. Lipton cites this earlier time bound.

## Definitions and assumptions

    Let $L$ be the total encoding length, including signs and delimiters. Use a deterministic multitape machine, with a worst-case bound on every valid input. On polynomial bit-length inputs the overhead is polynomial in $n$.
