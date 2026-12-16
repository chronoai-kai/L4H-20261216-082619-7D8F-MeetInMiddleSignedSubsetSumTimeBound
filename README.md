# The half-exponent time bound for signed Subset Sum

## Original statement

For $n$ signed binary integers $a_1,\ldots,a_n$ and a signed binary target $b$, a deterministic algorithm can decide whether $\sum_{i\in I}a_i=b$ for some index set $I$ in worst-case time $O(2^{n/2}\operatorname{poly}(L))$.

## Source or original work

Horowitz and Sahni gave the meet-in-the-middle method. Schroeppel and Shamir reduced space while keeping the exponent. Lipton cites this earlier time bound.

## Definitions and assumptions

Let $L$ be the total encoding length, including signs and delimiters. Use a deterministic multitape machine, with a worst-case bound on every valid input. On polynomial bit-length inputs the overhead is polynomial in $n$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Exponential Algorithms for Knapsack

https://web.archive.org/web/20241203142017id_/http://www.openproblemgarden.org/op/exponential_algorithms_for_knapsack

File SHA-256: 2b856022f0ea4b4d869891435ed5ce6d484cc6fbe7c62648be4541c35b56f957

Open Problem Garden, node 36311, known half-exponent bound

The famous 0-1 Knapsack problem is: Given $ a_{1},a_{2},\dots,a_{n} $ and $ b $ integers, determine whether or not there are $ 0-1 $ values $ x_{1},x_{2},\dots,x_{n} $ so that $$ \sum_{i=1}^{n} a_{i}x_{i} = b.$$ The best known worst-case algorithm runs in time $ 2^{n/2} $ times a polynomial in $ n $.
