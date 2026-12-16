# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 671, Part I — Lagrange convergence at a point with unbounded Lebesgue functions

## Original statement

    Does there exist a triangular array of the stated kind such that for every continuous function $f:[-1,1]\to\mathbb{R}$ there is a point $x\in(-1,1)$ for which
    $$
    \limsup_{n\to\infty}\lambda_n(x)=+\infty
    \qquad\text{and}\qquad
    \lim_{n\to\infty}L_nf(x)=f(x)?
    $$
    The point may depend on $f$.

## Source or original work

    Paul Erdős, Some of my favourite problems which recently have been solved, Proceedings of the International Mathematical Conference, Singapore 1981, North-Holland Mathematics Studies 74 (1982), pp. 59–79. Section 3, printed p. 74 (PDF page 16), equation (1) and the question beginning “Is there a triangular matrix with the property”.

## Definitions and assumptions

    For each integer $n\ge 1$, choose a row of $n$ interpolation nodes with $-1\le a_{1,n}<\cdots<a_{n,n}\le 1$. Put
    $$
    p_{i,n}(x)=\prod_{\substack{1\le j\le n\\j\ne i}}\frac{x-a_{j,n}}{a_{i,n}-a_{j,n}},\qquad
    L_nf(x)=\sum_{i=1}^{n} f(a_{i,n})p_{i,n}(x),\qquad
    \lambda_n(x)=\sum_{i=1}^{n}|p_{i,n}(x)|.
    $$
    Here $L_nf$ is the Lagrange interpolating polynomial and $\lambda_n$ is the Lebesgue function of the row. The empty product is $1$.
