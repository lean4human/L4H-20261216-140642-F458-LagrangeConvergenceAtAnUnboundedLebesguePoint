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

## Source attribution

Authors: Paul Erdős

Location: Section 3, printed p. 74 (PDF page 16), equation (1) and the question beginning “Is there a triangular matrix with the property”.

QuietMethod’s July 2026 written proof builds on the collision-pair construction posted by Liam Price. Its everywhere-unbounded array and interior convergence point for each function give both requirements at the same point.

Previous manuscript commit: `ba7e1347b613d22ad227ce271fe6779a8b74b98e`

## 中文题名

埃尔德什第 671 题第一问：Lebesgue 函数无界处的拉格朗日插值收敛

## 中文题面

是否存在一个满足所列条件的插值三角阵，使得对每个连续函数 $f:[-1,1]\to\mathbb{R}$，都有一点 $x\in(-1,1)$ 满足
$$
\limsup_{n\to\infty}\lambda_n(x)=+\infty
\qquad\text{且}\qquad
\lim_{n\to\infty}L_nf(x)=f(x)?
$$
这个点可以随 $f$ 改变。

## 中文假设

对每个整数 $n\ge 1$，取一行含 $n$ 个插值节点的数组，满足 $-1\le a_{1,n}<\cdots<a_{n,n}\le 1$。定义
$$
p_{i,n}(x)=\prod_{\substack{1\le j\le n\\j\ne i}}\frac{x-a_{j,n}}{a_{i,n}-a_{j,n}},\qquad
L_nf(x)=\sum_{i=1}^{n} f(a_{i,n})p_{i,n}(x),\qquad
\lambda_n(x)=\sum_{i=1}^{n}|p_{i,n}(x)|.
$$
其中 $L_nf$ 是拉格朗日插值多项式，$\lambda_n$ 是该行节点的 Lebesgue 函数。空积取 $1$。

## 中文来源说明

保罗·埃尔德什，《近期得到解决的一些我最喜欢的问题》，新加坡 1981 年国际数学会议论文集，North-Holland Mathematics Studies 第 74 卷，1982 年，第 59–79 页。第 3 节，印刷第 74 页（PDF 第 16 页），式（1）及询问能否在无界点收敛的段落。
