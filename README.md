# Second order constants for tilings by fixed dimensional subcubes

## Original statement

For every fixed integer $r\ge2$, does $\log f_r(d)/n-(r/2^{r-1})\log d$ converge to a finite real constant as $d\to\infty$?

## Source or original work

Guo, Kuang and Wang ask this in Section 8. Zixuan He gives the constant in Theorem 2. Jinghua Deng proves the expansion with a quantitative error in Theorem 1.4.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 18, Problem 8.1

Problem 8.1 . Determine whether, for each fixed r\geq 2 , there exists a constant c_{r} such that \log f_{r}(d)=\frac{r}{2^{r-1}}n\log d+c_{r}n+o(n).
