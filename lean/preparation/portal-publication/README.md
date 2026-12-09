# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Adinkra Polynomial Smith Form Conjecture (Iga–Klivans–Kostiuk–Yuen, Conjecture 3)

## Original statement

    For every Adinkra on $N$ colors with vertex set $V$, in any vertex order, suppose the signed Laplacian $L$ over $\mathbb{Z}$ has Smith diagonal consisting of $|V|/2$ copies of $1$ followed by $|V|/2$ copies of $N(N-1)$. Does the colored signed Laplacian $\widehat L$ over $\mathbb{Z}[x]$ have Smith diagonal consisting of $|V|/2$ copies of $1$ followed by $|V|/2$ copies of $2(N-1)x+(N-1)(N-2)$?

## Source or original work

    Kevin Iga, Caroline Klivans, Jordan Kostiuk, and Chi Ho Yuen, Eigenvalues and Critical Groups of Adinkras, arXiv:2202.02821v1 (6 February 2022). §9, Conjecture 3, printed p. 33 (PDF p. 33).

## Definitions and assumptions

    An Adinkra here is a nonempty finite simple bipartite graph with $N\ge 1$, one edge of each color at each vertex, and a sign on each undirected edge in $\{1,-1\}$. The edges of any two distinct colors form disjoint four-cycles, each with an odd number of negative edges. An integer height function differs by $1$ in absolute value across each edge. For the signed adjacency matrix $A_i$ of color $i$, set $L=NI-\sum_{i=1}^N A_i$ and $\widehat L=(x+N-1)I-xA_1-\sum_{i=2}^N A_i$. A prescribed Smith diagonal means that invertible row and column changes over the specified ring give that diagonal, with each diagonal entry dividing the next.
