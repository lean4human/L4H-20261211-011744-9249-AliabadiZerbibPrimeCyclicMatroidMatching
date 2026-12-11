# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Matching matroids over a cyclic group of prime order (Aliabadi–Zerbib, Question 2.8)

## Original statement

    Let $p$ be any prime and let $M$ and $N$ be finite loopless matroids whose ground sets are subsets of the additive group $\mathbb{Z}/p\mathbb{Z}$. Suppose that both have rank $n>0$, that $N$ is sparse paving, and that $0\notin E(N)$. Assume one of the following:
    
    1. $|E(M)|+1=|E(N)|$ and $E(M)$ is a progression.
    2. $|E(M)|=|E(N)|$ and $E(M)$ is a progression or a semi-progression.
    
    Must $M$ be matched to $N$? That is, for every ordered basis $(a_1,\ldots,a_n)$ of $M$, must there be an ordered basis $(b_1,\ldots,b_n)$ of $N$ such that $a_i+b_i\notin E(M)$ for every $1\le i\le n$?

## Source or original work

    Mohsen Aliabadi and Shira Zerbib, Matchings in matroids over abelian groups, arXiv version 3, February 2024, Section 2, Question 2.8 on page 5.

## Definitions and assumptions

    Write $E(K)$ for the ground set of a matroid $K$. A matroid of rank $r$ is paving if every ground-set subset of size $r-1$ is independent. It is sparse paving if it and its dual are both paving. The bases of the dual are the ground-set complements of the original bases.
    
    A progression is a set of the form $\{a+jd:0\le j<k\}$, where $a,d\in\mathbb{Z}/p\mathbb{Z}$, $j$ ranges over integers, and $k$ is a positive integer. A set $A$ is a semi-progression if $A\setminus\{x\}$ is a progression for some $x\in A$.
