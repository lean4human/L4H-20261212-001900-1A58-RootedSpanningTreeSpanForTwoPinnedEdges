# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dimension of rooted spanning-tree vectors for two pinned reversible edges

## Original statement

    For each root $x\in X$, let $\mathcal{T}_x$ be the set of directed spanning trees whose arcs point along the unique paths toward $x$. For each pair $s=(s_1,s_2)\in\{0,+,-\}^2$, let $\mathcal{T}_x(s)$ consist of those trees satisfying both pin conditions. For pin $i$, state $0$ means neither arc is present, state $+$ means only its reference arc is present, and state $-$ means only its reverse arc is present. Define the nine-coordinate vector $\boldsymbol{\tau}_x$ by
    $$
    \boldsymbol{\tau}_x(s)=\sum_{T\in\mathcal{T}_x(s)}\prod_{(u,v)\in T}r(u,v).
    $$
    
    What is the real dimension of the span of these vectors as $x$ ranges over all vertices? Is the authors’ proposed value always valid under the stated assumptions?
    $$
    \dim_{\mathbb{R}}\operatorname{span}_{\mathbb{R}}\{\boldsymbol{\tau}_x:x\in X\}=3.
    $$
    
    Give a proof for all admissible graphs, rate assignments and choices of pins, or an admissible counterexample to the proposed equality.

## Source or original work

    Matteo Polettini, Pedro E. Harunari, Sara Dal Cengio and Vivien Lecomte, Coplanarity of rooted spanning-tree vectors, arXiv preprint, version one, 22 July 2024. Section Three, subsection One, pages thirteen through sixteen.

## Definitions and assumptions

    Let $G=(X,E)$ be any finite strongly connected directed graph with $|X|\ge 9$. Each arc $(u,v)\in E$ has a positive real rate $r(u,v)$, and absent arcs have rate zero. Choose any two distinct unordered edges $\{a_1,b_1\}$ and $\{a_2,b_2\}$ with $a_i\ne b_i$ and with positive rates in both directions. They may share a vertex. For each pin $i$, take $a_i\to b_i$ as its reference arc and $b_i\to a_i$ as its reverse. The directed graph obtained by deleting both orientations of both pins is still strongly connected. The graph may be incomplete, and the positive rates may be commensurable.
