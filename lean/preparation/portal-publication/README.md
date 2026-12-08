# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kok’s Conjecture 2.6 on labels excluded as unique maximum-degree vertices of linear Jaco graphs

## Original statement

    For each $n\ge 1$, let $J_n(x)$ be the simple undirected linear Jaco graph on $v_1,\ldots,v_n$. Define the right endpoints recursively by $R_i=2i-\left|\{j:1\le j<i,\ i\le R_j\}\right|$ for all $i\ge 1$. For $1\le i<j\le n$, join $v_i$ and $v_j$ exactly when $j\le R_i$. This is the consecutive-edge construction with degree budget $i$ at step $i$. Write $D_n$ for the set of labels of vertices with maximum ordinary degree in $J_n(x)$.
    
    Let $\phi=(1+\sqrt{5})/2$ and $a(t)=\lfloor t\phi^2\rfloor-1$ for integers $t\ge 1$. Is the following equality true?
    
    $$
    \{i\in\mathbb{Z}_{\ge 1}:\ \forall n\ge i,\ D_n\ne\{i\}\}=\{a(t):t\in\mathbb{Z},\ t\ge 2\}.
    $$
    
    The index $i$ labels a vertex and $n$ is a graph order. The term $a(1)=1$ was inserted for comparison with OEIS A003622. At order one, $D_1=\{1\}$. For the stated $p$-graphical consequence, one may take the graphs $J_{a(t)}(x)$ for $t\ge 2$, with the distinguished label $i=a(t)$ in each graph.

## Source or original work

    Johan Kok. Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs. arXiv:2507.16500v1 (22 July 2025). DOI 10.48550/arXiv.2507.16500. §2, Conjecture 2.6 and the preceding paragraph, printed p. 6. Construction (a)–(c) on pp. 2–3, Table 1 column 5 on pp. 3–4, and the paragraph distinguishing i from n on p. 4.

## Definitions and assumptions

    $i$, $n$ and $t$ are integers. The labels are positive and $n\ge i$ ranges over all orders in which $v_i$ is present. The floor is the integer floor with the subtraction of $1$ outside it. A003622 starts at $t=1$.
