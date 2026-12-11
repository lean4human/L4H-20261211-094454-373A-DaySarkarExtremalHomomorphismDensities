# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Day–Sarkar Conjecture One on extremal homomorphism densities

## Original statement

    Let $G_\ell$ be a finite labelled simple graph on $v$ vertices. For every nonempty finite simple host graph $H$ on $n$ vertices with $e(H)$ edges, form the profile point
    $$
    p(G_\ell,H)=\left(\frac{2e(H)}{n^2},\frac{\operatorname{hom}(G_\ell,H)}{n^v}\right).
    $$
    Here $\operatorname{hom}(G_\ell,H)$ counts all adjacency-preserving maps, including maps that are not injective. Let $P(G_\ell)$ be the closure in $\mathbb R^2$ of these points as $H$ ranges over all such hosts. For $\beta\in[0,1]$, define
    $$
    f(G_\ell,\beta)=\sup\{d\in\mathbb R:(\beta,d)\in P(G_\ell)\},\qquad
    f_T(G_\ell,\beta)=\sup_{q\in[0,1]}t(G_\ell,T_n^e(q)),
    $$
    where $e=\beta n^2/2$ and the three-class family $T_n^e(q)$ and its limiting homomorphism density $t$ are defined below.
    
    **Conjecture.** For every finite labelled simple graph $G_\ell$ and every real $\beta\in[0,1]$, one has $f(G_\ell,\beta)=f_T(G_\ell,\beta)$.

## Source or original work

    A. Nicholas Day and Amites Sarkar proposed this as Conjecture One in Section Five, printed page fourteen of the first arXiv version of On a Conjecture of Nagy on Extremal Densities.

## Definitions and assumptions

    For $\beta,q\in[0,1]$, the asymptotic proportions of yellow, red and blue vertices in $T_n^e(q)$ are respectively
    $$
    y=\sqrt{\beta}\,q,\qquad
    r=1-\sqrt{1-\beta(1-q^2)},\qquad
    b=\sqrt{1-\beta(1-q^2)}-\sqrt{\beta}\,q.
    $$
    The yellow and red classes each induce a clique. The blue class is independent, every red vertex is adjacent to every vertex in the other two classes, and there are no edges between yellow and blue. For finite $n$, take $\lfloor ny\rfloor$ yellow and $\lfloor nr\rfloor$ red vertices and put the remaining vertices in the blue class. The resulting edge density tends to $\beta$. Set
    $$
    t(G_\ell,T_n^e(q))=\lim_{n\to\infty}\frac{\operatorname{hom}(G_\ell,T_n^e(q))}{n^v}.
    $$
    By Lemma One of the source, this limit equals $\sum_c\prod_{u\in V(G_\ell)}w_{c(u)}$, where $w_0=r$, $w_1=y$, $w_2=b$ and the sum ranges over maps $c:V(G_\ell)\to\{0,1,2\}$ satisfying $c(u)+c(w)\le 2$ for each edge $\{u,w\}\in E(G_\ell)$.
