# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bäumer et al.’s squared-penalty Bell inequality for the triangle network

## Original statement

    Does every classical triangle-local joint distribution $p(a,b,c)$ with four outcomes per party satisfy Eq. (10) of Bäumer et al.?
    
    $$
    s_{111}(p)-5.211\,\Delta_2(p)\le 0.316.
    $$
    
    The authors proposed the inequality approximately from LHV-Net estimates $w^\ast\approx 0.161$ and $\delta_{w^\ast}\approx 0.012$. This question takes the printed decimals $5.211$ and $0.316$ as exact constants.

## Source or original work

    Elisa Bäumer, Victor Gitton, Tamás Kriváchy, Nicolas Gisin and Renato Renner, Exploring the Local Landscape in the Triangle Network, arXiv:2405.08939v1 (14 May 2024), DOI 10.48550/arXiv.2405.08939. §IV.B, p. 7, Eq. (10) and the sentence ending “should both hold for all local models.”

## Definitions and assumptions

    Let $\Omega=\{1,2,3,4\}$ be the outcome set of each party. The three sources $\alpha,\beta,\gamma$ are independent and uniform on $[0,1]$. A joint distribution is classical triangle-local if there exist jointly measurable conditional probability distributions $p_A(\cdot\mid\beta,\gamma)$, $p_B(\cdot\mid\gamma,\alpha)$ and $p_C(\cdot\mid\alpha,\beta)$ on $\Omega$ such that for every ordered triple $(a,b,c)\in\Omega^3$,
    
    $$
    p(a,b,c)=\int_{[0,1]^3}p_A(a\mid\beta,\gamma)\,p_B(b\mid\gamma,\alpha)\,p_C(c\mid\alpha,\beta)\,d\alpha\,d\beta\,d\gamma.
    $$
    
    Each conditional distribution has nonnegative entries summing to one at every pair of source values. The question allows both symmetric and asymmetric joint distributions.
    
    Let $I_{111}, I_{112}, I_{123}$ be the sets of ordered triples containing exactly one, two and three distinct outcomes, with $4$, $36$ and $24$ triples, respectively. Write
    
    $$
    \begin{aligned}
    s_{111}(p)&=\sum_{k\in\Omega}p(k,k,k),\\
    M_X(p)&=\frac{1}{|I_X|}\sum_{(a,b,c)\in I_X}p(a,b,c),\\
    \Delta_2(p)&=\sum_{X\in\{111,112,123\}}\ \sum_{(a,b,c)\in I_X}\bigl(M_X(p)-p(a,b,c)\bigr)^2.
    \end{aligned}
    $$
    
    The penalty sums the squared deviations from the mean within each outcome type.
