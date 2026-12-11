# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Leading term of reciprocal norm sums over partitions of fixed perimeter

## Original statement

    For each positive integer $n$, let 
    
    $$W_{\mathrm{per}}(n)=\sum_{\substack{\lambda\in\mathcal P\\\operatorname{per}(\lambda)=n}}\frac{1}{N(\lambda)}.$$
    
    Does $\displaystyle\lim_{\substack{n\to\infty\\n\in\mathbb Z_{>0}}}\frac{W_{\mathrm{per}}(n)}{n}=1$ hold?

## Source or original work

    Jeffrey C. Lagarias and Chenyang Sun, Asymptotics of Reciprocal Supernorm Partition Statistics, arXiv preprint, first version, August 2023. Appendix A, the first subsection on perimeter bounds, printed page twenty-four, immediately after Figure Ten. The sum is defined on page twenty-three, in the second equation of the appendix.

## Definitions and assumptions

    Let $\mathcal P$ be the set of all finite integer partitions, including the empty partition. Write each nonempty partition as $\lambda=(\lambda_1,\ldots,\lambda_r)$ with $\lambda_1\ge\cdots\ge\lambda_r\ge1$. Its perimeter is $\operatorname{per}(\lambda)=\lambda_1+r-1$, and its norm is $N(\lambda)=\prod_{i=1}^{r}\lambda_i$. Part multiplicities are counted in the length and product. The empty partition has $\operatorname{per}(\varnothing)=1$ and $N(\varnothing)=1$. The sum uses real reciprocals.
