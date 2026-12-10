# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tolias–Dornheim–Vorberger conjecture on the kinetic contribution to odd frequency moments

## Original statement

    Prove the kinetic odd-frequency moment formula conjectured for the interacting uniform electron gas, in the following three-dimensional momentum-space model. A configuration is $P=(P_1,\ldots,P_N)\in(\mathbb R^3)^N$, and the operators act on complex-valued functions $\psi$ of $P$. Define the momentum shifts and density operators by
    
    $$(S_{j,v}\psi)(P)=\psi(P_1,\ldots,P_j+v,\ldots,P_N),\qquad \rho_\pm=\sum_{j=1}^{N} S_{j,\pm\hbar\mathbf q}.$$
    
    Use the pure kinetic prescription in Eq. (9), with kinetic energy operator $K$ and commutator iteration $\delta$ given by
    
    $$(K\psi)(P)=\left(\sum_{j=1}^{N}\frac{\|P_j\|^2}{2m}\right)\psi(P),\qquad \delta(X)=XK-KX.$$
    
    For every $k\ge 0$ and every integer split $0\le\ell\le 2k+1$, form
    
    $$C_{k,\ell}=[\delta^{2k+1-\ell}(\rho_+),\,\delta^\ell(\rho_-)],\qquad [X,Y]=XY-YX.$$
    
    Write $Q=\|\mathbf q\|$, $a=\hbar^2Q^2/(2m)$ and $b_j(P)=(\hbar/m)\langle\mathbf q,P_j\rangle$. Show that $C_{k,\ell}$ acts by multiplication by
    
    $$F_{k,\ell}(P)=(-1)^\ell\sum_{j=1}^{N}\bigl[(b_j(P)+a)^{2k+1}-(b_j(P)-a)^{2k+1}\bigr].$$
    
    For every measure $\nu$ satisfying the assumptions below, use $\nu$ as the exact equilibrium momentum law in this model and let $\mu_{2i}=N^{-1}\sum_{j=1}^{N}\int\|P_j\|^{2i}\,\mathrm d\nu(P)$ be its per-particle radial moment. Show that the normalized expectation of the commutator, which represents the pure kinetic contribution of order $2k+1$, is
    
    $$(-1)^{k+\ell+1}\frac{\hbar}{2N}\left(\frac{\mathrm i}{\hbar}\right)^{2k+2}\int F_{k,\ell}(P)\,\mathrm d\nu(P)=\left(\frac{\hbar Q^2}{2m}\right)^{2k+1}\frac{1}{2k+2}\sum_{i=0}^{k}\binom{2k+2}{2i+1}\left(\frac{2}{\hbar Q}\right)^{2i}\mu_{2i}.$$

## Source or original work

    Panagiotis Tolias, Tobias Dornheim and Jan Vorberger, Kinetic contribution to the arbitrary order odd frequency moments of the dynamic structure factor, arXiv:2508.17810v1 (25 August 2025). §3.1, p. 5, the conjecture after Eq. (15), stated in Eq. (16) and restated in Eq. (17). The pure kinetic prescription is in §2.1, p. 3, Eq. (9).

## Definitions and assumptions

    Take an integer $N\ge1$, $\hbar>0$, a common particle mass $m>0$ and a nonzero wave vector $\mathbf q\in\mathbb R^3$. The order parameter $k$ is a nonnegative integer. For the integral identity, $\nu$ is a probability measure on $(\mathbb R^3)^N$ invariant under simultaneous rotations $P_j\mapsto RP_j$ for every $R\in\mathrm{SO}(3)$, and $\int\|P_j\|^{2k}\,\mathrm d\nu(P)<\infty$ for each $j$.
