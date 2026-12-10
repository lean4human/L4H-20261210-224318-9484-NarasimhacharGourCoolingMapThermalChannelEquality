# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do cooling maps and low-temperature thermal operations form the same set of channels?

## Original statement

    For every system satisfying the assumptions below, is the set of cooling maps equal to the set of low-temperature thermal operations in the exact ground-space model?
    
    A cooling map is a channel \(\Phi\) on the system with a finite Kraus family \((K_a)_{a=1}^{n}\) such that
    $$
    \Phi(X)=\sum_{a=1}^{n} K_a X K_a^\dagger,
    \qquad
    \sum_{a=1}^{n} K_a^\dagger K_a=I_S.
    $$
    Each \(K_a\) is diagonal in the energy basis or has the form \(c\lvert E_j\rangle\langle E_k\rvert\) for some \(c\in\mathbb C\) and \(1\le j<k\le d\).
    
    A low-temperature thermal operation uses a finite-dimensional ancilla \(A\) of arbitrary dimension \(m\ge 1\), with an arbitrary Hamiltonian \(H_A\). Let \(P_G\) project onto its full ground eigenspace \(G\) and let \(g=\dim G\). In the idealization of equation (S2.1) the bath state is exactly \(P_G/g\). A unitary \(U\) on the joint system gives a thermal operation if
    $$
    [U,H_S\otimes I_A+I_S\otimes H_A]=0,
    \qquad
    \Phi(X)=\operatorname{Tr}_A\!\left[U(X\otimes P_G/g)U^\dagger\right]
    \qquad (\forall X\in M_d(\mathbb C)).
    $$
    
    Observation S2.1 gives the inclusion from thermal operations to cooling maps. The question asks whether every cooling map admits one such realization that reproduces the entire channel.

## Source or original work

    Varun Narasimhachar and Gilad Gour. Low-temperature thermodynamics with quantum coherence. Nature Communications 6, 7689 (2015). DOI 10.1038/ncomms8689. arXiv:1409.7740v3. Section 2, Gibbs-preserving operations, opening paragraph, p. 5. Supplementary Section S2.F, Cooling maps and thermal operations, paragraph immediately after Conjecture 1, p. S11 (PDF p. 18).

## Definitions and assumptions

    The system has finite dimension \(d\ge 1\), and the energy eigenvalues of \(H_S\) satisfy \(E_1<\cdots<E_d\). The positive energy gaps are pairwise distinct. For all \(1\le i<j\le d\) and \(1\le k<\ell\le d\),
    $$
    E_j-E_i=E_\ell-E_k \quad\Longrightarrow\quad (i,j)=(k,\ell).
    $$
    Ground-space degeneracy of the ancilla is arbitrary, and channel equality is exact.
