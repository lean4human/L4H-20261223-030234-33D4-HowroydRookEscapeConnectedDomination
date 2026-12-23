# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rook escape and connected domination with an outside vertex and a leaf

## Original statement

    Place at most one rook per square of an $n\times n$ board. Test each rook separately, keeping every other rook fixed. It must be able to reach a boundary square by steps to empty squares sharing a side. Turns are allowed. A rook already on the boundary can leave at once. Write $a(n)$ for the largest possible number of rooks.
    
    Form $G_n$ by joining squares sharing a side. Add a vertex $u$ adjacent to exactly the boundary squares among the grid vertices, then a vertex $v$ adjacent only to $u$. Let $\gamma_c(G_n)$ be the least size of a nonempty set that induces a connected subgraph and has a neighbor of every vertex outside the set. The proposed identity for all positive $n$ is
    $$a(n)+\gamma_c(G_n)=n^2+1.$$

## Source or original work

    Andrew Howroyd gave this relation in the comments of Nicholas Tran's A335445 on November 29, 2026.

## Definitions and assumptions

    The side length $n$ is a positive integer. Paths may share empty squares because rooks are tested one at a time. The occupied squares may be disconnected.
