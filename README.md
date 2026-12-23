# Rook escape and connected domination with an outside vertex and a leaf

## Original statement

Place at most one rook per square of an $n\times n$ board. Test each rook separately, keeping every other rook fixed. It must be able to reach a boundary square by steps to empty squares sharing a side. Turns are allowed. A rook already on the boundary can leave at once. Write $a(n)$ for the largest possible number of rooks.

Form $G_n$ by joining squares sharing a side. Add a vertex $u$ adjacent to exactly the boundary squares among the grid vertices, then a vertex $v$ adjacent only to $u$. Let $\gamma_c(G_n)$ be the least size of a nonempty set that induces a connected subgraph and has a neighbor of every vertex outside the set. The proposed identity for all positive $n$ is
$$a(n)+\gamma_c(G_n)=n^2+1.$$

## Source or original work

Andrew Howroyd gave this relation in the comments of Nicholas Tran's A335445 on November 29, 2026.

## Definitions and assumptions

The side length $n$ is a positive integer. Paths may share empty squares because rooks are tested one at a time. The occupied squares may be disconnected.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Maximum number of rooks with individual escape paths to the edge of a square board

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A335/A335445.seq

Paper 6b2b1143ca2843b0b399556e / 3 / root

SHA-256: cba7acbf3d8f7955a77d789596295656cc13c26ae414580ebe3ff91447592deb

OEIS A335445, revision 70, lines 3 to 4 and 14, connected domination with an outside vertex and its leaf

%N A335445 Maximum number of rooks within an n X n chessboard, where each rook has a path to an edge.
%C A335445 The puzzle can be visualized on an n X n chessboard. The goal is to maximize the number of rooks within the chessboard that can leave the grid without requiring another rook to move. An example invalid chessboard for a(3):
%C A335445     XXX
%C A335445     XXX
%C A335445     XXX
%C A335445 Here, the top and bottom rows of rooks can leave the chessboard. The middle row is invalid as the middle rook would not be able to leave the chessboard without one of the surrounding rooks having to move. A valid example chessboard for a(3):
%C A335445     XXX
%C A335445     X.X
%C A335445     XXX
%C A335445 Here, all rooks have free access to the outside of the grid.
%C A335445 This game is isomorphic to the Ship City problem proposed by Ilmer.
%C A335445 a(n) is given by n^2 + 1 minus the connected domination number of the graph formed from the n X n grid graph plus two additional vertices. One of these vertices is adjacent to all the vertices on the outside of the grid and the other is adjacent only to the other. - _Andrew Howroyd_, Nov 29 2026
