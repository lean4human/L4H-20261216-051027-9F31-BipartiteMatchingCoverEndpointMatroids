# Bipartite matchings and covers from two endpoint matroids

## Original statement

In a finite simple bipartite graph, take the matroids on its edges defined by distinct left and distinct right endpoints, respectively. Each ranks every edge subset by the number of its corresponding endpoints. Common independence is equivalent to being a matching. Each edge bipartition gives a vertex cover of size equal to its rank sum. Conversely, every vertex cover gives a bipartition whose rank sum is at most the cover size. Thus the two minima agree.

## Source or original work

Open Problem Garden gives this reduction in the discussion of the Aharoni–Berger conjecture. Its explicit endpoint rule describes a partition matroid with unit capacities. The word uniform there need not apply to the entire edge set.

## Definitions and assumptions

Use separate finite vertex classes and index the actual edges by a third finite type. No two edges have the same pair of endpoints. The partition consists of any subset of the edges and its complement.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Aharoni-Berger conjecture

https://web.archive.org/web/20250119031532id_/http://www.openproblemgarden.org/op/aharoni_berger_conjecture

File SHA-256: 7c2cd237b7b5201db5c7b0233e4fe2a9d83dec06e6e89898fb8eb48783e536d7

Open Problem Garden, node 382, Discussion, bipartite reduction to matroid intersection

The matroid intersection theorem is exactly the $ k=2 $ case of the above conjecture, but it may also be viewed as a generalization of König's theorem.  To see this, let $ G $ be a bipartite graph with edge set $ E $ and bipartition $ \{A_1,A_2\} $ and for $ i=1,2 $ let $ M_i $ be the (uniform) matroid on $ E $ where a subset $ S \subseteq E $ is independent if no two edges in $ S $ share an endpoint in $ A_i $.  Then $ rk_{M_i}(S) $ is the number of vertices in $ A_i $ which are incident with an edge in $ S $, so $ rk_{M_1}(X_1) + rk_{M_2}(X_2) $ has minimum value $ \tau $, and a set of edges is independent in both $ M_1 $ and $ M_2 $ if and only if it is a matching, so the size of the largest such set is $ \nu $.
