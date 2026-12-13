# Proofs under persistent eligibility

## Model and question

Write $P_n$ for the path on vertices $1,\ldots,n$. Take $n,k\ge1$. Initially nothing is burned or revealed. Each round starts with one simultaneous spread from previously burned vertices to their neighbors. If any vertices remain unburned, the delaying player reveals $k$ previously unrevealed, unburned vertices, or all such vertices if fewer remain. The minimizing player ignites one revealed unburned vertex, including a previously revealed one. Fire from this new source first spreads next round. A round in which spread finishes the game counts. Write $b_k(P_n)$ for the optimal duration.

[The paper](https://arxiv.org/pdf/2505.10727) refers to “these k” vertices on p. 2 but also identifies the case $k=n$ with ordinary burning on pp. 2–3. We use the latter interpretation with persistent eligibility and the propagation order used in the paper's examples. If only fresh choices are legal, even $P_3$ with $k=2$ behaves differently. Reveal both endpoints first. After one is chosen the center burns by propagation, and the opposite endpoint has already been revealed. It cannot be selected in round two under the fresh-only rule, so the game takes three rounds instead of two.

The question after Corollary 14 asks about the upper bound

$$
Q(n,k)=\left\lceil\frac{n}{k+1}\right\rceil+\lfloor k/2\rfloor.
$$

For counting, a **step** consists of one ignition and the spread at the start of the next round. If a step finishes by spread, that next round counts. After $s$ steps, at most one remaining vertex implies completion by round $s+1$, since that round's ignition is still available.

## 1. A lower bound and the endpoint case

Always reveal the leftmost eligible vertices. After $j$ steps, all burned or revealed vertices have index at most $j(k+1)$. Indeed, beyond the old bound all vertices are hidden and unburned, so revealing can extend the bound by at most $k$ and spread adds at most one. After $t-1$ steps the final ignition can cover at most one more vertex. Thus

$$
b_k(P_n)\ge 1+\left\lceil\frac{n-1}{k+1}\right\rceil.
$$

For $k=1$ each step removes at least two unburned vertices when at least two remain. After ignition either all are burned, or connectedness guarantees a spread. This matches the lower bound, giving $1+\lfloor n/2\rfloor$, the [known path cooling number](https://mathworld.wolfram.com/CoolingNumber.html). For $n=2m$ this exceeds $Q(2m,1)=m$ by one. This addresses only the literal inclusion of $k=1$.

## 2. Exact value for two choices

**Claim.** The lower bound in Section 1 is attained for $k=2$ except at $n=4,7$, where the value is one larger.

**Local lemma.** Suppose at least one vertex is burned and the unburned set $U$ has at least three vertices. A step can remove at least three vertices from $U$.

Let $F$ be the vertices in $U$ adjacent to fire. Choosing $x$ removes precisely the union of $F$ and the closed neighborhood of $x$ in $U$. At least two choices are available by persistence and the reveal rule.

* If $|F|\ge3$, any choice works.
* If $|F|=2$, choose outside $F$ if possible. Otherwise both members of $F$ are selectable. Every component of $U$ meets $F$, so some member has a neighbor in $U$ outside $F$. Choose it.
* If $|F|=1$, the unburned set is a single end interval since it has at least three vertices. Choose outside $F$. The chosen vertex has a neighbor in the interval outside $F$ as well.

With two remaining vertices one step suffices, counting its spread. The first step removes at least two for $n\ge2$. After $s=\lceil n/3\rceil$ steps at most $\max(0,n-2-3(s-1))\le1$ remain. This proves the proposed bound, including $n=1$ directly. It matches Section 1 for $n\equiv0,2\pmod3$.

**Saving a round when $n=3q+1\ge10$.** It suffices to leave at most one vertex after $q$ steps. If the first offer contains an interior vertex, choose it. The first step removes three and the lemma finishes the count. Otherwise both endpoints are offered. Choose vertex 1. After spread the live interval is $[3,n]$ and $n$ remains selectable.

* If $n-1$ is offered next, choose it. This removes $3,n-2,n-1,n$, making six removals in two steps.
* Otherwise choose $n$. This removes $3,n-1,n$. At least one of the two new offers lies in $[4,n-2]$ and survives. This interval has length at least five, so after the next reveal there are at least three choices. Select a non-endpoint of this interval. Both endpoints burn by spread, and the chosen vertex and at least one of its neighbors are interior. This gives at least four removals, hence nine in three steps.

In either case apply the lemma to remaining steps until at most one vertex remains. The total is at least $3q$ removals unless the path finishes earlier.

**Exceptions.** For $n=4$ reveal both endpoints. After one step two vertices remain, so round two cannot finish. For $n=7$ again offer both endpoints and reflect so vertex 1 is chosen. Offer 3 and 4 next. Choosing 3, 4 or 7 leaves respectively three, two or two vertices after the second spread. Round three cannot finish. The upper bound gives 3 and 4 rounds respectively. The one-vertex case is immediate.

## 3. General leading term

Let $m=\lceil n/(k+1)\rceil$. Then

$$
b_k(P_n)\le m+\left\lceil\sqrt{\max(1,n-2m)}\right\rceil.
$$

**Phase one.** Call a vertex hidden if it is unburned and unrevealed. If hidden vertices remain after a reveal, some edge joins a hidden vertex to a nonhidden one by connectedness. If that neighbor is burned, any legal choice works. Otherwise ignite that revealed neighbor. At least one hidden vertex burns by the next spread, in addition to the $k$ removed from the hidden set by revelation. If no hidden vertices remain after the reveal, play arbitrarily. Thus after $m$ steps none remain hidden. Each step also burns at least two vertices whenever two remain, so at most $u=\max(0,n-2m)$ survive.

**Phase two.** At the start of round $m+1$ after spread, all survivors are selectable. Let $h=\lceil\sqrt{\max(1,u)}\rceil$. List survivors in path order. Partition this list into consecutive groups of capacities $2h-1,2h-3,\ldots,1$, truncating as necessary. Their sum is $h^2$. In the $i$th remaining round ignite a median of group $i$ if still unburned, otherwise make any legal choice. A median already burning is at least as useful.

To justify compressing the list, a group member in the same unburned interval as its median at the start of phase two has path distance at most $h-i$ from it. For a member in a different interval, a burned vertex separates them. The distance to the nearest intervening burned vertex is at most their difference in list ranks, hence at most $h-i$. The existing fire covers that member in time. This proves the bound, including when the last spread alone ends the game.

Together with Section 1 this yields $b_k(P_n)=n/(k+1)+O(\sqrt n)$ uniformly, and $b_k(P_n)\sim n/(k+1)$ whenever $k=o(\sqrt n)$. For fixed $k$ the error here is still larger than the constant requested in the question. We do not claim the proposed bound for all $k\ge3$.
