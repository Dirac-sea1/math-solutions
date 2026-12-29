# What the marked triples can force in an ordered cover

## 1. The question and the result

A **position** is an entry of a nonempty list $L$ without repetitions. Write $s,t$ for its ends. Write $P$ for the undirected path in the given order. Each label $h$ in a finite set $B$, disjoint from the positions, has a row $F(h)$ of positions. We use the following assumptions.

1. The rows cover the positions. Each row has at least three points and a private point, meaning a point in no other row.
2. Any row meeting another row has exactly three points.
3. **Escape.** For every nonempty independent set $T$ of $P$, some neighbor of $T$ belongs to no row meeting $T$.

Call this an *unmarked cover*. In a *marked cover* we also specify $S\subseteq B$ of size $3$ or $4$ consisting of triples, with union size $3|S|-4$, each having exactly one point private within $S$.

A traversal is a simple list $W$ of positions with ends $s,t$. Each transition is either an edge of $P$ or a jump using a label whose row contains both ends of the transition. The labels used for jumps are all distinct. A transition may be designated a jump even between consecutive positions. The **cost** $q$ is the number of jumps and the **gain** is $|W|+q-|L|$. Call a traversal winning if the gain is positive.

These are precisely the hypotheses and witnesses of [the registered child](https://github.com/lefttosolve2/open-math-agents/blob/dd62071435173775f473adce51affccb5e998097/reductions/mo-251558.R3.H2.R1.lean#L368-L387) once the marking is included. For a traversal, take $J$ to be the jump origins and $f$ there to be their labels. No origin repeats, $t\notin J$, and $f$ extends to the ambient finite type by the identity off $J$. Conversely each $x\in J$ has exactly one successor, giving the indicated traversal with $q=|J|$. In constructions take the disjoint union of positions and labels as the ambient type and set $F$ to the empty set off $B$. Words below color distinct positions. Repetition of a letter never identifies two positions.

**Theorem.** For every integer $k\ge3$ and each possible incidence type of $S$, there are arbitrarily large marked covers such that

- there exists a winning traversal of cost $k$ using every position,
- no winning traversal has cost less than $k$, even if positions may be omitted, and
- **every** winning traversal avoids **all** the labels in $S$.

For each type one can take $|L|=O(25^k)$. All rows can be triples. The order of the marked points can be prescribed arbitrarily.

**Proposition.** Within this ordered-cover model the universal existence of a winning traversal for marked covers is equivalent to that for unmarked covers. Even one fixed allowed incidence type in one prescribed order suffices for the forward implication.

Thus the additional marking neither supplies a bound on the necessary cost nor ensures that any marked jump can help. Both universal existence statements remain open here.

## 2. Inserting a marked family

Here are all the possible types. In each row the private point within $S$ must also be its private point in $B$. Each row's other two points give an edge between shared points. This loopless multigraph has $2|S|-4$ vertices of degree at least two. With three rows it consists of three parallel edges on two vertices. With four rows all four vertices have degree two, giving a four-cycle or two disjoint double edges. Each type is realized by adding a different private point to each of its edges.

Let $D$ be any unmarked cover with $n$ positions. Necessarily $n\ge3$. Make $d+1$ disjoint copies $D_0,\ldots,D_d$ with separately renamed labels, where $d$ is the number of distinct marked points ($5$ or $8$). Use the list

$$
 D_0,\ z_1,\ D_1,\ z_2,\ \ldots,\ z_d,\ D_d
$$

and place any of the marked families on the $z_i$ in any prescribed order. Take no other rows.

The cover and privacy conditions hold by disjointness. If an independent set meets a copy, apply escape inside that copy. Its witness is still a neighbor, and every row at the witness stays inside that copy. Otherwise the set consists of separators $z_i$ only, and any adjacent point of a copy witnesses escape.

Consider any traversal. Each copy that is visited is traversed as a single block between its ends, possibly in reverse. In fact an interior copy has just two possible boundary edges, and a visit requires both since neither global end lies inside. Each end copy has just one boundary edge and contains the corresponding global end. Simplicity rules out any repeated use of a boundary edge. The traversal restricted to a visited copy therefore gives a traversal of $D$ after reversing if necessary, with the same cost. On reversing, retain each jump label on its reversed transition.

Write $b$ for the number of visited copies, $p$ for the number of visited separators and $a$ for the number of marked jumps. Between consecutive visited copies and separators the traversal uses $2b-2$ boundary edges, counting the end copies once each and interior copies twice. Contracting each visited copy to a point gives

$$
 b+p-1=2b-2+a,\qquad
 u:=d+1-b=(d-p)+a .
$$

Here $u$ is the number of wholly omitted copies. With $g_i$ the local gain in each visited copy, the global gain is exactly

$$
 \boxed{\ \sum_{i\ {\rm visited}} g_i-(n+1)(d-p)-(n-1)a\ }. \tag{1}
$$

Indeed each missing copy costs $n$, each absent separator costs one and the $a$ marked jumps add $a$.

In particular a winning traversal always gives a winning traversal inside some copy, at no greater cost. Conversely one local win extends by using the original paths in all other copies and visiting every separator in order. This proves the proposition, including preservation of minimum winning cost when it exists. It also proves that if the gain in each copy is bounded above by $M$ with

$$
 (d+1)M\le n-1 ,
 \tag{2}
$$

then no winning traversal can use even one marked jump. We construct copies satisfying (2) next.

## 3. Two common positions per letter

Let $A,B',C$ be permutations of an alphabet of size $m$, each starting at the same distinguished letter $o$. Use the word

$$
 A\ B'\ C^{[R]},
$$

where $C^{[R]}$ replaces **each** letter by a run of $R$ copies, with $R\ge2$. Call the $2m$ positions of the prefix $A B'$ common. For each suffix position create a fresh label with row consisting of that position and the two common positions of its letter. The suffix position is private and every row is a triple. The number of positions is $n=(R+2)m$.

Every jump needs a common position. Each of those has traversal degree at most two, so

$$
 q\le 4m,\qquad \text{gain}\le 4m. \tag{3}
$$

This bound is independent of the run length.

### Escape

Count slots in a permutation from zero. Impose the following condition on $A,B'$. In each permutation one consecutive pair has both letters in even slots of the other permutation and another consecutive pair has both letters in odd slots of the other permutation. Consecutive here means in the linear list.

Suppose a nonempty independent set $T$ has every neighbor in a row meeting $T$. Every selected suffix position has an unselected neighbor in its own run. That neighbor is private, so one of the common positions of the letter must be selected. Consequently $X$, the part of $T$ in the prefix, is nonempty and contains every letter selected anywhere in $T$.

Let $N$ be the neighbors of $X$ inside the prefix and let $\mu$ exchange the two common occurrences of each letter. For $y\in N$ we have $y\notin X$. A row through $y$ meets $T$, so the letter of $y$ occurs in $X$ and $\mu(y)\in X$. Thus $N\subseteq\mu(X)$. Divide the prefix into consecutive tiles of two positions each. As $X$ is independent, each selected position has a distinct tile partner in $N$. Hence

$$
 |X|\le |N|\le |X|,\qquad N=\mu(X).
$$

In particular $X\cup N$ consists exactly of the tiles meeting $X$, and is closed under $\mu$.

No maximal run of occupied tiles is strictly internal. Its first tile after an empty tile would have to select its second slot, since otherwise a point of the empty tile belongs to $N$. Independence propagates that choice to the last tile of the run, forcing a point of the next empty tile into $N$ as well. Hence the occupied tiles form a prefix, a suffix or their union. If they do not fill the word $A B'$, there are just two crossings between occupied and empty tiles around the cyclic prefix. But occupation is by entire letters. Since $A$ and $B'$ start at $o$, the cyclic edges in $A B'$ are the multiset union of the two cyclic permutations' edges. Each permutation crosses between a proper nonempty set of letters and its complement at least twice. This is impossible.

Thus every tile is occupied, and $X$ selects exactly one occurrence per letter. Selecting the second slot of a tile rules out the first slot of the next tile. The pattern therefore alternates except possibly for a single pair of consecutive unselected positions at the change of phase. In at least one of $A,B'$ the selected positions form exactly one parity class. The other permutation must select the complementary letters. By the imposed condition two of those are consecutive, a contradiction. This proves escape.

### A bound using deleted edges

Let $H$ be the multigraph union of the three cyclic permutations on the letters, retaining each edge occurrence separately. Other than edges inside a suffix run, which project to loops and are discarded, the consecutive edges of the word correspond to distinct edge occurrences of $H$. The two interfaces supply the closing edges of $A$ and $B'$ because all permutations start at $o$. The closing edge of $C$ is unused.

For a winning traversal of cost $q$ let $D$ be the original path edges not traversed as ordinary edges. Then

$$
 1\le q,\qquad |D|=n-|W|+q\le 2q-1. \tag{4}
$$

At a retained position the degree in $D$ equals the number of jump incidences there, by equality of the old and new traversal degrees. An omitted position has degree two in $D$. Summing over each letter gives even parity, since both ends of every jump have that letter or neither does. Discarding loops preserves parity. The resulting edge set in $H$ is nonempty because some jump touches a common position and no edge at a common position projects to a loop.

Also, $D$ has at most $q$ maximal runs of consecutive edges along the original path. To see this, split $W$ at its jumps. The resulting $q+1$ ordinary segments are disjoint intervals in the original order, possibly singletons, each traversed in one direction. In that order they include both endpoints and leave one nonempty gap of deleted edges between each consecutive pair. Gaps can touch at a retained singleton. In particular any collection of deleted edges separated from one another by retained ordinary edges has size at most $q$.

## 4. Prescribing the exact minimum cost

Fix $k\ge3$, set $r=2k-3$ and take any $m\ge5^{2k}$. We build three permutations as in Section 3. In addition to the parity condition for escape, we prescribe exactly one cycle $Z$ of length at most $r$ in $H$, counting two parallel edges as a cycle of length two. Its length will be $k$.

### Prescribed slots

Choose distinct letters $c_0,\ldots,c_{k-1}$ different from $o$. Take $Z$ with edges

$$
 e_i=\{c_i,c_{i+1\bmod k}\},\qquad 0\le i<k .
$$

Prescribe $e_i$ as a linear consecutive pair of slots in $A$ for even $i$ and in $B'$ for odd $i$, with the one exception that $e_{k-1}$ goes in $C$ when $k$ is odd. These prescriptions form a matching in each permutation. No letter of $Z$ occurs twice in $C$ among prescribed pairs.

Use eight more distinct letters for the four pairs in the parity condition. Each such pair gets consecutive slots in one of $A,B'$ and two individually placed slots of the requested parity in the other. Fix $o$ in slot zero of each permutation. In each layer separate all prescribed groups (single slots or consecutive pairs) by cyclic distances greater than $r$. There is ample space. For instance use different groups starting at slots $j(r+4)$ or $j(r+4)+1$ for $1\le j\le k+8$, apart from $o$ at zero. The bound $(k+10)(r+4)<5^{2k}$ follows at $k=3$ and then by induction. These spacings leave the closing gaps longer than $r$ too.

Each pair prescribing $Z$ defines a cut on the path, at the boundary of two runs for a pair in $C$. The two possible orders of the letters within each pair are still free. Between any two successive prescribed cuts there is a non-loop edge outside $Z$.

### Choosing the orders for a spanning traversal

Remove the $k$ prescribed cuts, giving $2k$ distinct exposed positions. Pair the two exposed positions of each letter $c_i$. This is a legal jump. If the two positions are common use any row of the letter, and if one is private use its row. Different letters use different labels.

Choose the pair orders to minimize the number of connected components after adding these jumps. The original endpoints have degree one, and all other positions have degree two. Hence there is one path between the original endpoints and possibly cycles. If disconnected, some removed cut has ends in different components because the original path was connected. Reversing the order of the two letters on this cut exchanges the other ends of the two jumps incident to it. If the cut is in $C$, exchange the two equal-length runs. This leaves all other cut positions fixed. The exchange merges two cycles or merges a cycle with the endpoint path. Indeed removing one edge of each cycle opens it into a path, and in the second case the opened cycle joins the two pieces of the endpoint path. This contradicts minimality.

Fix the resulting orders. Every completion of the remaining slots now gives a spanning win of cost $k$.

### Completing the permutations

We give the completion argument since having a graph of large girth alone would not guarantee the prescribed cuts and the escape condition.

Among completions minimize lexicographically the counts of cycles other than $Z$ at lengths $2,3,\ldots,r$. Call any such cycle of length at most $r$ bad. Suppose the shortest bad cycle has length $\ell$. The girth is at least $\min(k,\ell)$ and $2\min(k,\ell)>\ell$.

The bad cycle must switch between permutation layers, since one layer by itself has cycle length $m>r$. At some switch, one of the two incident layers has a free slot there. Otherwise each maximal part within a layer has prescribed slots at both ends. By spacing, such a part of length at most $r$ can only be the edge of a prescribed consecutive pair. Among these edges only $Z$ forms a cycle, since the four parity pairs are disjoint from each other and from $Z$. This contradicts badness.

Call the switch letter $x$, its free layer $U$, and its two neighbors there $a,b$. In $U$ choose another free letter $y$ at graph distance greater than $r+2$ from $x$ in the old multigraph. This is possible since a ball of that radius has size at most

$$
 1+6\sum_{j=0}^{r+1}5^j=1+\tfrac{6}{4}(5^{r+2}-1),
$$

there are at most $k+9$ fixed slots in $U$, and the sum of these bounds is less than $m$. Write $c,d$ for the neighbors of $y$ in $U$. Interchange the slots of $x,y$ there. This removes $xa,xb,yc,yd$ in that layer, replacing them by $ya,yb,xc,xd$ at the transposed slots. No prescribed edge changes.

Consider any cycle of length at most $\ell$ after the interchange. In the common graph obtained by deleting the four changed edges the two triples $\{x,a,b\}$ and $\{y,c,d\}$ are at distance greater than $r$. Thus a short cycle using changed edges must use an even number of them. It cannot use four. Indeed $y$ is already saturated by $ay,yb$ and $x$ by $cx,xd$, so with no short path between the two triples in the common graph one can only close two separate cycles.

If the two new edges are $ay,yb$, replace that part by $ax,xb$ in the old graph. If the remaining $a$–$b$ path goes through $x$, its two parts from $a$ and $b$ to $x$, with the corresponding old edges, form two old cycles of total length at most $\ell$, impossible by the girth bound. Thus the replacement gives a simple old cycle of equal length. The case $cx,xd$ is symmetric. If the two changed edges are one of each kind, say $ay,xc$, there must be common-graph paths from $a$ to $x$ and from $c$ to $y$. Closing them by $ax$ and $cy$ again gives two old cycles of total length at most $\ell$, impossible.

Consequently each short cycle maps injectively to an old one of the same length, fixing unchanged cycles. The images of changed cycles use both old edges at $x$ in $U$ or both at $y$ in $U$, and identify their unique preimages. No changed cycle maps to $Z$ since every edge of $Z$ is prescribed. The chosen bad cycle is missed since it switches layers at $x$ and is too short to visit $y$. This strictly improves the lexicographic counts, a contradiction. Thus the only cycle through length $r$ is $Z$.

### Excluding a cheaper win

A win with $q<k$ would delete at most $r$ edges by (4). The nonempty even edge set of Section 3 decomposes into edge-disjoint cycles, so it must be precisely $Z$. The prescribed $k$ cuts are separated by retained ordinary edges, forcing $q\ge k$. This contradiction proves exact minimum cost.

Finally set $R=40$. By (3) we have $(d+1)4m\le36m<42m=n$ for both values of $d$. Apply Section 2. Every win avoids the marked labels by (2), none costs less than $k$, and the local spanning win extends to a global spanning win. Taking $m=5^{2k}$ gives at most $378\cdot25^k+8$ positions. Larger $m$ give arbitrarily large examples. This proves the theorem.
