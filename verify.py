"""Finite checks for FO+MOD query evaluation on graphs.

Transitions, projections and separated products carry both presence and
residues. Direct formula evaluation quantifies over the input matrix.
The tests require only the Python standard library.
"""
import math
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb, factorial
from fractions import Fraction
from random import Random

if not __debug__:
    raise RuntimeError("assertions must be enabled")
rng = Random(628360)
checks = Counter()
INF = math.inf


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    checks[name] += 1


def period(moduli):
    result = 1
    for m in moduli:
        assert m > 0
        result = result // math.gcd(result, m) * m
    return result


def query_moduli(formula):
    if formula[0] == "mod":
        yield formula[1]
    for arg in formula[1:]:
        if isinstance(arg, tuple):
            yield from query_moduli(arg)


def pairs(n):
    return list(combinations(range(n), 2))


def matrix(n, mask):
    a = [[0] * n for _ in range(n)]
    for h, (i, j) in enumerate(pairs(n)):
        a[i][j] = a[j][i] = (mask >> h) & 1
    return a


def dist(g):
    n = len(g)
    a = [[0 if i == j else 1 if g[i][j] else INF
          for j in range(n)] for i in range(n)]
    for z in range(n):
        for i in range(n):
            for j in range(n):
                a[i][j] = min(a[i][j], a[i][z] + a[z][j])
    return a


def subsets(x):
    x = tuple(x)
    for t in range(len(x)+1):
        yield from combinations(x, t)


def partitions(s):
    if not s:
        yield ()
        return
    for tail in partitions(s[1:]):
        yield ((s[0],),) + tail
        for j in range(len(tail)):
            b = (s[0],) + tail[j]
            yield tuple(sorted((b,) + tail[:j] + tail[j+1:]))


def group(xs, key):
    d = defaultdict(list)
    for i in xs:
        d[key(i)].append(i)
    return tuple(sorted(tuple(v) for v in d.values()))


def owners(part):
    return {x: i for i, block in enumerate(part) for x in block}


def vc(rows, n):
    return max([-1] + [m.bit_count() if hasattr(int, 'bit_count') else bin(m).count('1')
                       for m in range(1 << n)
                       if len({x & m for x in rows}) == 2**bin(m).count('1')])


def test_traces():
    for n in range(1, 4):
        for rows in subsets(range(1 << n)):
            d = vc(rows, n)
            ne = 0
            for j in range(n):
                for b in (0, 1):
                    layer = [x for x in rows if (x >> j) & 1 == b and x ^ (1 << j) in rows]
                    ne += len(layer)
                    if layer:
                        check("VC drop", vc(layer, n) < d)
            check("Hamming", ne <= 2 * d * len(rows))
    for m in range(1, 9):
        for _ in range(30):
            families = [set(rng.sample(range(1 << m), rng.randint(1, min(40, 1 << m))))
                        for _ in range(3)]
            start = sum(map(len, families))
            bound = Fraction()
            for k in range(m, 0, -1):
                losses = [sum(len(f) - len({x & ~(1 << j) for x in f}) for f in families)
                          for j in range(k)]
                h = sum(sum(bin(x ^ y).count("1") == 1 for x, y in combinations(f, 2))
                        for f in families)
                check("deletion totals", h == sum(losses))
                bound += Fraction(h, k)
                j = losses.index(min(losses))
                families = [{(x & ((1 << (k-1))-1) & ~(1 << j)) |
                             (((x >> (k-1)) & 1) << j if j < k-1 else 0) for x in f}
                            for f in families]
            check("grouped reduction", start-3 <= bound and all(len(f) == 1 for f in families))
    for h in range(10):
        p = Fraction(1, 2**(h+1))
        for size in range(2**h, 2**(h+1)):
            check("private labels", size * p * (1-p)**(size-1) >= Fraction(1, 8))
    for t in range(3, 9):
        for D in range(2*t, 65):
            prob = Fraction(comb(D, 2), D*D*comb(t, 2)) * Fraction(D-1, D)**(D-2)
            check("density constant", prob >= Fraction(1, 16*comb(t, 2)))
    # Enumerate all samples exactly in the density lemma's range D >= 2t.
    t, D = 3, 6
    gamma = Fraction(1, 16*comb(t, 2)*2*t*t)
    for x in (6, 7, 8):
        rows = [set(rng.sample(range(x), D)) for _ in range(x)]
        assert x < t*t  # Every pair is nonrich.
        val = Fraction()
        for U in subsets(range(x)):
            e = {tuple(sorted(row.intersection(U))) for row in rows if len(row.intersection(U)) == 2}
            val += (len(e)-D*gamma*len(U))*Fraction((D-1)**(x-len(U)), D**x)
        check("density expectation", val >= gamma*x)


class Sample:
    def __init__(self, n, B):
        self.n, self.B = n, B
        self.h = [0]*n
        self.reset = [0]*n
        self.blocks = (tuple(range(n)),)
        self.cols, self.kept = [], []

    def push(self, col):
        n, B = self.n, self.B

        def weight(i):
            a, b = divmod(self.h[i], B)
            return (1 << a)*(B+b)

        before = sum(weight(i) for i in range(n))
        split = [group(block, lambda v: col[v]) for block in self.blocks]
        minority = [x for sub in split if len(sub) == 2 for x in min(sub, key=len)]
        take = sum(weight(i) for i in minority) >= n*n*B
        self.cols.append(col)
        if take:
            self.kept.append(col)
            self.blocks = tuple(sorted(block for sub in split for block in sub))
            for v in minority:
                self.reset[v] += 1
                self.h[v] = 0
        else:
            for v in minority:
                self.h[v] += 1
        after = sum(weight(i) for i in range(n))
        check("weight", 2*(after-before) <= (-n*n*B if take else 2*n*n))
        check("weight cap", after <= n*B+len(self.cols)*n*n <= n*B+n**3)
        check("sample rate", len(self.kept)*B <= 2*len(self.cols))
        check("trace partition", self.blocks == group(range(n), lambda i: tuple(a[i] for a in self.kept)))
        for i in range(n):
            assert 2**self.reset[i] <= n
        return take

    def finish(self):
        for block in self.blocks:
            for x, y in combinations(block, 2):
                diff = sum(c[x] != c[y] for c in self.cols)
                check("misses", diff <= 2*(1+self.n.bit_length())*self.B*(2+2*self.n.bit_length()))


def part(g, S):
    return group(range(len(g)), lambda x: tuple((x == y, g[x][y]) for y in sorted(S)))


def levels(g, S, H):
    p = [part(g, S)]
    for _ in range(H-1):
        old = owners(p[-1])
        p.append(group(range(len(g)), lambda x: (old[x],
            tuple(frozenset(g[x][v] for v in c) for c in p[-1]))))
    return p


def update(g, parts, column):
    n = len(g)
    # Refine lower parts, splitting again only on changed upper signatures.
    old = parts
    pi = owners(old[0])
    new = [group(range(n), lambda x: (pi[x], x == column, g[x][column]))]
    for t in range(1, len(old)):
        counts = {}
        for b in old[t-1]:
            kids = [u for u in new[-1] if u[0] in b]
            big = max(kids, key=len)
            for x in range(n):
                v = sum(g[x][y] for y in b)
                for c in kids:
                    if c != big:
                        counts[x, c] = sum(g[x][y] for y in c)
                        v -= counts[x, c]
                counts[x, big] = v
                check("small side", all(len(k)*2 <= len(b) for k in kids if k != big))
        co, po = owners(new[-1]), owners(old[t])
        new.append(group(range(n), lambda x: (co[x], po[x],
            tuple((counts[x, c] > 0, counts[x, c] < len(c)) for c in new[-1]))))
    return new


def rectangle_bit(g, U, V, a, b):
    proposals = []
    if all(any(g[x][y] == a for x in U) for y in V):
        proposals.append(a)
    if all(any(g[x][y] == b for y in V) for x in U):
        proposals.append(b)
    if proposals:
        return min(proposals)
    assert a == b
    return 1-a


def lift_partition(g, P):
    T = sorted(min(c) for c in P)
    pi = owners(P)
    Q = group(range(len(g)), lambda x: (pi[x], tuple(g[x][y] for y in T)))
    D = [[-1]*len(g) for _ in g]
    for X in P:
        for Y in P:
            for U in group(X, lambda x: g[x][min(Y)]):
                for V in group(Y, lambda y: g[min(X)][y]):
                    a, b = g[U[0]][min(Y)], g[min(X)][V[0]]
                    z = rectangle_bit(g, U, V, a, b)
                    for x in U:
                        for y in V:
                            D[x][y] = z
    check("symmetric", all(D[i][j] == D[j][i] in (0, 1) for i in range(len(g)) for j in range(len(g))))
    check("constant rectangle", all(len({D[x][y] for x in U for y in V}) == 1 for U in Q for V in Q))
    return Q, D


def check_default(g, P):
    _, D = lift_partition(g, P)
    for X in P:
        for Y in P:
            for bit in (0, 1):
                for x in X:
                    reached = {x}
                    for step in range(3):
                        target = Y if step % 2 == 0 else X
                        reached = {v for v in target if any(g[u][v] == bit for u in reached)}
                    check("three steps", all(y in reached for y in Y if x != y and D[x][y] == bit and g[x][y] != bit))


def packed_counts(columns, n, width):
    """Sum bit planes of equally packed columns, then unpack each row."""
    r = len(columns)
    leaves = 1 << (r-1).bit_length()
    counts = []
    for block in range((n+width-1)//width):
        layer = [[c[block]] for c in columns] + [[0]]*(leaves-r)
        while len(layer) > 1:
            parents = []
            for left, right in zip(layer[::2], layer[1::2]):
                planes = []
                carry = 0
                for a, b in zip(left, right):
                    planes.append(a ^ b ^ carry)
                    carry = (a & b) | ((a ^ b) & carry)
                parents.append(planes+[carry])
            layer = parents
        for lane in range(width):
            counts.append(sum(((plane >> lane) & 1) << j
                              for j, plane in enumerate(layer[0])))
    assert not any(counts[n:])
    return counts[:n]


def test_packing():
    sample = Random(368)
    for n in (1, 2, 3, 5, 8, 13, 31, 32, 47, 65, 128, 129):
        width = (n+2).bit_length()-1
        rows = [[sample.randrange(2) for _ in range(n)] for _ in range(n)]
        rows[0] = [1]*n
        if n > 1:
            rows[1] = [0]*n
        packed = [[sum(rows[i][v] << (i-start)
                       for i in range(start, min(start+width, n)))
                   for start in range(0, n, width)] for v in range(n)]
        order = list(range(n))
        sample.shuffle(order)
        for r in range(1, n+1):
            child = order[:r]
            actual = packed_counts([packed[v] for v in child], n, width)
            check("packed row sums", actual == [sum(row[v] for v in child) for row in rows])
            check("retained counts", [sum(row)-a for row, a in zip(rows, actual)]
                  == [sum(row[v] for v in order[r:]) for row in rows])


def test_defaults():
    for n in range(1, 6):
        for bits in range(1 << len(pairs(n))):
            g = matrix(n, bits)
            for P in partitions(tuple(range(n))):
                check_default(g, P)
                checks["graph partitions"] += 1
    assert checks["graph partitions"] == 54253
    X, Y = (0, 1, 2), (3, 4, 5)
    for mask in range(1 << 9):
        g = matrix(6, 0)
        for k, (x, y) in enumerate(product(X, Y)):
            g[x][y] = g[y][x] = (mask >> k) & 1
        check_default(g, (X, Y))
        checks["binary rectangles"] += 1
    assert checks["binary rectangles"] == 512
    # The former equal-bit rule chose one despite a distance of five.
    g = matrix(6, 0)
    for x, y in ((1, 3), (2, 3), (0, 4), (0, 5), (1, 4)):
        g[x][y] = g[y][x] = 1
    check("changed default", dist(g)[2][5] == 5 and lift_partition(g, (X, Y))[1][2][5] == 0)
    g = matrix(6, 0)
    g[1][4] = g[4][1] = 1
    _, D = lift_partition(g, (X, Y))
    flipped = [[int((x in X) != (y in X) and not g[x][y]) for x in range(6)] for y in range(6)]
    check("sharp default", D[1][4] == 0 and dist(flipped)[1][4] == 3)


def test_structure():
    for n in range(2, 5):
        for bits in range(1 << len(pairs(n))):
            g = matrix(n, bits)
            for S in subsets(range(n)):
                old = levels(g, set(S), 3)
                for v in set(range(n))-set(S):
                    check("incremental", update(g, old, v) == levels(g, set(S)|{v}, 3))
    for n in (8, 19, 48, 96):
        for B in (1, 2, 4, 8, 32):
            for mode in (0, 1, 2):
                obj = Sample(n, B)
                for j in range(n):
                    col = [rng.randrange(2) if mode == 0 else i == 0 for i in range(n)]
                    if mode == 2:
                        for block in obj.blocks:
                            for v in block[:len(block)//2]:
                                col[v] = 1
                    checks["selected"] += obj.push(tuple(col))
                obj.finish()
    assert checks["selected"] > 0
    for _ in range(60):
        n = 10
        g = matrix(n, rng.randrange(1 << len(pairs(n))))
        # Directly generate a saturated refinement at aggressive thresholds.
        A = set(rng.sample(range(n), 2))
        S = set()
        rep_seen = set()
        sample = Sample(n, rng.randint(1, 3))
        H = rng.randint(1, 3)
        L = rng.randint(0, 2)
        while True:
            R = levels(g, A|S, H)[-1]
            for v in sorted({min(c) for c in R}-rep_seen):
                rep_seen.add(v)
                if sample.push(tuple(g[v])):
                    S.add(v)
            for block in sample.blocks:
                if not S.intersection(block):
                    S.add(block[0])
            if R != levels(g, A|S, H)[-1]:
                continue
            mixed = [v for v in range(n) if sum(len({g[v][x] for x in c}) == 2 for c in R) > L]
            if not mixed:
                break
            assert mixed[0] not in S
            S.add(mixed[0])
        assert rep_seen == {min(c) for c in R}
        Q = part(g, S)
        F = [[0]*n for _ in g]
        for X in Q:
            w = min(S.intersection(next(set(bl) for bl in sample.blocks if X[0] in bl)))
            for Y in Q:
                a, b = [x for x in X if x in rep_seen], [y for y in Y if y in rep_seen]
                default = int(2*sum(g[x][y] for x in a for y in b) > len(a)*len(b))
                assert len({g[w][v] for v in Y}) == 1
                for x in X:
                    for y in Y:
                        F[x][y] = int(x != y and g[x][y] != default)
        pi = owners(R)
        h = max(len({pi[y] for y in range(n) if F[x][y]}) for x in range(n))
        d = dist(F)
        for x in range(n):
            check("radius growth", sum(any(d[x][v] <= H for v in c) for c in part(g, A|S)) <= (1+h)**H)
    for _ in range(120):
        n = 9
        g = matrix(n, rng.randrange(1 << len(pairs(n))))
        R = group(range(n), lambda v: v//2)
        pi = owners(R)
        Q = group(range(n), lambda v: pi[v]//2)
        qi = owners(Q)
        H = [[rng.randrange(2) for __ in Q] for _ in Q]
        h = max(len({pi[y] for y in range(n) if g[x][y] != H[qi[x]][qi[y]]}) for x in range(n))
        reps = [{min(c) for c in R if c[0] in b} for b in Q]
        D = [[int(2*sum(g[x][y] for x in X for y in Y) > len(X)*len(Y)) for Y in reps] for X in reps]
        actual = max(len({pi[y] for y in range(n) if g[x][y] != D[qi[x]][qi[y]]}) for x in range(n))
        check("symmetrization", actual <= 3*h)


def radius(t):
    return 12**t


def cutoff(t):
    return 2*radius(t)


def clip(x, limit):
    return x if x <= limit else INF


def comps(k, adjacent):
    remain = set(range(k))
    out = []
    while remain:
        seen = {min(remain)}
        while True:
            add = {v for v in remain-seen if any(adjacent(v, w) for w in seen)}
            if not add:
                break
            seen.update(add)
        remain.difference_update(seen)
        out.append(tuple(sorted(seen)))
    return tuple(out)


def propagate(n, joins, labels, limit):
    result = [{labels[v]: 0} for v in range(n)]
    for step in range(1, min(limit, n)+1):
        new = [dict(row) for row in result]
        for A, B in joins:
            ys = {c for y in B for c in result[y]}
            for x in A:
                for c in ys:
                    new[x].setdefault(c, step)
        if result == new:
            break
        result = new
    return result


class Engine:
    """Direct semantics and an independent table algorithm on the same stages."""
    def __init__(self, g, cuts, h, marks=None, modulus=1, through=None):
        assert modulus >= 1
        self.mod = modulus
        self.masses = {}
        self.g, self.n, self.h = g, len(g), h
        self.V = range(self.n)
        self.marks = tuple(marks) if marks is not None else (0,)*self.n
        self.M = h+1
        # Isolated histogram tests need only the bottom levels of the budget.
        through = h if through is None else through
        assert 0 <= through <= h
        self.cap = cutoff(h)
        self.cache = []
        for method in ('jump', 'advance', 'candidates'):
            fn = lru_cache(None)(getattr(self, method))
            setattr(self, method, fn)
            self.cache.append(fn)
        self.q, self.default = [], []
        zero = [[0]*self.n for _ in g]
        if cuts == "two gaps":
            assert self.n >= 14
            links = [[0]*self.n for _ in g]
            for u in (3, 7):
                links[u][u+1] = links[u+1][u] = 1
            self.q = [tuple((v,) for v in self.V)]*3
            self.default = [g, zero, links]
        elif cuts == "same path":
            self.q = [tuple((v,) for v in self.V), (tuple(self.V),), (tuple(self.V),)]
            self.default = [g, zero, zero]
        elif cuts is None:
            # Isolate the interface. One arbitrary graph, then a complete join.
            self.q = [tuple((v,) for v in self.V), (tuple(self.V),)]
            self.default = [g, zero]
        else:
            for S in cuts:
                Q, D = lift_partition(g, part(g, S))
                self.q.append(Q)
                self.default.append(D)
        self.s = len(self.q)
        self.q.append((tuple(self.V),))
        self.default.append(zero)
        self.co = [owners(P) for P in self.q]
        self.J, self.updates, self.parents = [], [], []
        self.A, self.R, self.d, self.maps, self.short = [], [], [], [], []
        self.R.append(zero)
        rects = []
        for i in range(self.s+1):
            if i:
                j = i-1
                parents = tuple(self.co[i][u[0]] for u in self.q[j])
                assert all(self.co[i][v] == parents[self.co[j][v]] for v in self.V)
                self.parents.append(parents)
                J = tuple((a, b) for a, X in enumerate(self.q[j]) for b, Y in enumerate(self.q[j])
                          if (a != b or len(X)>1) and (i == self.s or
                              self.default[j][X[0]][Y[0]] != self.default[i][X[0]][Y[0]]))
                self.J.append(J)
                rects.extend((self.q[j][a], self.q[j][b]) for a, b in J)
                self.R.append([[int(x != y and (self.R[j][x][y] or
                    (self.co[j][x], self.co[j][y]) in J)) for y in self.V] for x in self.V])
                check("rectangular update", all(self.R[i][x][y] ==
                    int(i == self.s or any(g[x][y] != self.default[k][x][y] for k in range(i+1)))
                    for x, y in pairs(self.n)))
            self.d.append(dist(self.R[i]))
            self.A.append(tuple(rects))
            z = propagate(self.n, rects, self.co[i], self.cap)
            m = [tuple(z[x].get(c, INF) for c in range(len(self.q[i]))) for x in self.V]
            check("hop propagation", all(m[x][c] == clip(min(self.d[i][x][y] for y in X), self.cap)
                for x in self.V for c, X in enumerate(self.q[i])))
            self.maps.append(m)
            if i:
                M = self.maps[j]
                reached = propagate(self.n, rects, self.co[j], self.cap)
                updates = {}
                for x, key in enumerate(M):
                    prefix = tuple(reached[x].get(c, INF) for c in range(len(self.q[j])))
                    by_parent = [INF]*len(self.q[i])
                    for c, parent in enumerate(parents):
                        by_parent[parent] = min(by_parent[parent], prefix[c])
                    check("propagated prefix", tuple(by_parent) == m[x] and all(prefix[c] ==
                          clip(min(self.d[i][x][w] for w in X), self.cap)
                          for c, X in enumerate(self.q[j])))
                    value = prefix, tuple(by_parent)
                    if key in updates:
                        check("repeated map", updates[key] == value)
                    updates[key] = value
                self.updates.append(updates)
                mm = propagate(self.n, rects, M, self.cap)
                table = {}
                for ls in mm:
                    for u, v in product(ls, repeat=2):
                        key = (u, v)
                        if key not in table:
                            table[key] = self.jump(i-1, u, v)
                self.short.append(table)
                for x, y in product(self.V, repeat=2):
                    expected = min((min(self.d[i][x][v] for v in self.q[j][a]) + 1
                                    + min(self.d[j][w][y] for w in self.q[j][b])
                                    for a, b in self.J[j]), default=INF)
                    check("last join", table.get((M[x], M[y]), INF) == clip(expected, self.cap))
            check("pair oracle", all(self.pair(i, x, y) == clip(self.d[i][x][y], self.cap)
                                     for x in self.V for y in self.V))
        self.ids, self.data = {}, []
        self.tag, self.pieces, self.unary = {}, {}, {}
        self.active = {}
        for method in ("direct", "project", "combine", "lift", "options"):
            fn = lru_cache(None)(getattr(self, method))
            setattr(self, method, fn)
            self.cache.append(fn)
        for t in range(through+1):
            if t:
                self.group(t)
            for i in range(self.s+1):
                for x in self.V:
                    if i == 0:
                        self.unary[i, t, x] = self.base(t, (x,))
                    else:
                        self.unary[i, t, x] = self.lift(self.unary[i-1, t, x])
                    check("singleton lift", self.unary[i, t, x] == self.direct(i, t, (x,)))
        self.access, self.totals, self.local, self.retained = {}, {}, {}, {}
        if isinstance(cuts, list) and not cuts[-1]:
            # The terminal color is appended before taking the maximum.
            Rmax = 4*(self.M+1)*self.cap
            widths = [max(len({self.co[i-1][y] for y in self.V if self.d[i][x][y] <= Rmax})
                          for x in self.V) for i in range(1, self.s+1)]
            check("terminal width", widths[-1] == len(self.q[self.s-1]) <= 2
                  and max(widths) >= widths[-1])

    def clear(self):
        for fn in self.cache:
            fn.cache_clear()
        self.ids.clear()
        self.data.clear()

    def jump(self, j, m, n):
        after = self.updates[j][m][0]
        return clip(min([INF]+[after[u]+1+n[v] for u, v in self.J[j]]), self.cap)

    def pair(self, i, x, y):
        a = 0 if x == y else INF
        for j in range(i):
            a = min(a, self.short[j].get((self.maps[j][x], self.maps[j][y]), INF))
        return a

    def group(self, t):
        for x in self.V:
            self.tag[self.s, t, x] = ()
        d = cutoff(t-1)
        for j in reversed(range(self.s)):
            classes = defaultdict(list)
            for x in self.V:
                classes[self.unary[j, t-1, x], self.tag[j+1, t, x]].append(x)
            for (beta, mu), vs in classes.items():
                rest = vs[:]
                groups = []
                while rest:
                    pick = []
                    for z in rest:
                        if all(self.pair(j, z, w) > 2*d for w in pick):
                            pick.append(z)
                            if len(pick) > self.M:
                                break
                    if len(pick) <= self.M:
                        break
                    groups.append(tuple(pick))
                    for z in pick:
                        rest.remove(z)
                        self.tag[j, t, z] = (0,) + mu
                residue = defaultdict(list)
                for z in rest:
                    u = next(k for k, w in enumerate(pick, 1) if self.pair(j, z, w) <= 2*d)
                    self.tag[j, t, z] = (u,) + mu
                    residue[u].append(z)
                pieces = {u: (pick[u-1], tuple(v)) for u, v in residue.items()}
                check("diameter", all(self.d[j][z][w] <= 4*d for _, r in pieces.values() for z in r for w in r))
                self.pieces[j, t, beta, mu] = (groups, pieces)
                self.masses[j, t, beta, mu] = len(vs) % self.mod
            labels = [(self.unary[j, t-1, z], self.tag[j+1, t, z]) for z in self.V]
            check("tag alphabet", len({self.tag[j, t, v] for v in self.V}) <= (self.M+1)**(self.s-j))
            visible = propagate(self.n, self.A[j], labels, radius(t))
            for _, v in self.J[j]:
                self.active[j, t, v] = {key for y in self.q[j][v] for key in visible[y]}

    def put(self, j, t, root, pairs_, lower, exts):
        # Every incoming entry denotes a nonempty fiber, even at residue 0.
        lists = []
        for row in exts:
            values = {}
            for c, tag, weight in row:
                k = c, tag
                if k in values:
                    checks['merged cells'] += 1
                values[k] = (values.get(k, 0) + weight) % self.mod
            lists.append(frozenset((c, tag, w) for (c, tag), w in values.items()))
        rec = (j, t, tuple(root), tuple(tuple(r) for r in pairs_), lower, tuple(lists))
        if rec not in self.ids:
            self.ids[rec] = len(self.data)
            self.data.append(rec)
        return self.ids[rec]

    def base(self, t, x):
        assert len(set(x)) == 1
        unary = [(self.co[0][v], self.marks[v], self.maps[0][v]) for v in x]
        D = [[(0, 0, 0)]*len(x) for v in x]
        lower, entries = None, ()
        if t:
            lower = self.base(t-1, x)
            item = self.base(t-1, x+(x[0],)), self.tag[0, t, x[0]], 1
            entries = [[item] for _ in x]
        return self.put(0, t, unary, D, lower, entries)

    def direct(self, j, t, x):
        # Independent Floyd distances and explicit quantification, no product or lifting.
        root = [(self.co[j][v], self.marks[v],
                tuple(clip(min(self.d[j][v][w] for w in C), self.cap) for C in self.q[j]))
                for v in x]
        D = [[(clip(self.d[j][v][w], cutoff(t)), self.R[j][v][w],
               self.R[j][v][w]*self.g[v][w]) for w in x] for v in x]
        lower, entries = None, ()
        if t:
            lower = self.direct(j, t-1, x)
            entries = [[(self.direct(j, t-1, x+(z,)), self.tag[j, t, z], 1) for z in self.V
                        if self.d[j][v][z] <= radius(t)] for v in x]
        return self.put(j, t, root, D, lower, entries)

    def project(self, rec, I):
        j, t, root, D, lower, exts = self.data[rec]
        if I == tuple(range(len(root))):
            return rec
        if t:
            lower = self.project(lower, I)
            exts = [[(self.project(u, I+(len(root),)), tag, a) for u, tag, a in exts[i]] for i in I]
        return self.put(j, t, [root[i] for i in I], [[D[i][k] for k in I] for i in I], lower, exts)

    def combine(self, a, b):
        j, t, r, D, low, E = self.data[a]
        k, s, u, F, sub, H = self.data[b]
        assert (j, t) == (k, s)
        m, n = len(r), len(u)
        P = [line+((INF, 0, 0),)*n for line in D] + [((INF, 0, 0),)*m+line for line in F]
        ext = []
        if t:
            order = tuple(range(m))+tuple(range(m+1, m+n+1))+(m,)
            for ls in E:
                ext.append([(self.project(self.combine(c, sub), order), w, a) for c, w, a in ls])
            for ls in H:
                ext.append([(self.combine(low, c), w, a) for c, w, a in ls])
            low = self.combine(low, sub)
        return self.put(j, t, r+u, P, low, ext)

    def product_key(self, key):
        (indices, a), *tail = key
        for I, b in tail:
            indices = indices+I
            a = self.combine(a, b)
        record = self.project(a, tuple(indices.index(i) for i in range(len(indices))))
        check_product_size(self, key, record)
        return record

    def advance(self, rec):
        j, t, root, D, _, _ = self.data[rec]
        unary = [(self.parents[j][c], m, self.updates[j][U][1]) for c, m, U in root]
        P = []
        for a, (x, _, U) in enumerate(root):
            row = []
            for b, (y, _, V) in enumerate(root):
                d, resolved, bit = D[a][b]
                if d != 0 and not resolved and (x, y) in self.J[j]:
                    resolved = 1
                    bit = self.default[j][self.q[j][x][0]][self.q[j][y][0]]
                row.append((clip(min(d, self.jump(j, U, V)), cutoff(t)), resolved, bit))
            P.append(row)
        return unary, P

    def candidates(self, rec):
        j, t, root, _, _, ext = self.data[rec]
        visible = {(u, tag) for ls in ext for u, tag, _ in ls}
        near = set()
        seen = defaultdict(set)
        d = cutoff(t-1)
        for u, tag in visible:
            beta = self.project(u, (len(root),))
            blocked = any(k[0] <= d for k in self.data[u][3][-1][:-1])
            seen[beta, tag[1:]].add((tag[0], blocked))
            if blocked:
                near.add((u, tag))
        query = set(seen)
        for _, _, m in root:
            cost = self.updates[j][m][0]
            for a, b in self.J[j]:
                remaining = radius(t) - cost[a] - 1
                if remaining < 0:
                    continue
                # The side list was built for the full radius. Only the
                # unused budget can pay for the old suffix from b.
                for beta, mu in self.active[j, t, b]:
                    old_map = self.data[beta][2][0][2]
                    if old_map[b] <= remaining:
                        query.add((beta, mu))
        far = {}
        for beta, mu in query:
            groups, pieces = self.pieces[j, t, beta, mu]
            valid = [0] if groups else []
            for k in pieces:
                if (k, False) in seen[beta, mu] or (k, True) not in seen[beta, mu]:
                    valid.append(k)
            if valid:
                far[beta, mu] = tuple(valid)
        return near, far, query

    def lift(self, rec):
        j, t, root, _, low, ext = self.data[rec]
        U, P = self.advance(rec)
        out = []
        if t:
            newlow = self.lift(low)
            _, far, query = self.candidates(rec)
            # Identify the disjoint blocked part by its first close anchor.
            blocks = defaultdict(list)
            by_anchor = []
            for index, row in enumerate(ext):
                entries = defaultdict(list)
                for child, tag, w in row:
                    beta = self.project(child, (len(root),))
                    k = beta, tag[1:]
                    entries[k].append((child, w))
                    close = [v for v, val in enumerate(self.data[child][3][-1][:-1])
                             if val[0] <= cutoff(t-1)]
                    if close and close[0] == index:
                        if len(close) > 1:
                            checks['multiple blockers'] += 1
                        blocks[k].append((child, w))
                by_anchor.append(entries)
            for k, (_, _, m) in enumerate(root):
                ls = []
                for beta, mu in query:
                    B = beta, mu
                    sig = self.data[beta][2][0][2]
                    if self.jump(j, m, sig) > radius(t):
                        # Only the actual old anchor list contributes here.
                        for child, w in by_anchor[k][B]:
                            ls.append((self.lift(child), mu, w))
                            checks['preserved slice'] += 1
                        continue
                    # The shortcut admits this whole class. Ignore old membership
                    # at this anchor. No z is summed twice in blocks[B].
                    if by_anchor[k][B] and B in far:
                        checks['overlap with shortcut'] += 1
                    mass = self.masses[j, t, beta, mu]
                    for child, w in blocks[B]:
                        ls.append((self.lift(child), mu, w))
                        mass -= w
                    mass %= self.mod
                    if B in far:
                        ls.append((self.lift(self.combine(low, beta)), mu, mass))
                        checks['far lifts'] += 1
                        if not mass:
                            checks['positive far zero residue'] += 1
                    else:
                        check('empty far zero residue', mass == 0)
                out.append(ls)
            low = newlow
        return self.put(j+1, t, U, P, low, out)


    def components(self, rec):
        _, _, r, d, _, _ = self.data[rec]
        return comps(len(r), lambda a, b: d[a][b][0] < INF)

    def extract(self, start, length, t):
        # Walk successive anchor lists, then forget the auxiliary ranks.
        frontier = {start}
        for j in range(1, length):
            more = set()
            for u in frontier:
                for child, _, _ in set().union(*self.data[u][5]):
                    if any(z[0] <= cutoff(t) for z in self.data[child][3][-1][:-1]):
                        more.add(child)
            frontier = more
        result = set()
        for r in frontier:
            while self.data[r][1] > t:
                r = self.data[r][4]
            for order in permutations(range(length)):
                result.add(self.project(r, order))
        return result

    def correct(self, keys, count):
        # count(I, record) takes its position restrictions from I.
        weights = {k: math.prod(count(I, r) for I, r in k) for k in keys}
        for key in sorted(keys, key=len):
            w = weights[key]
            check("nonnegative", w >= 0)
            if not w:
                continue
            for pieces in product(*(tuple(partitions(I)) for I, _ in key)):
                pi = tuple(sorted(sum(pieces, ())))
                if len(pi) > len(key):
                    fine = tuple((I, self.project(keys[key], I)) for I in pi)
                    if fine in keys:
                        weights[fine] -= w
                        checks["proper subtraction"] += 1
        return weights

    def tables(self, t, p):
        assert t+p-1 <= self.h
        for m in range(1, p+1):
            self.totals[0, t, m] = Counter(self.base(t, (v,)*m) for v in self.V)
        for i in range(1, self.s+1):
            j = i-1
            a = [self.unary[j, t+p-1, v] for v in self.V]
            local = propagate(self.n, self.A[i], a, p*cutoff(t))
            extracted = {(start, m): self.extract(start, m, t) for start in set(a) for m in range(1, p+1)}
            for m in range(1, p+1):
                keys = {}
                for vertex, ls in enumerate(local):
                    here = self.local[i, t, m, vertex] = set()
                    avail = {r: set().union(*(extracted[b, r] for b in ls)) for r in range(1, m+1)}
                    for pi in partitions(tuple(range(m))):
                        for blocks in product(*(avail[len(I)] for I in pi)):
                            key = tuple(zip(pi, blocks))
                            if key in keys:
                                here.add(key)
                                continue
                            P = self.product_key(key)
                            D = self.advance(P)[1]
                            if len(comps(m, lambda x, y: D[x][y][0] < INF)) == 1:
                                keys[key] = P
                                here.add(key)
                self.retained[i, t, m] = keys
                assert all(self.totals[j, t, len(I)][r] > 0 for key in keys for I, r in key)
                potentials = self.correct(keys, lambda I, r: self.totals[j, t, len(I)][r])
                answer = Counter()
                for key, w in potentials.items():
                    if w == 0:
                        checks["ghost removed"] += 1
                        continue
                    P = keys[key]
                    new = self.lift(P)
                    self.access[i, t, key] = (P, new)
                    answer[new] += w
                self.totals[i, t, m] = answer
                brute, oldkeys = Counter(), Counter()
                for x in product(self.V, repeat=m):
                    if len(comps(m, lambda u, v: self.d[i][x[u]][x[v]] <= cutoff(t))) > 1:
                        continue
                    rec = self.direct(i, t, x)
                    brute[rec] += 1
                    prev = self.direct(j, t, x)
                    oldkeys[tuple((I, self.project(prev, I)) for I in self.components(prev))] += 1
                    check("prefix lookup", self.read(i, t, x) == (prev, rec))
                check("signed counts", brute == answer and dict(oldkeys) == {k: v for k, v in potentials.items() if v})
                if i == self.s:
                    assert sum(answer.values()) == self.n**m

    def weighted(self, t, allowed, interval=None):
        """All inherited subsets. Use the local key list whenever there is a pin."""
        result = {}
        for i in range(self.s+1):
            for S in subsets(range(len(allowed))):
                if not S:
                    continue
                m = len(S)
                pin = next((next(iter(allowed[k])) for k in S if len(allowed[k]) == 1), None)
                answer = Counter()
                if not i:
                    for x in self.V if pin is None else (pin,):
                        if all(x in allowed[k] for k in S):
                            answer[self.base(t, (x,)*m)] += 1
                else:
                    keys = self.retained[i, t, m]
                    if pin is not None:
                        keys = {k: keys[k] for k in self.local[i, t, m, pin]}
                    weights = self.correct(keys, lambda I, r:
                                           result[i-1, tuple(S[l] for l in I)][r])
                    for key, w in weights.items():
                        if w:
                            answer[self.access[i, t, key][1]] += w
                expected = Counter(self.direct(i, t, x) for x in product(*(allowed[k] for k in S))
                                   if len(comps(m, lambda a, b: self.d[i][x[a]][x[b]] <= cutoff(t))) == 1)
                check("weighted components", answer == expected)
                if pin is not None:
                    checks["local pin"] += 1
                elif interval is not None and interval[0] in S:
                    pos, lo, hi, index = interval
                    counts = Counter()
                    for r in self.totals[i, t, m]:
                        vertices, sums = index.get((i, m, S.index(pos), r), ([], [0]))
                        count = sums[bisect_right(vertices, hi)] - sums[bisect_left(vertices, lo)]
                        if count:
                            counts[r] = count
                    check("interval factor", counts == answer)
                    answer = counts
                result[i, S] = answer
        return result

    def read(self, i, t, x):
        if not i:
            return None, self.base(t, x)
        pi = comps(len(x), lambda u, v: self.pair(i-1, x[u], x[v]) <= cutoff(t))
        key = tuple((I, self.read(i-1, t, tuple(x[k] for k in I))[1]) for I in pi)
        return self.access[i, t, key]

    def options(self, P):
        j, t, root, _, lower, _ = self.data[P]
        near, far, _ = self.candidates(P)
        table = defaultdict(list)
        for u, tag in near:
            k = next(v for v, c in enumerate(self.data[u][3][-1][:-1]) if c[0] <= cutoff(t-1))
            table[self.lift(u), tag[1:]].append(("near", u, tag, k))
        for (beta, mu), indices in far.items():
            u = self.combine(lower, beta)
            for label in indices:
                table[self.lift(u), mu].append(("far", u, (label,)+mu, beta))
        size = sum(len(row) for row in table.values())
        check("option bound", size <= sum(map(len, self.data[P][5])) + (self.M+1)*len(self.candidates(P)[2]))
        return table

    def listing(self, i, t, x, T, mu):
        # The calls to direct and brute checks are instrumentation only.
        assert x and t >= 1 and len(x)+t <= self.M
        wanted = {z for z in self.V if self.direct(i, t-1, x+(z,)) == T and self.tag[i, t, z] == mu}
        check("valid call", len(self.components(self.direct(i, t, x))) == 1 and
              all(min(self.d[i][w][z] for w in x) <= radius(t) for z in wanted))
        if i == 0:
            z = x[0]
            match = self.base(t-1, x+(z,)) == T and self.tag[0, t, z] == mu
            emitted = [z] if match else []
            check("base iterator bijection", set(emitted) == wanted)
            return emitted
        j, d = i-1, cutoff(t-1)
        P = self.read(i, t, x)[0]
        emitted = []
        for mode, u, nu, dest in self.options(P).get((T, mu), ()):
            k = None
            if mode == "near":
                k = dest
                checks["near recursion"] += 1
            else:
                groups, pieces = self.pieces[j, t, dest, mu]
                if nu[0] == 0:
                    block = []
                    for grp in groups:
                        good = [z for z in grp if all(self.pair(j, v, z) > d for v in x)]
                        check("productive group", bool(good))
                        block.extend(good)
                else:
                    center, row = pieces[nu[0]]
                    k = next((v for v in range(len(x)) if self.pair(j, x[v], center) <= 3*d), None)
                    if k is None:
                        block = list(row)
                        checks["direct piece"] += 1
                    else:
                        checks["piece recursion"] += 1
            if k is not None:
                I = next(C for C in self.components(P) if k in C)
                if len(I) < len(x):
                    checks["dropped coordinate"] += 1
                projected = self.project(u, I+(len(x),))
                block = self.listing(j, t, tuple(x[v] for v in I), projected, nu)
                check("projected request", set(block) == {z for z in self.V
                      if self.direct(j, t-1, x+(z,)) == u and self.tag[j, t, z] == nu})
            check("nonempty option", bool(block))
            emitted.extend(block)
        check("iterator bijection", len(emitted) == len(wanted) and set(emitted) == wanted)
        return emitted

    def formula(self, code, phi):
        mode, *args = phi
        _, rank, root, D, _, ext = self.data[code]
        if mode == 'edge':
            return bool(D[args[0]][args[1]][2])
        if mode == 'eq':
            return D[args[0]][args[1]][0] == 0
        if mode == 'mark':
            return bool(root[args[0]][1])
        if mode == 'not':
            return not self.formula(code, args[0])
        if mode == 'and':
            return all(self.formula(code, a) for a in args)
        assert rank > 0
        if mode == 'mod':
            m, r, body = args
            assert m > 0 and self.mod % m == 0
            return sum(w for child, _, w in ext[0] if self.formula(child, body)) % m == r % m
        assert mode == 'exists'
        return any(self.formula(child, args[0]) for child, _, _ in ext[0])

    def query(self, q, p, phi):
        check("query parameters", q == formula_rank(phi) and self.M == p+q
              and self.mod == period(query_moduli(phi)))
        def brute(x, f):
            k, *a = f
            if k == 'edge':
                return self.g[x[a[0]]][x[a[1]]]
            if k == 'eq':
                return x[a[0]] == x[a[1]]
            if k == 'mark':
                return self.marks[x[a[0]]]
            if k == 'not':
                return not brute(x, a[0])
            if k == 'and':
                return all(brute(x, e) for e in a)
            if k == 'mod':
                m, r, body = a
                return sum(bool(brute(x+(z,), body)) for z in self.V) % m == r % m
            assert k == 'exists'
            return any(brute(x+(z,), a[0]) for z in self.V)

        def viable(u, left):
            if not left:
                return self.formula(u, phi)
            return any(viable(child, left-1) for child, _, _ in self.data[u][5][0])

        def visit(x, code):
            if len(x) == p:
                yield x
                return
            for c, tag, _ in self.data[code][5][0]:
                assert tag == ()
                if viable(c, p-len(x)-1):
                    extensions = self.listing(self.s, q+p-len(x), x, c, ())
                    check("viable child inhabited", bool(extensions))
                    for z in extensions:
                        yield from visit(x+(z,), c)

        total = sum(w for u, w in self.totals[self.s, q, p].items() if self.formula(u, phi))
        out = []
        for v in self.V:
            c = self.unary[self.s, q+p-1, v]
            if viable(c, p-1):
                out.extend(visit((v,), c))
        correct = {x for x in product(self.V, repeat=p) if brute(x, phi)}
        name = "modular query" if "'mod'" in repr(phi) else "FO query"
        check(name, total == len(out) == len(correct) and set(out) == correct)
        for x in product(self.V, repeat=p):
            result = self.formula(self.direct(self.s, q, x), phi)
            check("assignment truth", result == (x in correct))
        return total


def test_structured():
    star = matrix(3, 3)
    check("star degrees", sum(map(sum, star)) == 4 and sum(sum(row) % 2 == 0 for row in star) == 1)
    # Limits on the proposed hardness gadgets, and a direct nested modular test.
    for n in range(1, 8):
        word = range(2*n)
        half = [[int(i % 2 != j % 2 and ((i < j) == (i % 2 == 0)))
                 for j in word] for i in word]
        for i, j in product(range(n), repeat=2):
            check('half graph order', half[2*i][2*j+1] == (i <= j))
            check('half graph parity', sum(half[2*i][v]*half[2*j][v] for v in word)
                  == n-max(i, j))
        # P_i = [i,i]. Prefix intervals give the point order. Edge intervals
        # [i,j] can be marked independently. Endpoints recover the intended pair.
        points = [(i, i) for i in range(n)]
        pref = [(0, i) for i in range(n)]
        cells = list(combinations(range(n), 2))
        def meet(a, b):
            return max(a[0], b[0]) <= min(a[1], b[1])
        order = {(i, j) for i, j in product(range(n), repeat=2)
                 if all(not meet(points[j], a) or meet(points[i], a) for a in pref)}
        check('interval order', order == {(i,j) for i in range(n) for j in range(i,n)})
        for cell in cells:
            inc = [i for i, p in enumerate(points) if meet(p, cell)]
            ends = [(i, j) for i, j in product(inc, repeat=2)
                    if all((i,k) in order and (k,j) in order for k in inc)]
            check('interval coding', ends == [cell])
        # Twin pairs sharing a neighborhood in a complete multipartite graph.
        multi = [[int(i//2 != j//2) for j in word] for i in word]
        unit = [[int(0 < abs(i-j) <= 2) for j in word] for i in word]
        ordergraph = [[int(i < j) for j in word] for i in word]
        flip = [[int(i != j and (half[i][j] ^ ((i//2+j//2)%2))) for j in word] for i in word]
        for graph in (half, multi, unit, ordergraph, flip):
            # Directed order is only a separate test of the arithmetic.
            for x, y in product(word, repeat=2):
                for m in (1, 2, 4, 6):
                    r = (x+y) % m
                    direct = sum((sum(bool((graph[z][w] or graph[x][w]) and w != y)
                                      for w in word) % m == r) != bool(graph[z][y]) for z in word)
                    sets = [{w for w in word if graph[i][w] and w != y} for i in word]
                    split = 0
                    for z in word:
                        k = len(sets[z])+len(sets[x])-len(sets[z] & sets[x])
                        split += bool(k % m == r) ^ bool(graph[z][y])
                    check('structured nesting', direct % 3 == split % 3 and direct == split)


def test_transfer():
    count = 0
    for n in (2, 3, 4):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            basic = (n == 4 and mask not in {0, 19, 41, 54, 63})
            marks = tuple(int(x == 1) for x in range(n))
            E = Engine(g, [range(n), [0], []], 1, marks)
            E.tables(0, 2)
            E.tables(1, 1)
            E.query(0, 2, ('eq', 0, 0))
            E.query(0, 2, ('edge', 0, 1))
            E.query(0, 2, ('and', ('eq', 0, 1), ('not', ('mark', 0))))
            if not basic:
                E.clear()
                E = Engine(g, [range(n), [0], []], 2, marks)
                E.tables(0, 3)
                E.tables(1, 2)
                E.tables(2, 1)
                E.query(0, 3, ('not', ('eq', 0, 2)))
                E.query(0, 3, ('and', ('edge', 0, 1), ('edge', 1, 2), ('not', ('edge', 0, 2))))
                E.query(1, 2, ('exists', ('and', ('edge', 0, 2), ('edge', 2, 1))))
                E.query(1, 2, ('not', ('exists', ('and', ('mark', 2), ('edge', 2, 1)))))
                E.query(2, 1, ('not', ('exists', ('not', ('exists', ('and', ('edge', 1, 2), ('mark', 2)))))))
            E.clear()
            count += 1
    check("exhaustive graphs", count == 74)
    for n, g in [(4, matrix(4, 41)), (5, matrix(5, 0)), (6, matrix(6, 0)),
                 (6, [[int((i < 3 <= j and i <= j-3) or (j < 3 <= i and j <= i-3))
                       for j in range(6)] for i in range(6)])]:
        E = Engine(g, None, 1)
        E.tables(0, 2)
        E.tables(1, 1)
        E.query(0, 2, ('eq', 1, 1))
        E.query(0, 2, ('and', ('not', ('eq', 0, 1)), ('not', ('edge', 0, 1))))
        E.clear()
    # Query a genuine child key for another marked prefix. It has no
    # witnesses here, so the radius condition holds at every stage.
    E = Engine(matrix(3, 1), [range(3), [0], []], 2, marks=(0, 1, 0), modulus=1)
    E.tables(1, 1)
    for i in range(E.s+1):
        other = E.direct(i, 0, (1, 1))
        check("empty index", E.listing(i, 1, (0,), other, E.tag[i, 1, 1]) == [])
        same = E.direct(i, 0, (0, 0))
        check("diagonal index", E.listing(i, 1, (0,), same, E.tag[i, 1, 0]) == [0])
    E.clear()
    # A finite cutoff can be arbitrarily large. A missing path stays infinite.
    far_limit = cutoff(20)
    unreachable = dist(matrix(2, 0))[0][1]
    check("unbounded cutoff", unreachable > far_limit and clip(far_limit, far_limit) == far_limit
          and math.isinf(clip(unreachable, far_limit)))
    # An old suffix longer than the rank-zero pair cutoff. Two shortcuts are essential.
    n = 31
    g = [[int(abs(i-j) == 1 and min(i, j) not in (3, 7)) for j in range(n)] for i in range(n)]
    E = Engine(g, "two gaps", 1, modulus=6)
    assert E.maps[1][12][8] == 4 and E.d[1][0][12] == INF
    assert E.jump(1, E.maps[1][0], E.maps[1][12]) == 12
    assert E.jump(1, E.maps[1][0], E.maps[1][13]) == 13
    truncated = tuple(clip(d, cutoff(0)) for d in E.maps[1][12])
    assert E.jump(1, E.maps[1][0], truncated) == INF
    record = E.data[E.unary[2, 1, 0]]
    check("long suffix", {E.data[u][2][-1][0] for u, _, _ in record[5][0]} == set(range(13)))
    # Singleton colors identify the last vertex. Inspect the table itself,
    # without calling the iterator on an index outside its promise.
    in_range = 0
    for x in E.V:
        prefix = E.direct(1, 1, (x,))
        ball = {z for z in E.V if abs(z-x) <= radius(1)}
        expected = {(E.unary[1, 0, z], E.tag[2, 1, z]) for z in ball}
        in_range += len(expected)
        check("candidate radius", E.candidates(prefix)[2] == expected)
        indices = {(E.direct(2, 0, (x, z)), E.tag[2, 1, z]) for z in ball}
        options = E.options(prefix)
        check("option radius", set(options) == indices and
              all(len(row) == 1 for row in options.values()))
    check("ordered ball pairs", in_range == n*(2*12+1)-12*13 == 619)
    E.clear()
    # Connected tuples, including two repeated positions, at positive quantifier rank.
    E = Engine(matrix(3, 5), [range(3), (0, 1), (0,), ()], 3, (1, 0, 1))
    E.tables(1, 3)
    E.tables(2, 2)
    E.tables(3, 1)
    E.query(1, 3, ('exists', ('and', ('not', ('eq', 0, 3)), ('edge', 3, 2), ('mark', 3))))
    E.query(1, 3, ('exists', ('and', ('eq', 0, 3), ('not', ('eq', 0, 3)))))
    E.clear()
    for name in ("ghost removed", "proper subtraction", "piece recursion", "productive group",
                 "direct piece", "near recursion", "dropped coordinate", "far lifts"):
        assert checks[name] > 0, name


def closure(g, A, C, r):
    V = tuple(range(len(g)))
    d = dist(g)
    B = tuple(x for x in V if any(d[x][z] <= r for z in C))
    assert not set(A).intersection(B)
    Xs = group(A, lambda x: tuple(g[x][y] for y in B))
    Ys = group(B, lambda y: tuple(g[x][y] for x in A))
    check("opposite traces", len(Xs) <= 2**len(Ys))
    tests = {c[0] for c in Xs+Ys}
    for X in Xs:
        for Y in Xs+(tuple(y for y in V if y not in B),):
            covering = [S for S in subsets(Y) if all(any(g[x][y] for y in S) for x in X)]
            covering += [S for S in subsets(X) if all(any(not g[x][y] for x in S) for y in Y)]
            tests.update(min(covering, key=len))
    P = owners(part(g, tests))
    check("atomic parts", len(set(P.values())) <= 3**len(tests))
    for X in Xs:
        for Y in Xs+(tuple(y for y in V if y not in B),):
            left = [v for v in V if P[v] in {P[x] for x in X} and all(not g[v][y] for y in Y)]
            right = [v for v in V if P[v] in {P[y] for y in Y} and all(g[v][x] for x in X)]
            check("prohibition", not (left and right))
    flip = {tuple(sorted((P[x], P[y]))) for x in A for y in B if g[x][y]}
    F = [[int(u != v and (g[u][v] ^ (tuple(sorted((P[u], P[v]))) in flip))) for v in V] for u in V]
    e = dist(F)
    check("separating flip", all(e[x][y] > r+1 for x in C for y in A))
    check("old ball", all(x in B or all(e[x][v] > r for v in C) for x in V))
    check("earlier layers", all(min(d[x][v] for v in C) >= r or
                min(d[x][v] for v in C) == min(e[x][v] for v in C) for x in V))


def test_closure():
    for n in (2, 3, 4):
        V = tuple(range(n))
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            D = dist(g)
            for A in subsets(V):
                for C in subsets(tuple(x for x in V if x not in A)):
                    if not A or not C:
                        continue
                    for r in range(3):
                        if all(D[x][y] > r for x in A for y in C):
                            closure(g, A, C, r)
            for rows in subsets(V):
                if not rows:
                    continue
                # Check the maximum array extension argument for radius one.
                for a, b in permutations(V, 2):
                    cells = [(y, z) for y in V for z in V if g[a][y] and not g[b][y] and g[b][z]]
                    choices = [(u, y, z) for u in rows for y, z in cells if D[u][y] <= 1 and D[u][z] <= 1]

                    @lru_cache(None)
                    def longest(old):
                        extra = [(u, y, z) for u, y, z in choices if all(D[u][w] > 1 for w in old)]
                        return max([old] + [longest(old+(y, z)) for u, y, z in extra], key=len)

                    chosen = longest(())
                    check("grid rows", not any(all(D[u][w] > 1 for w in chosen) for u, _, _ in choices))
                    longest.cache_clear()
    for a, b in product((False, True), repeat=2):
        for m in range(2, 10):
            for earlier in (a, b):
                bit = lambda i, j: i == j or (earlier and i < j)
                check("cleaned lines", all((bit(i, j) and (not earlier or not bit(i+1, j))) ==
                                            (i == j) for i in range(m-1) for j in range(m-1)))
    for s, t in product(range(4), range(1, 6)):
        types = list(product(range(3), repeat=s))
        bins = list(product((0, 1), types, types))
        h = 2*t*9**s
        check("grid thinning", len(bins)*t == h and (2**h+1) >> h == 1)
    for k in range(1, 6):
        # Sample inequality used in the VC argument at an explicit cutoff.
        m = 512*k*k
        check("sampling", 4*m < m*m and 2*(2*m+1)**k < 2**(m//4))


def test_groups():
    # Long paths test the exact 2d, 3d, 5d, 6d boundaries and visibility.
    d = cutoff(0)
    check("piece example", (2*d, 3*d, 5*d, cutoff(1)) == (4, 6, 10, 24))
    for n in (5, 18, 32):
        for d in (1, 2, 3):
            V = list(range(n))
            for _ in range(80):
                rng.shuffle(V)
                prefix = V[:rng.randint(1, 4)]
                c = rng.choice(V)
                piece = [v for v in V if abs(v-c) <= 2*d and rng.randrange(2)] or [c]
                visible = [v for v in piece if any(abs(x-v) <= 6*d for x in prefix)]
                far = lambda y: all(abs(y-x) > d for x in prefix)
                check("far criterion", (not visible or any(map(far, visible))) == any(map(far, piece)))
                for x in prefix:
                    if abs(c-x) <= 3*d:
                        check("piece bound", all(abs(x-v) <= 5*d for v in piece))
                        check("omission", all(abs(v-w) > d for v in piece for w in prefix if abs(w-x)>12*d))
    for d in (1, 2):
        V = range(13)
        for group_ in combinations(V, 3):
            if min(y-x for x, y in combinations(group_, 2)) > 2*d:
                check("scatter", all(any(all(abs(x-v)>d for x in args) for v in group_)
                                     for args in product(V, repeat=2)))


def test_hardness():
    # Guarding the free variables and interpreting edges through private witnesses.
    for n in range(5):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            old = tuple(range(n))
            cells = [(u, v) for u, v in pairs(n) if g[u][v]]
            domain = tuple(range(n+len(cells)))
            for k in range(1, 4):
                direct = sum(all(g[u][v] for u, v in combinations(S, 2)) for S in combinations(old, k))
                code = sum(all(x < n for x in assignment) and
                    all(x != y and any(x in E and y in E for E in cells)
                        for x, y in combinations(assignment, 2))
                    for assignment in product(domain, repeat=k))
                check("guarded count", code == factorial(k)*direct)
    for r in range(1, 5):
        m = 5
        for mode in ("star", "clique", "half"):
            layers = [[(0, x, -1) for x in range(m)]] + [
                [(l, x, y) for x, y in product(range(m), repeat=2)] for l in range(1, r+1)
            ] + [[(r+1, -1, y) for y in range(m)]]

            def edge(u, v):
                (a, x, y), (b, i, j) = sorted((u, v))
                if a == b:
                    return mode == "clique" and u != v and ((a == 1 and x == i) or (a == r and y == j))
                if b != a+1:
                    return False
                if a == 0:
                    return x == i or (mode == "half" and x <= i)
                if b == r+1:
                    return y == j or (mode == "half" and j <= y)
                return (x, y) == (i, j)

            for X in layers:
                check("within flip", any(all(not edge(u, v) for u, v in combinations(U, 2))
                                         for U in combinations(X, 3)))
            for X, Y in combinations(layers, 2):
                check("cross flip", any(all(not edge(u, v) for u in U for v in V)
                                        for U in combinations(X, 2) for V in combinations(Y, 2)))
            cycle = [layers[0][0]] + [L[0] for L in layers[1:-1]] + [layers[-1][0]]
            cycle += [L[m] for L in reversed(layers[1:-1])] + [layers[0][1]]
            cycle += [L[m+1] for L in layers[1:-1]] + [layers[-1][1]]
            cycle += [L[1] for L in reversed(layers[1:-1])]
            check("crossing cycle", len(set(cycle)) == 4*(r+1) and
                  all(edge(u, v) for u, v in zip(cycle, cycle[1:]+cycle[:1])))


def radix_bits(N, tau):
    return max(1, ((N**tau.numerator).bit_length()-1)//tau.denominator)


def floor_power(N, exponent):
    a, b = exponent.numerator, exponent.denominator
    target = N**a
    lo, hi = 0, target+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**b <= target:
            lo = mid
        else:
            hi = mid
    assert lo**b <= target < (lo+1)**b
    return lo


def test_budget():
    for b in (2, 3, 7, 12):
        B, threshold = 32*b**3, 8*b*b
        check("shrink coefficient", Fraction(2*b+2*b*b, B) + Fraction(b, threshold) <= Fraction(1, 4*b))
        for n in (8*b*b, 8*b*b+1, 32*b*b):
            check("shrink", Fraction(4*b+n, 4*b-1) <= Fraction(n, b))
    for M in range(1, 8):
        h = M-1
        Rmax = 4*(M+1)*cutoff(h)
        H = 3*Rmax+1
        for N in (4, H-1, H, H+1):
            cap = N+1
            r = 1
            for _ in range(h):
                r = min(cap, 6*min(cap, 2*r))
            large = min(cap, 4*(M+1)*min(cap, 2*r))
            check("saturated H", min(cap, 3*large+1) == min(cap, H))
        for t in range(h+1):
            p_t = min(M, M-t)
            check("local budget", t+p_t-1 <= h and (2*p_t-1)*cutoff(t) <= Rmax//2
                  and p_t*cutoff(t) <= Rmax//4 and (h+1)*cutoff(h) <= Rmax//2)
            if t:
                d = cutoff(t-1)
                check("radius slack", 5*d <= radius(t) == 6*d and
                      cutoff(t)-radius(t) >= d and 3*d <= cutoff(t) == 12*d <= cutoff(h))
                check("reduced radius", 5*d == d+4*d == 3*d+2*d and 10*d-5*d >= d)
    for eps in (Fraction(1, 32), Fraction(1, 4), Fraction(1), Fraction(3)):
        tau = min(Fraction(1, 8), eps/4)
        check("index exponents", 0 < tau < min(Fraction(1, 4), eps/3) and 2*tau < eps)
    for tau in (Fraction(1, 4), Fraction(1, 8), Fraction(2, 11)):
        for c, e in product(range(1, 12), repeat=2):
            ell = int(4*c*e/tau)+1
            eta = tau/(4*(e+1))
            delta = e*(Fraction(c, ell)+eta)
            check("budget arithmetic", Fraction(c*e, ell) < tau/4 and delta < tau/2 and
                  1+tau+delta+tau/4 < 1+2*tau <= Fraction(3, 2))
        for N in (4, 17, 129, 1025, 2**24-1, 2**24, 2**24+1):
            D = 1 << radix_bits(N, tau)
            cutoff_list = floor_power(N, tau)
            B = floor_power(N, 1+2*tau)
            check("radix and meter", D == 1 << max(1, cutoff_list.bit_length()-1)
                  and N*cutoff_list**2 <= B <= N*N)
    for N in range(4, 128):
        for ell in range(1, N.bit_length()):
            b = max(2, floor_power(N-1, Fraction(1, ell))+1)
            check("chain length", (b-1)**ell < N <= b**ell and N-2 < b**ell)


def test_tabulation():
    from operator import and_, or_, xor
    for w in range(1, 8):
        D = 2**w
        half = [a for a in range(D//2) for _ in (0, 1)]
        bit = [i for _ in range(D//2) for i in (0, 1)]
        for op in (and_, or_, xor):
            table = [[None]*D for _ in range(D)]
            table[0][0] = 0
            for x, y in product(range(D), repeat=2):
                if x or y:
                    prev = table[half[x]][half[y]]
                    table[x][y] = prev+prev+op(bit[x], bit[y])
                check("plane table", table[x][y] == op(x, y))
        for x in range(D):
            digits, val = [], x
            for _ in range(w):
                digits.append(bit[val])
                val = half[val]
            check("bit table", digits == [(x >> i) & 1 for i in range(w)])


def shrink_once(g, A, H, b):
    """The chain abandons its trial if this one attempt returns None."""
    n = len(g)
    assert 2 <= b <= n+2 and A
    if len(A) < 8*b**2:
        return set() if len(part(g, A)) <= 8*b**3 else None
    obj = Sample(n, 32*b**3)
    sample = set()
    anchors = {0}
    added = set()
    S = {0}
    feed = set()
    while len(S)*b <= len(A):
        R = levels(g, A|S, H)[-1]
        reps = {min(u) for u in R}
        assert feed <= reps
        for c in sorted(reps-feed):
            feed.add(c)
            if obj.push(tuple(g[c])):
                sample.add(c)
                for block in obj.blocks:
                    if anchors.isdisjoint(block):
                        anchors.add(block[0])
                assert len(anchors) == len(obj.blocks)
        if not (sample | anchors) <= S:
            S.update(sample | anchors)
            continue
        mixed = [v for v in range(n) if sum(len({g[v][x] for x in U}) == 2 for U in R) > 8*b**2]
        if not mixed:
            Q = part(g, S)
            pi = owners(Q)
            # Determine the directed discrepancies by actual row scans.
            s = [next(iter(anchors.intersection(next(set(k) for k in obj.blocks if C[0] in k))))
                 for C in Q]
            mismatch = max(sum(any(g[v][y] != g[s[pi[v]]][y] for y in X) for X in R)
                           for v in range(n))
            Y = [[min(U) for U in R if min(U) in C] for C in Q]
            majority = [[int(2*sum(g[x][y] for x in U for y in V) > len(U)*len(V))
                         for V in Y] for U in Y]
            F = [[int(x != y and g[x][y] != majority[pi[x]][pi[y]]) for y in range(n)] for x in range(n)]
            actual = max(sum(any(F[v][x] for x in U) for U in R) for v in range(n))
            check("landmark mismatch", actual <= 3*mismatch)
            D = dist(F)
            check("damper", all(sum(any(D[x][y] <= H for y in U) for U in part(g, A)) <=
                           (1+3*mismatch)**H for x in range(n)))
            checks["mixed additions"] += len(added)
            return S
        u = mixed[0]
        assert u not in S
        check("mix progress", len(levels(g, A|S|{u}, H)[-1])-len(R) > 8*b**2)
        added.add(u)
        S.add(u)
    return None


def shrink_standalone(g, A, H, b):
    while True:
        S = shrink_once(g, A, H, b)
        if S is not None:
            return S
        assert b < len(g)
        b = min(2*b, len(g)+2)


def test_chains():
    for n in (20, 36, 54):
        for mode in range(3):
            g = [[0]*n for _ in range(n)]
            for u, v in pairs(n):
                if mode == 0:
                    bit = rng.randrange(2)
                elif mode == 1:
                    bit = int(u < n//2 <= v and u <= v-n//2)
                else:
                    bit = int(v == u+1)
                g[u][v] = g[v][u] = bit
            seq = [set(range(n))]
            while seq[-1]:
                S = shrink_once(g, seq[-1], 2, 2)
                assert S is not None
                check("halving", len(S)*2 <= len(seq[-1]))
                seq.append(S)
            Q = [lift_partition(g, part(g, set().union(*seq[i:])))[0] for i in range(len(seq))]
            for finer, coarser in zip(Q, Q[1:]):
                idx = owners(coarser)
                check("nested colors", all(len({idx[v] for v in block}) == 1 for block in finer))
    # Force a mixed row to split many cells with the literal thresholds.
    for m in (32, 33):
        n = 3*m+1
        g = matrix(n, 0)
        for v in range(m):
            for w in (m+v, 2*m+v):
                g[v][w] = g[w][v] = 1
            g[3*m][m+v] = g[m+v][3*m] = 1
        S = shrink_once(g, set(range(m)), 1, 2)
        check("mixed pivot", S is not None and (3*m in S) == (m > 32) and 2*len(S) <= m)
    # More than 8b^3 cells in the small branch with b=2.
    g = matrix(71, 0)
    for v in range(64):
        for j in range(6):
            g[7+v][j] = g[j][7+v] = (v >> j) & 1
    A = set(range(7))
    check("trial rejection", shrink_once(g, A, 2, 2) is None)
    check("standalone shrink", shrink_standalone(g, A, 2, 2) == set())
    assert checks["mixed additions"] > 0
    for n in (4, 17, 23, 129, 1025):
        shift = radix_bits(n, Fraction(1, 4))
        bits = max(1, (n*n).bit_length())
        chunk = 1 << shift
        keys = {(rng.randrange(n*n), rng.randrange(n*n)): j for j in range(80)}
        tree = [None]*chunk

        def digits(k):
            return [(x >> r) % chunk for x in k for r in range(0, bits, shift)]

        for key, idx in keys.items():
            v = tree
            ds = digits(key)
            for d in ds[:-1]:
                if v[d] is None:
                    v[d] = [None]*chunk
                v = v[d]
            v[ds[-1]] = idx
        for key in list(keys)+[(i, 0) for i in range(n)]:
            v = tree
            for d in digits(key):
                if v is None:
                    break
                v = v[d]
            check("trie key", keys.get(key) == v and len(digits(key)) <= 32)


def test_modular():
    # Each period is the least common multiple for that query.
    union = ('not', ('and', ('not', ('edge', 0, 3)), ('not', ('edge', 2, 3))))
    body = ('and', union, ('not', ('eq', 3, 1)))
    inner = ('mod', 4, 1, body)
    adjacency = ('edge', 1, 2)
    # exclusive or of the inner test with y ~ z
    xor = ('and', ('not', ('and', inner, adjacency)),
           ('not', ('and', ('not', inner), ('not', adjacency))))
    common = ('and', ('edge', 0, 2), ('edge', 1, 2))

    def mixed(g, cuts, marks=None):
        for m in (1, 2, 3, 4, 6):
            E = Engine(g, cuts, 2, marks, modulus=m)
            E.tables(1, 2)
            E.tables(2, 1)
            for r in range(m):
                E.query(1, 2, ('mod', m, r, common))
            E.clear()
        for phi in (('not', ('exists', ('and', inner, ('not', adjacency)))),
                    ('mod', 6, -5, ('exists', body)),
                    ('mod', 2, 1, ('mod', 2, 0, ('edge', 2, 3)))):
            E = Engine(g, cuts, 3, marks, modulus=period(query_moduli(phi)))
            E.tables(2, 2)
            E.tables(3, 1)
            E.query(2, 2, phi)
            E.clear()
        E = Engine(g, cuts, 3, marks, modulus=period((4, 3)))
        E.tables(2, 2)
        E.tables(3, 1)
        values = [E.query(2, 2, ('mod', 3, r, xor)) for r in range(3)]
        check('residue partition', sum(values) == E.n**2)
        E.query(2, 2, ('and', ('mod', 2, 0, inner), ('not', ('mod', 3, 1, adjacency))))
        # Map each concrete tuple to its record and check every intermediate
        # lift, including tuples outside the connected counting tables.
        for t, p in ((1, 3), (2, 2)):
            for x in product(E.V, repeat=p):
                for j in range(E.s):
                    old = E.direct(j, t, x)
                    check("arbitrary lift", E.lift(old) == E.direct(j+1, t, x))
                    I = (p-1, 0)
                    check("projection", E.project(old, I) == E.direct(j, t, tuple(x[a] for a in I)))
                    if all(E.d[j][x[0]][w] > cutoff(t) for w in x[1:]):
                        check("far product", E.combine(E.direct(j, t, x[:1]),
                              E.direct(j, t, x[1:])) == old)
        E.clear()
    # Test mixed quantifiers on nonempty labeled simple graphs up through order 3,
    # and vary the marked inputs and nontrivial chains on larger examples.
    for n in range(1, 4):
        for mask in range(1 << len(pairs(n))):
            mixed(matrix(n, mask), [range(n), [0], []], tuple(int(v == n-1) for v in range(n)))
    for n in (4, 6):
        half = [[int(min(i,j) < n//2 <= max(i,j) and min(i,j) <= max(i,j)-n//2)
                 for j in range(n)] for i in range(n)]
        graphs = (half, [[int(i//2 != j//2) for j in range(n)] for i in range(n)],
                  [[int(0 < abs(i-j) <= 2) for j in range(n)] for i in range(n)])
        for g in graphs:
            mixed(g, [range(n), [0, n-1], [0], []])
    for m, n in ((1, 4), (2, 6), (3, 7), (4, 5), (6, 7)):
        # All vertices have the same unary record just before the final
        # join, while the prefix may already be visible at several anchors.
        E = Engine(matrix(n, 0), None, 2)
        E.tables(1, 2)
        E.tables(2, 1)
        check("nonempty zero class", E.query(1, 2, ('exists', ('not', ('eq', 0, 2)))) == n*n)
        E.clear()
        E = Engine(matrix(n, 0), None, 2, modulus=m)
        E.tables(1, 2)
        E.tables(2, 1)
        for r in range(m):
            total = E.query(1, 2, ('mod', m, r, ('not', ('eq', 0, 2))))
            check("missing diagonal", total == (n*n if (n-1) % m == r else 0))
        E.query(2, 1, ('mod', m, 0, ('exists', ('not', ('eq', 2, 1)))))
        E.query(2, 1, ('exists', ('mod', m, 0, ('eq', 2, 1))))
        E.clear()
    # Three free names, a nested binder and their coincidences.
    E = Engine(matrix(4, 19), [range(4), [1], []], 4, marks=(0, 1, 0, 1), modulus=period((3, 2)))
    E.tables(2, 3)
    E.tables(3, 2)
    E.tables(4, 1)
    sub = ('and', ('not', ('eq', 4, 0)), ('edge', 1, 4), ('not', ('edge', 2, 4)),
           ('not', ('eq', 4, 3)))
    for r in range(3):
        E.query(2, 3, ('mod', 3, r, ('and', ('mark', 3), ('mod', 2, 0, sub))))
    E.clear()
    # Three binders with non-coprime and coprime moduli on one branch.
    E = Engine(matrix(3, 5), [range(3), [1], []], 4, modulus=period((4, 2, 3)))
    E.tables(3, 2)
    E.tables(4, 1)
    for r in range(4):
        E.query(3, 2, ('mod', 4, r, ('mod', 2, 1, ('mod', 3, 0, sub))))
    E.clear()
    for name in ('multiple blockers', 'preserved slice', 'overlap with shortcut',
                 'positive far zero residue', 'empty far zero residue', 'far product'):
        assert checks[name], name


def test_restrictions():
    # A fixed first endpoint has two or four choices despite equal modular records.
    bip = [[int((x < 2) != (y < 2)) for y in range(6)] for x in range(6)]
    collision = Engine(bip, [range(6), [0], []], 1, modulus=2)
    check("terminal collision", len({collision.unary[collision.s, 1, x] for x in range(6)}) == 1 and
          {sum(row) for row in bip} == {2, 4})
    collision.clear()
    for g, p, t in ((bip, 2, 0), (matrix(4, 19), 3, 1), (matrix(4, 0), 3, 1)):
        n = len(g)
        phi = ('edge', 0, 1) if not t else ('mod', 2, 0, ('and', ('edge', 0, p), ('edge', 2, p)))
        assert t == formula_rank(phi)
        E = Engine(g, [range(n), [0], []], p+t-1, modulus=period(query_moduli(phi)))
        E.tables(t, p)
        V, all_positions = frozenset(E.V), tuple(range(p))

        def accepts(x):
            if not t:
                return g[x[0]][x[1]]
            return sum(g[x[0]][z]*g[x[2]][z] for z in V) % 2 == 0

        # Build sparse one-pin prefix sums at each stage and for every inherited length.
        index, accepted = {}, {}
        for pos in all_positions:
            accepted[pos] = [0]
            for v in E.V:
                allowed = tuple({v} if k == pos else V for k in all_positions)
                by_subset = E.weighted(t, allowed)
                value = sum(w for r, w in by_subset[E.s, all_positions].items() if E.formula(r, phi))
                accepted[pos].append(accepted[pos][-1]+value)
                for (i, S), counts in by_subset.items():
                    if pos not in S or S != tuple(range(len(S))):
                        continue
                    for r, w in counts.items():
                        vertices, sums = index.setdefault((i, len(S), pos, r), ([], [0]))
                        vertices.append(v)
                        sums.append(sums[-1]+w)
        # Noninterval masks, a forbidden position, repeated pins, and pin-free intervals.
        E.weighted(t, tuple({z for z in V if (z+k) % 2} for k in all_positions))
        E.weighted(t, (frozenset(),)+(V,)*(p-1))
        for pos in all_positions:
            others = [k for k in all_positions if k != pos]
            for pins in subsets(others):
                for lo, hi in ((0, n-1), (1, n-2), (0, 0)):
                    allowed = tuple({0} if k in pins else set(range(lo, hi+1)) if k == pos else V
                                    for k in all_positions)
                    counts = E.weighted(t, allowed, (pos, lo, hi, index))[E.s, all_positions]
                    total = sum(w for r, w in counts.items() if E.formula(r, phi))
                    check("restricted answer", total == sum(accepts(x) for x in product(*allowed)))
                    if not pins:
                        check("accepting interval", total == accepted[pos][hi+1]-accepted[pos][lo])

        @lru_cache(None)
        def left_count(prefix, lo, hi):
            pos = len(prefix)
            if pos == 0:
                return accepted[pos][hi+1]-accepted[pos][lo]
            allowed = tuple({v} for v in prefix)+(set(range(lo, hi+1)),)+(V,)*(p-pos-1)
            counts = E.weighted(t, allowed, (pos, lo, hi, index))[E.s, all_positions]
            return sum(w for r, w in counts.items() if E.formula(r, phi))

        def select(rank):
            if not 1 <= rank <= accepted[0][-1]:
                return None
            prefix = ()
            while len(prefix) < p:
                lo, hi = 0, n-1
                while lo < hi:
                    mid = (lo+hi)//2
                    left = left_count(prefix, lo, mid)
                    if rank <= left:
                        hi = mid
                    else:
                        rank -= left
                        lo = mid+1
                prefix += (lo,)
            return prefix

        ordered = [x for x in product(E.V, repeat=p) if accepts(x)]
        check("rank bounds", select(0) is None and select(len(ordered)+1) is None)
        for rank, x in enumerate(ordered, 1):
            check("lexicographic rank", select(rank) == x)
        left_count.cache_clear()
        E.clear()


def test_constants():
    # Independent test of locality with a long tuple A of constants. Directly
    # compare full rank-2 types over A to the anchor records at a moving point.
    # Singleton far flags are set after filtering against the *entire* list A.
    for m in (1, 2, 6):
        for g in (matrix(9, 0), matrix(8, 1 + (1 << 13)),
                  [[int(i//3 == j//3 and i != j) for j in range(9)] for i in range(9)]):
            V = range(len(g))
            D = dist(g)
            for A in ((0,), tuple(range(4)), tuple(range(6))):
                labels = {}
                def atomic(x):
                    return tuple((a == b, g[a][b]) for a in x for b in x)
                def hist(xs):
                    return frozenset((code, k % m) for code, k in Counter(xs).items())
                @lru_cache(None)
                def full(x,t):
                    if t == 0:
                        return atomic(x)
                    return (full(x,t-1), hist(full(x+(w,),t-1) for w in V))
                @lru_cache(None)
                def local(x,t):
                    root = atomic(x), tuple(clip(D[a][b], cutoff(t)) for a in x for b in x)
                    if not t:
                        return root
                    return (root, local(x,t-1),
                            tuple(hist((local(x+(z,), t-1), labels[t,z])
                                       for z in V if D[y][z] <= radius(t)) for y in x))
                for t in (1, 2):
                    by_class = defaultdict(list)
                    d = cutoff(t-1)
                    for z in V:
                        labels[t,z] = -1
                        if all(D[z][a] > d for a in A):
                            by_class[local((z,), t-1)].append(z)
                    for members in by_class.values():
                        centers = []
                        for z in members:
                            if all(D[z][w] > 2*d for w in centers):
                                centers.append(z)
                        for z in members:
                            labels[t,z] = (0 if len(centers)>3 else
                                           next(i for i,c in enumerate(centers,1) if D[z][c] <= 2*d))
                types = {}
                for x in V:
                    if min(D[a][x] for a in A) <= cutoff(2):
                        continue
                    k = local((x,), 2)
                    f = full(A+(x,), 2)
                    if k in types:
                        check("constants collision", types[k] == f)
                    types[k] = f
                full.cache_clear()
                local.cache_clear()
    assert checks["constants collision"]


def test_slices():
    # A single unary class on a path. At the stuttering step a visible
    # unblocked z can contribute at one anchor and not at another. Then a
    # whole-class shortcut admits all candidates, including previously
    # invisible ones. No color name in stage 1 identifies z individually.
    small = [[int(abs(i-j) == 1) for j in range(6)] for i in range(6)]
    P = Engine(small, None, 2, modulus=2)
    assert (P.M, P.h, P.cap) == (3, 2, 288)
    assert len({P.unary[1, 0, z] for z in P.V}) == 1
    left, right = [{z for z in P.V if P.d[1][x][z] <= 2} for x in (0, 1)]
    parts = left, right-left, set(P.V)-(left | right)
    check("path example", (len(left), len(right)) == (3, 4) and
          parts == ({0, 1, 2}, {3}, {4, 5}) and
          [(int(bool(C)), len(C) % P.mod) for C in parts] == [(1, 1), (1, 1), (1, 0)])
    key = P.direct(1, 1, (0, 1))
    assert P.candidates(key)[1]
    lifted = P.lift(key)
    merged = P.direct(2, 0, (0, 1, 3))
    check("path example", lifted == P.direct(2, 1, (0, 1)) and
          {z for z in P.V if P.direct(2, 0, (0, 1, z)) == merged} == {3, 4, 5} and
          all((merged, (), 1) in row for row in P.data[lifted][5]))
    P.clear()
    n = 31
    g = [[int(abs(i-j) == 1) for j in range(n)] for i in range(n)]
    for period in (1, 2, 6):
        E = Engine(g, "same path", 4, modulus=period, through=1)
        check("one anchor only", 2 < E.d[1][0][10] <= 12 < E.d[1][30][10])
        for args in [(0, 0), (0, 30), (0, 2, 30), (0, 1, 7, 10), (14, 14, 14), (1, 10, 29)]:
            for i in (1, 2, 3):
                r = E.direct(i, 1, args)
                check('long path transfer', E.lift(E.direct(i-1, 1, args)) == r)
                rows = E.data[r][5]
                for v, row in enumerate(rows):
                    visible = [z for z in range(n) if i == 3 or abs(z-args[v]) <= 12]
                    # Literal support and residues, grouped by direct child key.
                    raw = Counter((E.direct(i, 0, args+(z,)), E.tag[i, 1, z]) for z in visible)
                    check('independent histogram',
                          {(c, tag): w for c, tag, w in row} == {k: b % period for k,b in raw.items()})
                if i < 3:
                    blocked = [z for z in range(n) if any(abs(v-z) <= 2 for v in args)]
                    mass, gross = 0, 0
                    for a, row in enumerate(rows):
                        for u, tag, w in row:
                            ds = [z[0] for z in E.data[u][3][-1][:-1]]
                            if ds[a] <= 2:
                                gross += w
                                if all(dist0 > 2 for dist0 in ds[:a]):
                                    mass += w
                    check('first blocker mass', mass % period == len(blocked) % period)
                    if gross % period != len(blocked) % period:
                        checks['naive duplicate failure'] += 1
                else:
                    for v in range(len(args)):
                        for residue in range(period):
                            pred = ('mod', period, residue, ('edge', v, len(args)))
                            check('path degree test', E.formula(r, pred) == (sum(g[args[v]]) % period == residue))
        E.clear()
    assert checks['naive duplicate failure']


def test_sentences():
    # Q_{m,r} x (Q_{k,s} y E(x,y)). At the terminal stage the dummy
    # coordinate is fixed once. On the empty graph use zero witnesses.
    for n in range(5):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            for m, k in ((1, 3), (2, 2), (4, 3), (3, 6)):
                L = period((m, k))
                E = Engine(g, None, 2, modulus=L) if n else None
                for r, b in product(range(m), range(k)):
                    phi = ('mod', m, r, ('mod', k, b, ('edge', 1, 2)))
                    assert formula_rank(phi) == 2 and L == period(query_moduli(phi))
                    got = r == 0 if not n else E.formula(E.unary[E.s, 2, 0], phi)
                    truth = sum(sum(row) % k == b for row in g) % m == r
                    check("sentence", got == truth)
                if E:
                    E.clear()
    assert period(()) == 1 and checks["sentence"] == 2812


def test_decorations():
    # Rigidity of the preprocessing decoration in Section 10.3 under
    # arbitrary relabeling, independent of the external interpretation.
    shuffle = Random(365)
    for n in range(1, 5):
        for mask in range(1 << len(pairs(n))):
            g = matrix(n, mask)
            edges = [(a,b) for a,b in pairs(n) if g[a][b]]
            codes = [shuffle.randrange(4) for _ in range(n)]
            # The path starts at n. Its other n vertices point to the
            # originals in input order. Only the leaves encode colors.
            edges.extend((n+v, n+v+1) for v in range(n))
            size = 2*n+1
            for v, bits in enumerate(codes):
                edges.append((v, n+v+1))
                for _ in range(3+bits):
                    edges.append((v, size))
                    size += 1
            order = list(range(size))
            shuffle.shuffle(order)
            nbr = [set() for _ in order]
            for a,b in edges:
                nbr[order[a]].add(order[b])
                nbr[order[b]].add(order[a])
            domain = {x for x in order if len(nbr[x]) >= 4}
            starts = [x for x in order if len(nbr[x]) == 1 and not (nbr[x] & domain)]
            assert len(starts) == 1
            prev, cur = None, starts[0]
            dec = {}
            while True:
                forward = nbr[cur] - domain - {prev}
                if not forward:
                    break
                assert len(forward) == 1
                prev, cur = cur, next(iter(forward))
                v, = nbr[cur] & domain
                color = sum(len(nbr[u]) == 1 for u in nbr[v])-3
                assert v not in dec
                dec[v] = len(dec), color
            check("decoration", domain == set(dec) and
                  dec == {order[v]:(v,codes[v]) for v in range(n)})
            for m in (1, 2, 3):
                for r in range(m):
                    host = {(dec[x][0], dec[y][0]) for x,y in product(domain, repeat=2)
                            if sum(z in domain and z in nbr[x] and z not in nbr[y]
                                   and dec[z][1] & 1 for z in order) % m == r}
                    true = {(x, y) for x,y in product(range(n), repeat=2)
                            if sum(g[x][z] and not g[y][z] and codes[z] & 1 for z in range(n)) % m == r}
                    check("guarded modular domain", host == true)


def test_profiles():
    # Homogeneous truth tables after thinning in Section 4.1.
    # Exhaust all three-bit and five-bit tables for one and two
    # argument positions, then sample larger weak orders.
    shuffle = Random(260365)
    for k in (1, 2, 3, 4):
        orders = [idx for idx in product(range(k), repeat=k)
                  if set(idx) == set(range(max(idx)+1))]
        positions = [(o, j) for o in orders for j in range(2*max(o)+3)]
        if k <= 2:
            stream = product((0,1), repeat=len(positions))
        else:
            stream = (tuple(shuffle.randrange(2) for _ in positions) for _ in range(60))
        for bits in stream:
            table = dict(zip(positions, bits))
            active = [(o.count(b), o, b) for o in orders for b in set(o)
                      if len({table[o, j] for j in (2*b, 2*b+1, 2*b+2)}) > 1]
            if not active:
                continue
            size, idx, block = min(active)
            varying = [v for v in range(k) if idx[v] == block]
            middle = tuple(range(1, 6))
            def signature(x):
                seq = list(idx)
                for a in range(k):
                    if seq[a] > block:
                        seq[a] = 5+seq[a]-block
                    elif seq[a] < block:
                        seq[a] -= block
                for a,b in zip(varying,x):
                    seq[a] = b
                order = sorted(set(seq))
                weak = tuple(order.index(b) for b in seq)
                return tuple(table[weak,2*sum(b < z for b in order)+int(z in order)] for z in middle)
            if size > 1:
                for choice in product(middle, repeat=size):
                    if len(set(choice)) > 1:
                        check('inactive split', len(set(signature(choice))) == 1)
            profiles = []
            for a in middle[1:-1]:
                row = signature((a,)*size)
                profiles.append({b for b, val in zip(middle, row) if val == row[a-1]})
            for a in middle[1:-1]:
                candidates = [i for i,p in enumerate(profiles) if a in p and
                              not any(a in r and r < p for r in profiles)]
                check('line isolation', candidates == [a-2])
    assert checks['inactive split']


def formula_rank(phi):
    subrank = max((formula_rank(x) for x in phi[1:] if isinstance(x, tuple)), default=0)
    return subrank + int(phi[0] in ('exists', 'mod'))


def check_product_size(engine, key, record):
    # Count the full expansion, even when several children share an identifier.
    # Each root has two indices, two fields per vertex, a sparse color map,
    # three fields per ordered pair and one tag and residue per histogram key.
    @lru_cache(None)
    def fields(r):
        _, t, root, _, low, rows = engine.data[r]
        maps = sum(2 for _, _, ds in root for d in ds if d < INF)
        size = 2 + 2*len(root) + maps + 3*len(root)**2
        if t:
            size += fields(low) + sum(2+fields(child) for row in rows for child, _, _ in row)
        return size

    M, t, u = engine.M, engine.data[record][1], len(key)
    assert len(engine.data[record][2])+t <= M
    D = max(fields(r) for _, r in key)
    # C_0 = 8 suffices for this field convention in (10).
    node = 8*(M*M+u*D+1)
    check("product size", fields(record) <= node*sum((1+u*D)**j for j in range(t+1))
          <= node*(t+1)*(1+u*D)**t)
    fields.cache_clear()


def main():
    for suite in (test_structured, test_traces, test_defaults, test_structure, test_packing,
                  test_tabulation, test_budget, test_chains, test_closure, test_groups,
                  test_profiles, test_constants,
                  test_transfer, test_modular, test_restrictions, test_slices, test_sentences,
                  test_decorations, test_hardness):
        suite()
        print("PASS", suite.__name__, flush=True)
    print(" ".join("%s=%d" % (k, v) for k, v in sorted(checks.items())))
    print("PASS finite comparisons only")


if __name__ == "__main__":
    main()
