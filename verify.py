"""Finite checks accompanying main.tex. No model-theoretic conclusions are inferred."""

from collections import deque
from functools import lru_cache
from itertools import combinations, product, permutations


def partitions(total, largest):
    if total == 0:
        yield ()
    for first in range(min(total, largest), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def check_support_and_majorities():
    # Intersect the sets of groups left after dropping any group below t.
    tested = 0
    for t in range(1, 7):
        for length in sorted({2*t-1, 2*t, 3*t}):
            for sizes in partitions(length, length):
                possible = set(range(len(sizes)))
                for j, size in enumerate(sizes):
                    if size < t:
                        assert length - size >= t
                        possible.discard(j)
                assert possible == {i for i, size in enumerate(sizes) if size >= t}
                if length == 2*t-1:
                    assert len(possible) <= 1
                tested += 1
        if t >= 2:
            roles = [0]*(t-1) + [1]*(t-1)
            assert all(set(p) == {0, 1} for p in combinations(roles, t))

    rectangles = 0
    for limit in range(1, 9):
        k = 1 + max(4 * limit, 2 * (limit * limit + limit))
        for a in range(k + 1):
            for b in range(k // 2 + 1, k + 1):
                if a * b <= limit * (a + b):
                    assert a <= limit
                rectangles += 1
    return tested, rectangles


def tree_rank(rows, masks):
    """Exact maximum depth. A mask gives the set answering yes to a test."""
    masks = tuple(set(masks))

    @lru_cache(maxsize=None)
    def visit(active):
        if not active:
            return -1
        best = 0
        for mask in masks:
            yes = active & mask
            no = active ^ yes
            if yes and no:
                best = max(best, 1 + min(visit(yes), visit(no)))
        return best

    return visit((1 << rows) - 1)


def rank_at(table, sizes, axis):
    masks = {}
    for entry in table:
        key = entry[:axis] + entry[axis + 1:]
        masks[key] = masks.get(key, 0) | (1 << entry[axis])
    return tree_rank(sizes[axis], masks.values())


def check_ternary_profiles():
    # Elements are (group, index), coded as group*k+index.
    # For each test with any true answers the column is one group minus
    # one element. This excludes a 3-ladder and gives row rank at most 2.
    k, limit, d = 17, 2, 2
    assert k % 2 and k > max(2 * (limit**2 + limit), 2**(d + 1) * limit)
    assert k >= 2 * (2*limit + 1) - 1 and k - d*limit >= 2
    axes = range(3)
    tables = {}
    ranks = {}
    tests = 0
    for mask in sorted(range(8), key=lambda n: bin(n).count("1")):
        sizes = tuple(2 if mask & (1 << i) else 2 * k for i in axes)
        current = set()
        for entry in product(*(range(n) for n in sizes)):
            if not mask:
                bit = (len({v // k for v in entry}) == 1
                       and sum(entry) % k != 0)
            else:
                outcomes = []
                for i in axes:
                    if not mask & (1 << i):
                        continue
                    old = tables[mask ^ (1 << i)]
                    group = entry[i]
                    votes = sum(
                        entry[:i] + (group * k + j,) + entry[i + 1:] in old
                        for j in range(k)
                    )
                    assert min(votes, k - votes) <= limit
                    outcomes.append(votes > k // 2)
                    tests += 1
                assert len(set(outcomes)) == 1
                bit = outcomes[0]
                groups = {v if mask & (1 << i) else v // k
                          for i, v in enumerate(entry)}
                assert bit == (len(groups) == 1)
            if bit:
                current.add(entry)
        tables[mask] = current
        ranks[mask] = tuple(rank_at(current, sizes, i) for i in axes)
        assert all(rank <= d - bool(mask & (1 << i))
                   for i, rank in enumerate(ranks[mask]))
        if mask:
            assert sum(ranks[mask]) < sum(ranks[0])
    assert ranks[0] == (2, 2, 2)
    assert ranks[7] == (1, 1, 1)
    return tests, ranks[0], ranks[7]


def check_four_ary_profiles():
    # R((g,u), h, v, w) tests group agreement and a nonzero residue sum.
    k, limit = 17, 2
    groups = [[(g, u) for u in range(k)] for g in range(2)]
    tests = list(product(range(2), range(k), range(k)))

    def profile(rows):
        assert len(set(rows)) == len(rows) == k
        majority = []
        for h, v, w in tests:
            votes = sum(g == h and (u + v + w) % k != 0 for g, u in rows)
            assert min(votes, k - votes) <= limit
            majority.append(2 * votes > k)
        return majority

    checked = 0
    for g, rows in enumerate(groups):
        original = profile(rows)
        assert original == [h == g for h, v, w in tests]
        checked += 1
        for i, outsider in product(range(k), groups[1 - g]):
            changed = rows[:i] + [outsider] + rows[i+1:]
            assert profile(changed) == original
            checked += 1
    assert checked == 2 * (1 + k*k)
    return checked


def components(adj, base):
    """Components off a base and their entire neighborhoods in that base."""
    unseen = set(adj) - base
    result = []
    while unseen:
        start = unseen.pop()
        part = {start}
        todo = [start]
        while todo:
            more = adj[todo.pop()] & unseen
            unseen.difference_update(more)
            part.update(more)
            todo.extend(more)
        neighbors = set().union(*(adj[v] for v in part)) & base
        result.append((part, neighbors))
    return result


def simple_graph(n, edges):
    adj = {i: set() for i in range(n)}
    for x, y in edges:
        assert x != y
        adj[x].add(y)
        adj[y].add(x)
    return adj


def small_graphs():
    pairs = list(combinations(range(4), 2))
    for size in range(len(pairs) + 1):
        for edges in combinations(pairs, size):
            yield simple_graph(4, edges)
    for edges in combinations(combinations(range(5), 2), 4):
        graph = simple_graph(5, edges)
        if len(components(graph, set())) == 1:
            yield graph
    # Two branch points, repeated leaves and an extra component.
    yield simple_graph(8, [(0, 1), (0, 2), (0, 3), (1, 4),
                           (1, 5), (1, 6), (6, 7)])


def check_contacts():
    # Same boundary is necessary for copies. Test the contact deductions
    # even allowing *all* components with that boundary as candidate copies.
    counts = [0, 0, 0]
    for graph in small_graphs():
        views = []
        for mask in range(1 << len(graph)):
            base = {v for v in graph if mask & (1 << v)}
            views.append((base, components(graph, base)))
        for (m, left), (n, right) in product(views, repeat=2):
            for u, um in left:
                if not u & n:
                    continue
                for v, vn in right:
                    if not v & m:
                        continue
                    linked = bool(um & v)
                    assert linked == bool(vn & u)
                    copies_v = [s for s, sn in right if sn == vn]
                    if not linked:
                        for r, rm in left:
                            if rm == um:
                                assert sum(bool(r & s) for s in copies_v) <= 1
                                counts[0] += 1
                        continue
                    counts[1] += 1
                    for s in copies_v:
                        for w, wm in left:
                            if w == u or w & vn:
                                # The latter violates the two-neighbor restriction.
                                continue
                            if not w & n and w & s:
                                # A common-position stream would have to be
                                # in a different component from this V-copy.
                                continue
                            for z, zm in left:
                                if z != u and zm == wm:
                                    assert not z & s
                                    counts[2] += 1
    assert all(counts)
    return tuple(counts)


def check_branch_sets(graph, branches, centers, radius):
    occupied = set()
    assert len(branches) == len(centers)
    for branch, center in zip(branches, centers):
        assert center in branch and not occupied & branch
        occupied.update(branch)
        reached = {center}
        for _ in range(radius):
            reached |= set().union(*(graph[x] for x in reached)) & branch
        assert reached == branch
    for a, b in combinations(branches, 2):
        assert any(graph[x] & b for x in a)


def check_minor_examples():
    m = 9
    # One vertex for each unordered triple including a fixed last element.
    # Keep only the edges needed for the minor.
    edges = []
    branches = [{i} for i in range(m)]
    for idx, (i, j) in enumerate(combinations(range(m), 2), start=m + 1):
        edges.extend(((idx, i), (idx, j), (idx, m)))
        branches[i].add(idx)
    check_branch_sets(simple_graph(idx + 1, edges), branches, range(m), 1)
    # The row and column forests from the companion manuscript.
    edges = []
    branches = [{i, i + m} for i in range(m)]
    for i, j in product(range(m), repeat=2):
        cell = 2 * m + m * i + j
        branches[i].add(cell)
        edges.extend(((i, cell), (m + j, cell)))
    check_branch_sets(simple_graph(2 * m + m * m, edges), branches, range(m), 2)
    return m


def tagged_host(domains, predicates, unary, nullary):
    """Represent a finite unary/binary structure solely by a tagged simple graph."""
    graph = {}
    tags = {}
    number = {}

    def vertex(*colors):
        index = len(graph)
        graph[index] = set()
        for color in colors:
            tags.setdefault(color, set()).add(index)
        return index

    def edge(u, v):
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)

    for sort, values in domains.items():
        for key in values:
            number[sort, key] = vertex(("base", sort))
    for name, sort, support in unary:
        tags["unary", name] = {number[sort, key] for key in support}
    for name, xsort, ysort, relation in predicates:
        left, right = {}, {}
        for role, mapping, sort in [("L", left, xsort), ("R", right, ysort)]:
            for key in domains[sort]:
                mapping[key] = vertex((role, name))
                edge(number[sort, key], mapping[key])
        for x, y in relation:
            edge(left[x], right[y])
    marker = vertex(("marker", 0))
    for bit in nullary:
        tags["flag", bit] = {marker}
    return graph, tags, number


def read_predicate(graph, tags, name, x, y):
    left = graph[x] & tags.get(("L", name), set())
    right = graph[y] & tags.get(("R", name), set())
    return any(graph[u] & right for u in left)


def check_graph_decoder():
    # A small pair domain (a function graph), its two projections and
    # a second quotient encode an ordered relation of arity four.
    real = list(range(8))
    groups = [0, 0, 1, 1, 1, 2, 2, 2]
    successor = [(x, (x + 1) % len(real)) for x in real]
    domains = {"P": [0, 1, 2], "O": real, "Z": successor}
    predicates = [
        ("first", "Z", "O", [(pair, pair[0]) for pair in successor]),
        ("second", "Z", "O", [(pair, pair[1]) for pair in successor]),
        ("group", "O", "P", list(enumerate(groups))),
        ("loop", "O", "O", [(x, x) for x in real if x % 2 == 0]),
    ]
    unary = [("selected", "Z", {pair for pair in successor if pair[0] < 4})]
    graph, tags, ids = tagged_host(domains, predicates, unary, {"on"})
    assert all(u not in graph[u] and all(u in graph[v] for v in graph[u])
               for u in graph)
    vertices = [ids["O", i] for i in real]
    members = {u: {v for v in tags["base", "P"]
                   if read_predicate(graph, tags, "group", u, v)}
               for u in vertices}
    assert all(len(s) == 1 for s in members.values())
    lookup = {}
    for i, j in product(real, repeat=2):
        x, y = vertices[i], vertices[j]
        lookup[x, y] = {v for v in tags["base", "Z"]
                        if read_predicate(graph, tags, "first", v, x)
                        and read_predicate(graph, tags, "second", v, y)}
        assert len(lookup[x, y]) <= 1
        assert read_predicate(graph, tags, "loop", x, y) == (i == j and i % 2 == 0)

    def decode(a, b, c, d):
        pairs = lookup[a, b]
        if pairs:
            return bool(pairs & tags["unary", "selected"]) == (members[c] == members[d])
        return (members[a] == members[c]) != (members[b] == members[d])

    count = 0
    for a, b, c, d in product(real, repeat=4):
        if (a, b) in successor:
            expected = (a < 4) == (groups[c] == groups[d])
        else:
            expected = (groups[a] == groups[c]) != (groups[b] == groups[d])
        assert decode(vertices[a], vertices[b], vertices[c], vertices[d]) == expected
        count += 1
    assert tags["marker", 0] == tags["flag", "on"]
    assert ("flag", "off") not in tags
    for flag in (False, True):
        empty, marks, ids = tagged_host({}, [], [], {"yes"} if flag else set())
        assert not ids and empty == {0: set()}
        assert bool(marks.get(("flag", "yes"))) == flag
    return count


def check_simple_graph_output():
    # Fix a separate tagged walk x--L--R--y for each ordered pair.
    points = range(3)
    pairs = list(product(points, repeat=2))
    left = {pair: 3 + 2*i for i, pair in enumerate(pairs)}
    edges = []
    for (x, y), u in left.items():
        edges.extend(((x, u), (u, u+1), (u+1, y)))
    graph = simple_graph(3 + 2*len(pairs), edges)
    tags = {("R", "edge"): {u+1 for u in left.values()}}
    checked = preserved = 0
    for relation in subsets(pairs):
        tags["L", "edge"] = {left[pair] for pair in relation}
        decoded = {(x, y) for x, y in pairs
                   if read_predicate(graph, tags, "edge", x, y)}
        assert decoded == relation
        output = {(x, y) for x, y in pairs
                  if x != y and (x, y) in decoded and (y, x) in decoded}
        expected = simple_graph(3, [(x, y) for x, y in combinations(points, 2)
                                    if {(x, y), (y, x)} <= relation])
        assert output == {(x, y) for x in points for y in expected[x]}
        preserved += output == relation
        checked += 1
    assert (checked, preserved) == (512, 8)
    return checked, preserved


def check_gaifman_loss():
    # Check recoverability of the unequal-size equivalence classes in the
    # ternary relation, despite identical Gaifman graphs to complete triples.
    groups = [i for i in range(5) for _ in range(i + 2)]
    real = range(len(groups))
    pairs = set()
    first_two = set()
    for x, y, z in product(real, repeat=3):
        if x != y and groups[x] == groups[y] != groups[z]:
            first_two.add((x, y))
            pairs.update(combinations(sorted((x, y, z)), 2))
    assert pairs == set(combinations(real, 2))
    assert all((x == y or (x, y) in first_two) == (groups[x] == groups[y])
               for x, y in product(real, repeat=2))
    return len(pairs)


def check_local_search():
    # Finite prefix of candidate descriptions for one ternary symbol.
    # Use functional projections on true prefixes and on true triples,
    # increasing the K_{s,s} exclusion bound until both pair domains pass.
    def excludes(pairs, n, s):
        for rows in combinations(range(n), s):
            common = set(range(n))
            for x in rows:
                common.intersection_update(y for a, y in pairs if a == x)
            if len(common) >= s:
                return False
        return True

    n = 2
    triples = list(product(range(n), repeat=3))
    chosen = [0, 0, 0]
    for bits in range(1 << len(triples)):
        true = {t for i, t in enumerate(triples) if bits & (1 << i)}
        prefixes = {t[:2] for t in true}
        for branch, bound in enumerate([1, 2, n + 1]):
            if not excludes(prefixes, n, bound):
                continue
            # First create the prefix sort and then the true tuple sort.
            pairing = {(t[:2], t[2]) for t in true}
            if any(all((p, z) in pairing for p, z in product(rows, cols))
                   for rows in combinations(prefixes, bound)
                   for cols in combinations(range(n), bound)):
                continue
            domain = {"O": list(range(n)), "P": sorted(prefixes), "T": sorted(true)}
            predicates = [
                ("left", "P", "O", [(p, p[0]) for p in prefixes]),
                ("right", "P", "O", [(p, p[1]) for p in prefixes]),
                ("prefix", "T", "P", [(t, t[:2]) for t in true]),
                ("last", "T", "O", [(t, t[2]) for t in true]),
            ]
            graph, tags, ids = tagged_host(domain, predicates, [], set())

            def project(key, v, role):
                values = [u for u in tags.get(("base", role), ())
                          if read_predicate(graph, tags, key, v, u)]
                assert len(values) == 1
                return values[0]

            recovered = set()
            for t in tags.get(("base", "T"), ()):
                p = project("prefix", t, "P")
                recovered.add((project("left", p, "O"), project("right", p, "O"),
                               project("last", t, "O")))
            assert recovered == {tuple(ids["O", v] for v in t) for t in true}
            chosen[branch] += 1
            break
        else:
            raise AssertionError("no local witness")
    assert sum(chosen) == 2 ** len(triples)
    assert chosen == [1, 140, 115]
    return tuple(chosen)


# Finite tests for the fixed-exponent construction and the tree obstruction.
# Indexed sets model unary marks. The slow comparison computations in these
# tests are independent truth tables and are not the algorithmic time bound.

def subsets(values):
    values = sorted(values)
    for k in range(len(values) + 1):
        for part in combinations(values, k):
            yield set(part)


def all_graphs(n):
    edges = list(combinations(range(n), 2))
    for bits in range(1 << len(edges)):
        yield simple_graph(n, [e for i, e in enumerate(edges) if bits >> i & 1])


def induced(g, s):
    return {v: g[v] & s for v in s}


def paths_from(g, s):
    result = {s: (s,)}
    pending = deque([s])
    while pending:
        v = pending.popleft()
        for u in sorted(g[v]):
            if u not in result:
                result[u] = result[v] + (u,)
                pending.append(u)
    return result


def metric(g):
    # INF only needs to exceed the finite test radii.
    dist = {}
    for u in g:
        paths = paths_from(g, u)
        for v in g:
            dist[u, v] = len(paths[v]) - 1 if v in paths else 10**6
    return dist


class RangeMin:
    """Range additions, permanently disabled leaves, original index ties."""

    def __init__(self, order):
        self.size = len(order)
        self.best = [None] * (4*self.size)
        self.pending = [0] * (4*self.size)

        def build(i, left, right):
            if left + 1 == right:
                self.best[i] = (0, order[left])
                return
            mid = (left + right) // 2
            build(2*i, left, mid)
            build(2*i+1, mid, right)
            self.best[i] = min(self.best[2*i], self.best[2*i+1])

        build(1, 0, self.size)

    def change(self, lo, hi, value):
        # Half-open interval. None removes just one index.
        def apply(i, delta):
            if self.best[i] is not None:
                score, v = self.best[i]
                self.best[i] = (score + delta, v)
                self.pending[i] += delta

        def update(i, left, right):
            if hi <= left or right <= lo or self.best[i] is None:
                return
            if lo <= left and right <= hi:
                if value is None:
                    assert left + 1 == right
                    self.best[i] = None
                else:
                    apply(i, value)
                return
            apply(2*i, self.pending[i])
            apply(2*i+1, self.pending[i])
            self.pending[i] = 0
            mid = (left + right) // 2
            update(2*i, left, mid)
            update(2*i+1, mid, right)
            self.best[i] = min((v for v in (self.best[2*i], self.best[2*i+1])
                                if v is not None), default=None)

        update(1, 0, self.size)


def check_interval_order(vertices, balls, first_pairs=()):
    """Keep the original ball family, including repeats, in both subcalls."""
    if len(vertices) < 2:
        return vertices
    mid = len(vertices) // 2
    order = (check_interval_order(vertices[:mid], balls)
             + check_interval_order(vertices[mid:], balls))
    pos = {v: i for i, v in enumerate(order)}
    rows = {v: RangeMin(order) for v in order}
    for v in order:
        rows[v].change(pos[v], pos[v]+1, None)

    runs = {}
    for x, ball in balls.items():
        start = 0
        runs[x] = []
        for stop in range(1, len(order)+1):
            bit = order[start] in ball
            if stop == len(order) or (order[stop] in ball) != bit:
                runs[x].append((start, stop, bit))
                start = stop

    def add(x, amount):
        for v, row in rows.items():
            for lo, hi, bit in runs[x]:
                if (v in balls[x]) != bit:
                    row.change(lo, hi, amount)

    weights = {x: 1 for x in balls}
    for x in balls:
        add(x, 1)
    tree = {v: [] for v in order}
    pending = set(first_pairs)
    while len(rows) > 1:
        def direct(u, v):
            return sum(weights[x] for x, ball in balls.items()
                       if (u in ball) != (v in ball))

        for u, row in rows.items():
            assert row.best[1] == min((direct(u, v), v) for v in rows if u != v)
        _, u, v = min((row.best[1][0], a, row.best[1][1])
                      for a, row in rows.items())
        if pending:
            assert (u, v) in pending
            pending.remove((u, v))
        tree[u].append(v)
        tree[v].append(u)
        for x, ball in balls.items():
            if (u in ball) != (v in ball):
                add(x, weights[x])
                weights[x] *= 2
        del rows[u]
        for row in rows.values():
            row.change(pos[u], pos[u]+1, None)

    assert not pending
    result = []

    def walk(u, parent):
        result.append(u)
        for v in sorted(tree[u]):
            if v != parent:
                walk(v, u)

    walk(next(iter(rows)), None)
    return result


def check_repeated_ball_traces():
    # In a tree with arms x--a--h--b, many leaves attached to h give
    # identical radius-two traces on the set of all a's and b's.
    k = 4
    edges, pairs = [], []
    for i in range(k):
        a, h, b = 3*i+1, 3*i+2, 3*i+3
        pairs.append((a, b))
        edges.extend([(0, a), (a, h), (h, b)])
        edges.extend((h, 3*k+1+i*4**k+j) for j in range(4**k))
    graph = simple_graph(1+len(edges), edges)
    vertices = [v for pair in pairs for v in pair]
    balls = {v: set() for v in graph}
    for u in vertices:
        for v, path in paths_from(graph, u).items():
            if len(path) <= 3:
                balls[v].add(u)
    assert balls[0] == {a for a, _ in pairs}
    assert all(sum(ball == {a, b} for ball in balls.values()) >= 4**k
               for a, b in pairs)
    check_interval_order(vertices, balls, pairs)


def make_cover(g, b):
    dist = metric(g)
    nodes = set(g)
    balls = {x: {y for y in g if dist[x, y] <= b} for x in g}
    weights = {x: 1 for x in g}
    tree = {x: set() for x in g}
    active = set(nodes)
    while len(active) > 1:
        def weight(pair):
            u, v = pair
            return sum(weights[x] for x in balls[u] ^ balls[v])

        u, v = min(combinations(sorted(active), 2), key=weight)
        for x in balls[u] ^ balls[v]:
            weights[x] *= 2
        tree[u].add(v)
        tree[v].add(u)
        active.remove(u)
    if not active:
        return []
    order = []

    def dfs(u, parent):
        order.append(u)
        for v in sorted(tree[u] - {parent}):
            dfs(v, u)

    dfs(next(iter(active)), None)
    assert len(order) == len(nodes) and set(order) == nodes
    assert check_interval_order(sorted(nodes), balls) == order
    blocks = []
    start = 0
    while start < len(order):
        v = order[start]
        end = start + 1
        while end < len(order) and dist[v, order[end]] <= 2 * b:
            end += 1
        block = set(order[start:end])
        cluster = set().union(*(balls[w] for w in block))
        assert all(dist[v, w] <= 3 * b for w in cluster)
        blocks.append((v, block, cluster))
        start = end
    for x in g:
        cuts = sum(len(tree[v] - balls[x]) for v in balls[x])
        assert weights[x] == 2**cuts
        bits = [v in balls[x] for v in order]
        runs = sum(bit and (not i or not bits[i - 1])
                   for i, bit in enumerate(bits))
        assert 1 <= runs <= 1 + cuts
        assert sum(x in c for _, _, c in blocks) <= 2 * runs
    return blocks


def check_runs(g, b, history=()):
    count = 0
    if not g:
        return count
    for v, block, cluster in make_cover(g, b):
        before = induced(g, cluster)
        killed = {v}
        for original, earlier in history:
            path = paths_from(original, earlier)[v]
            assert len(path) <= 3 * b + 1
            killed.update(path)
        assert len(killed & cluster) <= 1 + (3 * b + 1) * len(history)
        remaining = induced(before, cluster - killed)
        assert len(remaining) < len(g)
        count += 1 + check_runs(remaining, b, history + ((g, v),))
    return count


def check_geometry():
    check_repeated_ball_traces()
    deletions = calls = blocks = 0
    for graph in list(all_graphs(4)) + [
            simple_graph(24, [(i, i+1) for i in range(23)]),
            simple_graph(15, [(i, (i-1)//2) for i in range(1, 15)]),
            simple_graph(12, list(product(range(6), range(6, 12))))]:
        old = metric(graph)
        for b in (1, 2, 3):
            blocks += len(make_cover(graph, b))
            calls += check_runs(graph, b)
        if len(graph) > 4:
            continue
        for removed in subsets(graph):
            new = induced(graph, set(graph) - removed)
            dist = metric(new)
            for u, v, t in product(new, new, range(5)):
                by_marks = any(old[u, s] <= i and old[v, s] <= t-i
                               for s in removed for i in range(t+1))
                assert (dist[u, v] <= t or by_marks) == (old[u, v] <= t)
                deletions += 1
    return blocks, calls, deletions


def check_localization():
    # The two signed tests have the required implication to distance <= 1.
    # Include the difficult case of negative tests and no positive one.
    tests = 0
    for g in all_graphs(4):
        dist = metric(g)
        for p in subsets(g):
            centers = []
            for v in sorted(p):
                if all(dist[v, c] > 2 for c in centers):
                    centers.append(v)
                    if len(centers) == 3:
                        break
            clusters = [({v for v in p if dist[v, c] <= 2},
                         {v for v in g if dist[v, c] <= 3})
                        for c in centers]
            for x, y, a, b in product(g, g, (False, True), (False, True)):
                args = (x, y)

                def accept(v, active):
                    return ((0 in active and v in g[x]) == a
                            and (1 in active and dist[v, y] <= 1) == b)

                direct = any(accept(v, {0, 1}) for v in p)
                near = False
                for anchor in args:
                    active = {i for i in range(2) if dist[anchor, args[i]] <= 2}
                    near |= any(dist[anchor, v] <= 1 and accept(v, active)
                                for v in p)
                far = False
                if not a and not b:
                    far = len(centers) == 3
                    for candidates, guard in clusters:
                        relevant = set(args) & guard
                        far |= any(all(dist[v, w] > 1 for w in relevant)
                                   for v in candidates)
                assert direct == (near or far)
                assert far == any(dist[v, x] > 1 and dist[v, y] > 1
                                  and accept(v, {0, 1}) for v in p)
                tests += 1
    return tests


def check_trace_codes():
    tests = 0
    for family in subsets(range(8)):
        if not family:
            continue
        tables = sorted(family)
        masks = [sum((1 << i) for i, bits in enumerate(tables) if bits >> z & 1)
                 for z in range(3)]

        @lru_cache(maxsize=None)
        def rank(alive):
            if not alive:
                return -1
            result = 0
            for mask in masks:
                pos = alive & mask
                neg = alive ^ pos
                if pos and neg:
                    result = max(result, 1 + min(rank(pos), rank(neg)))
            return result

        everything = (1 << len(tables)) - 1
        assert rank(everything) == tree_rank(len(tables), masks)

        def prediction(alive):
            return sum((1 << j) for j, m in enumerate(masks)
                       if rank(alive & m) > rank(alive & ~m))

        codes = {}
        for target in tables:
            current = everything
            code = []
            while prediction(current) != target:
                wrong = prediction(current) ^ target
                j = (wrong & -wrong).bit_length() - 1
                value = target >> j & 1
                code.append((j, value))
                nxt = current & (masks[j] if value else ~masks[j])
                assert nxt and rank(nxt) < rank(current)
                current = nxt
            assert len(code) <= rank(everything)
            assert tuple(code) not in codes
            codes[tuple(code)] = target
            rebuilt = everything
            for j, bit in code:
                rebuilt &= masks[j] if bit else ~masks[j]
            assert prediction(rebuilt) == target
            tests += 1
    return tests


def domain_partitions(n):
    # 0 means outside the domain. Positive numbers name equivalence classes.
    def extend(prefix, top):
        if len(prefix) == n:
            yield prefix
        else:
            for label in range(top + 2):
                yield from extend(prefix + (label,), max(top, label))

    yield from extend((), 0)


def check_representatives():
    tuples = list(product(range(2), repeat=3))
    before = []
    for endpoint in tuples:
        # The unary sets are determined by the fixed endpoint.
        eq = [{e} for e in endpoint]
        lt = [set(range(e)) for e in endpoint]
        test = {i for i, item in enumerate(tuples)
                if any(item[t] in lt[t] and
                       all(item[j] in eq[j] for j in range(t))
                       for t in range(3))}
        assert test == set(range(tuples.index(endpoint)))
        before.append(test)
    total = tested = 0
    for labels in domain_partitions(8):
        out = []
        queries = []

        def visit(lo, hi):
            earlier = {labels[i] for i in before[lo]}
            current = (before[hi] | {hi}) - before[lo]
            positive = any(labels[i] and labels[i] not in earlier for i in current)
            queries.append(positive)
            if positive:
                if lo == hi:
                    out.append(lo)
                    return
                mid = (hi + lo) // 2
                visit(lo, mid)
                visit(mid + 1, hi)

        visit(0, 7)
        expected = sorted(labels.index(y) for y in set(labels) if y)
        assert out == expected and len(queries) <= 1 + 2 * 3 * len(out)
        total += len(queries)
        # Restrict the right sort to classes selected by a fixed row.
        keep = {y for y in set(labels) if y and y % 2}
        out.clear()
        queries.clear()
        labels = tuple(y if y in keep else 0 for y in labels)
        visit(0, 7)
        assert out == [i for i in expected if labels[i]]
        assert len(queries) <= 1 + 2 * 3 * len(out)
        total += len(queries)
        tested += 1
    assert tested == 21147
    return tested, total


def check_slices():
    # Build the tables seen by the evaluator at every prefix. Exercise the
    # arity-zero slices, repeated arguments and both orders of the two inputs.
    tables_checked = entries_checked = 0
    for n, arity in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 5)):
        all_entries = list(product(range(n), repeat=arity))
        if n == 2:
            inputs = range(1 << len(all_entries))
            orders = list(permutations(range(n))) if arity <= 3 else [(1, 0)]
        else:
            inputs = [0, (1 << len(all_entries)) - 1] + [
                1 << i for i in range(len(all_entries))]
            orders = list(permutations(range(n)))
        for order in orders:
            # Precompute the owner and location of each bit in the slices.
            lookups = []
            for e in order:
                prefix = set(order[:order.index(e)+1])
                positions = []
                for i, key in enumerate(all_entries):
                    if set(key) <= prefix:
                        mask = sum(1 << j for j, v in enumerate(key) if v == e)
                        short = tuple(v for v in key if v != e)
                        assert not mask or len(short) <= arity - 1
                        positions.append((i, key, mask, short))
                lookups.append(positions)
            for bits in inputs:
                old = {}
                for e, positions in zip(order, lookups):
                    slices = {}
                    for i, key, mask, short in positions:
                        if mask:
                            assert (mask, short) not in slices
                            slices[mask, short] = (bits >> i) & 1
                    assert (2**arity - 1, ()) in slices
                    current = {}
                    for i, key, mask, short in positions:
                        fresh = tuple(j for j, point in enumerate(key) if point == e)
                        if fresh:
                            address = sum(2**j for j in fresh)
                            rest = tuple(point for j, point in enumerate(key)
                                         if j not in fresh)
                            current[key] = slices[address, rest]
                        else:
                            current[key] = old[key]
                        assert current[key] == ((bits >> i) & 1)
                        entries_checked += 1
                    old = current
                assert len(old) == len(all_entries)
                tables_checked += 1
    return tables_checked, entries_checked

def check_short_separators():
    # All inclusion-minimal hitting sets up to size d versus finite branching.
    tests = 0
    for g in all_graphs(4):
        for x, y in combinations(g, 2):
            if y in g[x]:
                continue
            possible = set(g) - {x, y}
            for length in (1, 2, 3):
                interiors = []
                for size in range(1, length):
                    for via in permutations(sorted(possible), size):
                        path = (x,) + via + (y,)
                        if all(v in g[u] for u, v in zip(path, path[1:])):
                            interiors.append(set(via))

                def hits(chosen):
                    return all(chosen & a for a in interiors)

                for bound in range(3):
                    expected = {frozenset(s) for s in subsets(possible)
                                if len(s) <= bound and hits(s)
                                and all(not hits(s - {v}) for v in s)}
                    found = set()

                    def branch(chosen):
                        if hits(chosen):
                            if all(not hits(chosen - {v}) for v in chosen):
                                found.add(frozenset(chosen))
                        elif len(chosen) < bound:
                            missing = next(s for s in interiors if not chosen & s)
                            for v in missing:
                                branch(chosen | {v})

                    branch(set())
                    assert found == expected
                    tests += 1
    return tests


def check_tree_reducts():
    # Label in a linear extension so every finite forest shape is present.
    trees = tests = 0
    for n in range(1, 7):
        for parent in product(*(range(-1, i) for i in range(n))):
            nodes = set(range(n))
            pred = {}
            for i in range(n):
                p = parent[i]
                pred[i] = set() if p < 0 else pred[p] | {p}
            order = {(u, v) for v in nodes for u in pred[v]}
            height = {}
            for i in reversed(range(n)):
                height[i] = 1 + max([height[j] for j in nodes
                                     if parent[j] == i] + [0])
            for h in range(1, n+2):
                core = {u for u in nodes if height[u] >= h}
                rest = nodes - core
                assert all(pred[u] <= core for u in core)
                assert all(len(pred[v] & rest) < h - 1 for v in rest)
                tops = {u for u in core if not any(u in pred[v] for v in core)}
                part = {u: min(t for t in tops if t == u or u in pred[t])
                        for u in core}
                linear = sorted(core, key=lambda v: (part[v], len(pred[v])))
                assert all(part[u] < part[v] or
                           (part[u] == part[v] and (u, v) in order)
                           for u, v in combinations(linear, 2))
                links = {v: max(pred[v] & core) for v in rest if pred[v] & core}
                inside = {(u, v) for u, v in order if (u in core) == (v in core)}
                reconstructed = set(inside)
                for v, p in links.items():
                    reconstructed |= {(u, v) for u in core
                                      if u == p or (u, p) in inside}
                assert reconstructed == order
                # Compute the maximum number of incomparable chains of h points
                # directly by choosing first points and checking possible tails.
                starts = {u for u in nodes if any(
                    u == chain[0] and all(a in pred[b] for a, b in zip(chain, chain[1:]))
                    for chain in combinations(range(n), h))}
                assert starts == core
                width = max(len(s) for s in subsets(starts)
                            if all(u not in pred[v] and v not in pred[u]
                                   for u, v in combinations(s, 2)))
                assert len(tops) == width
                tests += 1
            trees += 1
    return trees, tests


def check_fibers():
    # Compare the relational and untagged graph constructions after choosing
    # the allowed colors. Each center receives exactly its own private chain.
    graphs = points = 0
    for g in all_graphs(4):
        for sizes in product(range(1, 4), repeat=4):
            centers = set(g)
            owner = {}
            left, right = set(), set()
            adj = {x: set(neighbors) for x, neighbors in g.items()}
            pieces = []
            concatenated = []
            for v, size in enumerate(sizes):
                aa = [(v, i, 0) for i in range(size)]
                bb = [(v, i, 1) for i in range(size)]
                left.update(aa)
                right.update(bb)
                pieces.append([v] + aa)
                concatenated.extend([v] + aa)
                for x in aa + bb:
                    adj[x] = {v}
                    adj[v].add(x)
                    owner[x] = v
                for i, x in enumerate(aa):
                    for y in bb[i:]:
                        adj[x].add(y)
                        adj[y].add(x)
            assert all(adj[v] & centers == g[v] for v in centers)
            for x in left:
                assert adj[x] & centers == {owner[x]}
                assert next(v for v in reversed(concatenated[:concatenated.index(x)])
                            if v in centers) == owner[x]
                assert [block[0] for block in pieces if x in block] == [owner[x]]
                points += 1
                for y in left:
                    same = bool(adj[x] & adj[y] & centers)
                    recovered = same and (adj[x] & right) > (adj[y] & right)
                    assert recovered == (x[0] == y[0] and x[1] < y[1])
            graphs += 1
    # Greedy distinct representatives and lexicographic comparison of
    # parameter tests with two positions over a two-point ordered core.
    tuples = list(product(range(2), repeat=2))
    code_lists = list(combinations(range(6), 4))
    selections = 0
    for choices in product(code_lists, repeat=4):
        chosen = set()
        for acceptable in choices:
            chosen.add(min(set(acceptable) - chosen))
        assert len(chosen) == 4
        selections += 1
    for u, v in permutations(range(16), 2):
        def values(z):
            return {key: (z >> i) & 1 for i, key in enumerate(tuples)}
        a, b = values(u), values(v)
        first = min(k for k in tuples if a[k] != b[k])
        assert (a[first] < b[first]) == (tuple(a[k] for k in tuples)
                                        < tuple(b[k] for k in tuples))
    return graphs, points, selections


def check_grids():
    # Test B1 using a subdivision of a biclique and B5 using directed
    # incidence selections. Both should realize every graph on four vertices.
    rows = list(range(4))
    pairs = list(combinations(rows, 2))
    columns = list(range(4, 4 + len(pairs)))
    cell = {(r, c): 10 + 4*j + r
            for r in rows for j, c in enumerate(columns)}
    graph = simple_graph(10 + len(cell),
                         [(u, i) for rc, i in cell.items() for u in rc])
    for bits in range(1 << len(pairs)):
        edges = {p for j, p in enumerate(pairs) if bits >> j & 1}
        entries = {(v, c) for p, c in zip(pairs, columns) if p in edges for v in p}
        marks = {cell[p] for p in entries}
        recovered = {(r, c) for r in rows for c in columns
                     if graph[r] & graph[c] & marks}
        assert recovered == entries
        assert {(r, s) for r, s in pairs
                if any((r, c) in recovered and (s, c) in recovered
                       for c in columns)} == edges
        # A directed subset in a row-block to column-block ordered matching.
        permutation = {(r, c): (len(columns)*r + c - 4,
                                 24 + (c - 4)*4 + r)
                       for r in rows for c in columns}
        chosen = {permutation[p] for p in entries}
        assert {(a//6, 4 + (b-24)//4) for a, b in chosen} == recovered
    # Exercise the distance-two coloring for all subcubic graphs on four points.
    total = 0
    for g in all_graphs(4):
        color = {}
        for v in g:
            forbidden = g[v] | set().union(*(g[x] for x in g[v]))
            color[v] = min(set(range(10)) - {color[x] for x in forbidden if x in color})
        arcs = [(v, u) for v in g for u in g[v]]
        for chosen in subsets(arcs):
            label = {x: {color[y] for v, y in chosen if v == x} for x in g}
            assert {(x, y) for x, y in arcs if color[y] in label[x]} == chosen
            total += 1
    return 2**len(pairs), total


def red_graph(parts, color):
    red = {a: set() for a in parts}
    for a, b in combinations(parts, 2):
        if len({color[x, y] for x in a for y in b}) > 1:
            red[a].add(b)
            red[b].add(a)
    return red


def partitions_of_order(n):
    for cuts in subsets(range(1, n)):
        bounds = [0] + sorted(cuts) + [n]
        yield [tuple(range(i, j)) for i, j in zip(bounds, bounds[1:])]


def rich(color, rows, cols, k):
    row_words = {tuple(color[r, c] for c in cols) for r in rows}
    col_words = {tuple(color[r, c] for r in rows) for c in cols}
    return max(len(row_words), len(col_words)) >= k


def row_cost(color, rows, parts, k):
    """Maximum number of disjoint rich intervals of whole column parts."""
    best = [0]
    for j in range(1, len(parts) + 1):
        val = best[-1]
        for i in range(j):
            union = sum(parts[i:j], ())
            val = max(val, best[i] + int(rich(color, rows, union, k)))
        best.append(val)
    return best[-1]


def check_star_on_odds():
    # A singleton can see different column words on each consecutive pair.
    sizes = (1, 2, 3, 4, 5, 8, 12)
    for m in sizes:
        n = 2*m + 1
        graph = simple_graph(n, [(0, i) for i in range(1, n, 2)])
        color = {(i, j): (j in graph[i], i in graph[j], i < j, j < i)
                 for i, j in product(graph, repeat=2)}
        parts = [(i,) for i in range(n)]
        s = len(set(color.values()))
        k = 2
        k_prime = max(k, s + 1)
        assert s == 5 and k_prime > s
        assert row_cost(color, (0,), parts, k) == m > 0
        assert all(row_cost(color, row, parts, k_prime) == 0 for row in parts)
    return len(sizes)


def check_refinements():
    tested = changes = 0
    for graph in all_graphs(4):
        color = {(i, j): j in graph[i] for i, j in product(graph, repeat=2)}
        for k in (2, 3, 4):
            def refine(parts):
                classes = []
                for a in parts:
                    good = sum([b for b in parts if not rich(color, a, b, k)], ())
                    by_word = {}
                    for r in a:
                        by_word.setdefault(tuple(color[r, c] for c in good), []).append(r)
                    greedy, union = 0, ()
                    for b in parts:
                        union += b
                        if rich(color, a, union, k):
                            greedy += 1
                            union = ()
                    assert greedy == row_cost(color, a, parts, k)
                    assert len(by_word) <= k**(2*greedy+1)
                    classes.extend(tuple(group) for group in by_word.values())
                red = red_graph(classes, color)
                owner = {x: a for a in parts for x in a}
                for v in classes:
                    for w in red[v]:
                        a, b = owner[v[0]], owner[w[0]]
                        assert a == b or rich(color, a, b, k)
                return classes

            for parts in partitions_of_order(len(graph)):
                old = refine(parts)
                for i in range(len(parts)-1):
                    merged = parts[:i] + [parts[i] + parts[i+1]] + parts[i+2:]
                    new = refine(merged)
                    assert all(any(set(c) <= set(d) for d in new) for c in old)
                    assert all(row_cost(color, a, merged, k) <= row_cost(color, a, parts, k)
                               for a in merged)
                    changes += 1
                tested += 1
    return tested, changes


def contractions(n):
    def walk(parts, history):
        if len(parts) == 1:
            yield history
        for i, j in combinations(range(len(parts)), 2):
            a, b = parts[i], parts[j]
            p = tuple(sorted(a+b))
            new = [x for x in parts if x not in (a, b)] + [p]
            yield from walk(new, history + [(p, a, b)])

    yield from walk([(i,) for i in range(n)], [])


def check_ordered_matching(color, n, history):
    # Run the construction and actually contract the ordered output word.
    root = tuple(range(n))
    active = {root: 0}
    children = {0: []}
    incident = {0: []}
    steps = []
    degree = 0
    records = []
    red_sum = 0
    for p, a, b in reversed(history):
        red = red_graph(list(active), color)
        degree = max(degree, max(map(len, red.values())))
        neighbors = sorted(red[p])
        red_sum += len(neighbors)
        parent_node = active[p]
        old_nodes = {part: active[part] for part in [p] + neighbors}
        del active[p]
        for part in [a, b] + neighbors:
            node = len(children)
            parent = parent_node if part in (a, b) else active[part]
            children[parent].append(node)
            children[node], incident[node] = [], []
            active[part] = node
        for u, v in [(a, b)] + [(u, v) for u in (a, b) for v in neighbors]:
            values = {color[x, y] for x in u for y in v}
            if len(values) == 1:
                left, right = active[u], active[v]
                event = len(records)
                records.append((left, right))
                incident[left].append((event, 0, values.pop()))
                incident[right].append((event, 1, color[v[0], u[0]]))
        after = red_graph(list(active), color)
        degree = max(degree, max(map(len, after.values())))
        assert all(len(incident[node])+len(after[part]) <= degree+1
                   for part, node in active.items())
        steps.append((parent_node, tuple(old_nodes[q] for q in neighbors)))
    assert len(children) == 1+2*(n-1)+red_sum
    assert len(records) == n-1+red_sum
    word, ports, opening, closing = [], {}, {}, {}
    mate, marks = {}, {}

    def link(x, y):
        assert x != y and x not in mate and y not in mate
        mate[x], mate[y] = y, x

    def enter(node):
        opening[node] = len(word)
        word.append("open")
        for event, side, bit in incident[node]:
            ports[event, side] = len(word)
            marks[len(word)] = bit
            word.append("port")
        for child in children[node]:
            enter(child)
        closing[node] = len(word)
        word.append("close")
        link(opening[node], closing[node])

    enter(0)
    for e in range(len(records)):
        link(ports[e, 0], ports[e, 1])
    assert len(word) == len(mate) == 2+6*(n-1)+4*red_sum
    assert len(word) <= 2+(4*degree+6)*(n-1)
    leaves = {x: opening[active[(x,)]] for x in range(n)}

    def contains(port, leaf):
        start = max(i for i in range(port) if word[i] == "open")
        return start <= leaf < mate[start]

    queries = 0
    for x, y in permutations(range(n), 2):
        bits = [marks[p] for p in marks
                if contains(p, leaves[x]) and contains(mate[p], leaves[y])]
        assert bits == [color[x, y]]
        queries += 1

    # Every intermediate part is an interval, so the order gives no red edges.
    parts = [(x,) for x in range(len(word))]
    def merge(first):
        i = next(i for i, a in enumerate(parts) if a[0] == first)
        parts[i:i+2] = [parts[i]+parts[i+1]]
        index = {p: k for k, a in enumerate(parts) for p in a}
        assert tuple(p for a in parts for p in a) == tuple(range(len(word)))
        for k, a in enumerate(parts):
            linked = {index[mate[p]] for p in a} - {k}
            assert len(linked) <= degree+2

    def collapse(node):
        first, last = opening[node], closing[node]
        if len(children[node]) == 2:
            merge(opening[children[node][0]])
        assert len(children[node]) <= 2
        for _ in range(len(incident[node])+bool(children[node])+1):
            merge(first)
        assert next(a for a in parts if a[0] == first)[-1] == last

    for node in active.values():
        collapse(node)
    earlier_partner = 0
    for parent, others in reversed(steps):
        owner = {p: i for i, part in enumerate(parts) for p in part}
        for i, part in enumerate(parts):
            linked = {owner[mate[p]] for p in part} - {i}
            if len(part) > 1:
                earlier_partner += sum(len(parts[k]) == 1 for k in linked)
                assert len(linked) <= degree+1
        collapse(parent)
        for node in others:
            collapse(node)
    assert len(parts) == 1
    return queries, earlier_partner


def check_words():
    cases = queries = crossings = 0
    for g in all_graphs(4):
        color = {(x, y): y in g[x] for x, y in product(g, repeat=2)}
        for history in contractions(4):
            q, c = check_ordered_matching(color, 4, history)
            cases, queries, crossings = cases+1, queries+q, crossings+c
    for n in (1, 3, 5):
        # Directed colors, including bits in the reverse direction.
        arc = {(x, y): (3*x+y*y+1) % 5 < 2 for x, y in product(range(n), repeat=2)}
        color = {(x, y): (arc[x, y], arc[y, x]) for x, y in arc}
        for history in contractions(n):
            q, c = check_ordered_matching(color, n, history)
            cases, queries, crossings = cases+1, queries+q, crossings+c
    assert crossings
    return cases, queries, crossings


def check_directional_patterns():
    # D2. Only three prescribed entries of the comparison table may be used.
    # In particular the two off-center bits are NOT assumed symmetric.
    def sign(v):
        return int(v > 0) - int(v < 0)
    fixed = {(0, 0): 1, (-1, 0): 0, (0, 1): 0}
    free = sorted(set(product((-1, 0, 1), repeat=2)) - set(fixed))
    cells = list(product((1, 3, 5), (0, 2, 4)))
    guarded = matrices = 0
    for rest in product((0, 1), repeat=len(free)):
        table = dict(fixed)
        table.update(zip(free, rest))
        for u, v in cells:
            def answer(i, j):
                return table[sign(i-u), sign(j-v)]
            for i, j in cells:
                ok = answer(i, j) and not answer(i-1, j) and not answer(i, j+1)
                assert ok == ((i, j) == (u, v))
                guarded += 1
    # Reference-row cancellation, including all off-diagonal order tables.
    for bits in range(512):
        for low, high in product((0, 1), repeat=2):
            def value(i, j, k):
                if j != k:
                    return low if j < k else high
                return (bits >> (3*i+j)) & 1 if i < 3 else 0
            recovered = sum(1 << (3*i+j) for i, j in product(range(3), repeat=2)
                            if any(value(i, j, k) != value(3, j, k) for k in range(3)))
            assert recovered == bits
            matrices += 1
    return guarded, matrices


def check_leaf_lift():
    # All graphs on four real elements and all parent maps increasing in label.
    counts = edges = 0
    for g in all_graphs(4):
        for parent in product(*(range(-1, i) for i in range(len(g)))):
            pred = {}
            for x, p in enumerate(parent):
                pred[x] = set() if p < 0 else pred[p] | {p}
            old = {v: pred[v].copy() for v in pred}
            partner = {}
            for x in g:
                for y in g[x]:
                    pred[x, y] = pred[x] | {x}
                    partner[x, y] = (y, x)
            assert all(partner[t] != t and partner[partner[t]] == t for t in partner)
            for x, prior in pred.items():
                assert x not in prior and all(pred[v] < prior for v in prior)
                assert all(u in pred[v] or v in pred[u] for u, v in combinations(prior, 2))
            owner = {}
            for t in partner:
                covers = {x for x in pred[t] if not any(x in pred[u] for u in pred[t])}
                assert len(covers) == 1
                owner[t] = covers.pop()
            assert {v: pred[v] for v in g} == old
            assert {(owner[t], owner[partner[t]]) for t in partner} == {
                (x, y) for x in g for y in g[x]}
            counts += 1
            edges += len(partner)//2
    return counts, edges

def check_permutation_selectors():
    # Small explicit post-thinning tables for C1. Every cell has a private
    # row pair and column, all cross-cell colors agree on each such row pair.
    cases = 0
    for n in range(1, 7):
        for perm in permutations(range(n)):
            selected = [(r, c) for r, c in enumerate(perm)]
            marked_left = sorted(2*(n*r+c) for r, c in selected)
            marked_right = {x+1 for x in marked_left}
            columns = sorted(n*c+r for r, c in selected)

            def color(x, y):
                a, b = divmod(x//2, n)
                c, d = divmod(y, n)
                if (a, b) == (d, c):
                    return x % 2
                return (a + 2*b + 3*c + d) % 3

            recovered = []
            for x in marked_left:
                other = min(y for y in marked_right if y > x)
                matches = [j for j, c in enumerate(columns)
                           if color(x, c) != color(other, c)]
                assert len(matches) == 1
                recovered.append(matches[0])
            assert tuple(recovered) == perm
            cases += 1
    return cases


def check_partite_power():
    # A single opposite-slot pair, all binary 2 by 2 choices of P and both
    # target bits. Test induced embeddings using every line of length three.
    tests = 0
    for bits in range(16):
        def bit(x, y):
            return (bits >> (2*x + y)) & 1
        for target in (0, 1):
            copies = [(i, j) for i, j in product(range(2), repeat=2)
                      if bit(i, j) == target]
            if not copies:
                continue
            for line in product(copies+[None], repeat=3):
                if None not in line:
                    continue
                def word(v, side):
                    return tuple(v if c is None else c[side] for c in line)
                for side in (0, 1):
                    assert word(0, side) < word(1, side)
                for i, j in product(range(2), repeat=2):
                    pairs = list(zip(word(i, 0), word(j, 1)))
                    power = target if all(bit(x, y) == target for x, y in pairs) else 1-target
                    assert power == bit(i, j)
                    tests += 1
    return tests


def check_incidence_and_limits():
    incidence = dense = lists = 0
    for bits in range(256):
        tuples = [t for i, t in enumerate(product(range(2), repeat=3)) if bits >> i & 1]
        # Tuple to port to real-edge recovery includes repeated coordinates.
        ports = {(i, j): v for i, t in enumerate(tuples) for j, v in enumerate(t)}
        assert {tuple(ports[i, j] for j in range(3)) for i in range(len(tuples))} == set(tuples)
        for j in (1, 2):
            pairs = {(t[:j], t[j]) for t in tuples}
            assert all(1 <= len(set(p)) <= j for p, _ in pairs)
        incidence += 1
    for n in (4, 5):
        for k in range(2, 5):
            entries = list(product(range(n), repeat=k))
            baseline = [t for t in entries if t[0] < n//2]
            outside = [t for t in entries if t[0] >= n//2]
            assert len(entries) == n**k
            for t in entries:
                singletons = [{x} for x in t]
                assert tuple(next(iter(s)) for s in singletons) == t
                dense += 1
            size = n**(k-1)
            initial = {x: sum(t[0] == x for t in baseline) for x in range(n)}
            for lost, gained in product(baseline, outside):
                counts = initial.copy()
                counts[lost[0]] -= 1
                counts[gained[0]] += 1
                assert sum(counts.values()) == len(baseline)
                assert sorted(counts.values()) != sorted(initial.values())
                assert {i for i in counts if 2*counts[i] > size} == set(range(n//2))
                lists += 1
    return incidence, dense, lists


def check_every_list_length():
    # A single fixed FO test for each arity: R is comparable with the diagonal.
    checked = 0
    for n, k in product(range(2, 5), range(2, 5)):
        entries = list(product(range(n), repeat=k))
        diag = {(x,)*k for x in range(n)}
        order = sorted(entries, key=lambda t: (t not in diag, t))

        def comparable(relation):
            return relation <= diag or diag <= relation

        for m in range(1, len(entries)):
            initial = set(order[:m])
            variant = set(order[1:m]) | {order[-1]}
            assert len(initial) == len(variant) == m
            assert len(initial & variant) == m-1
            assert comparable(initial) and not comparable(variant)
            cutoff = order[m-1]
            below = [set(range(x)) for x in cutoff]
            eq = [{x} for x in cutoff]

            def decode(t):
                if (t in diag) != (cutoff in diag):
                    return t in diag
                for value, same, smaller in zip(t, eq, below):
                    if value not in same:
                        return value in smaller
                return True

            decoded = {t for t in entries if decode(t)}
            assert decoded == initial
            assert (decoded - {order[0]}) | {order[-1]} == variant
            checked += 1
    return checked


def check_rank_and_height_examples():
    tests = 0
    for depth in range(1, 9):
        length = (1 << depth)-1
        masks = [sum(1 << cut for cut in range(j+1, length+1)) for j in range(length)]
        if depth <= 4:
            assert tree_rank(length+1, masks) == depth
        def descend(lo, hi, left):
            if not left:
                assert hi == lo
                return
            mid = (lo+hi)//2
            assert all(bool(masks[mid] & (1 << cut)) == (cut > mid)
                       for cut in range(lo, hi+1))
            descend(lo, mid, left-1)
            descend(mid+1, hi, left-1)
        descend(0, length, depth)
        for i, j in combinations(range(length), 2):
            assert (masks[j] & ~masks[i]) == 0
        tests += 1
    return tests


def check_shared_queries():
    # A6 with ternary input, an old two-element prefix, a newly added 2,
    # and a binary slice. Reuse an actual, nonidentity encoding of that
    # binary structure for all choices of the query mark.
    cases = 0
    for bits in range(256):
        old = {(x, y, z) for x, y, z in product(range(2), repeat=3)
               if bits >> (4*x + 2*y + z) & 1}
        for pattern in range(16):
            slice_pairs = {(x, z) for x, z in product(range(2), repeat=2)
                           if pattern >> (2*x+z) & 1}
            full = old | {(x, 2, z) for x, z in slice_pairs}
            # Each old tuple gets a distinct vertex with binary projection links.
            domains = {"prior-tuples": sorted(old), "real": [2, 0, 1]}
            projected = [("role-"+str(j), "prior-tuples", "real",
                          [(t, t[j]) for t in old]) for j in range(3)]
            graph, tags, number = tagged_host(
                domains, projected + [("slice", "real", "real", sorted(slice_pairs))],
                [], set())
            points = [number["real", x] for x in range(3)]
            tuples = tags.get(("base", "prior-tuples"), set())
            lifted = {tuple(next(z for z in points
                                 if read_predicate(graph, tags, "role-"+str(j), t, z))
                            for j in range(3)) for t in tuples}
            lifted.update((x, points[2], z) for x, z in product(points, repeat=2)
                          if read_predicate(graph, tags, "slice", x, z))
            assert lifted == {tuple(points[v] for v in t) for t in full}
            for marked in subsets(range(3)):
                mark = {points[x] for x in marked}
                expected = {x for x, y, z in full if y in marked and z not in marked}
                actual = {x for x, y, z in lifted if y in mark and z not in mark}
                assert {points[v] for v in expected} == actual
                cases += 1
    # Exponents before an arbitrarily small positive slack.
    preprocess, query, query_count = 2, 1, 1
    all_prefixes = 1 + max(preprocess, query + query_count)
    previous = 0
    for a in range(2, 101):
        materialize = 1 + max(2, a-1)
        recurse = 1 + previous if a > 2 else 0
        previous = max(all_prefixes, materialize, recurse, a)
        assert previous == a+1 and 2*previous <= 3*a
    return cases


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("A1/A2/A4 clusters, deletions, distance identities", check_geometry())
    print("A2 signed local and distant witness queries", check_localization())
    print("A3 decision-tree trace codes", check_trace_codes())
    print("A5 partial equivalences and interval tests", check_representatives())
    print("A6 ordered tables and prefix entries", check_slices())
    print("A6 shared graph queries", check_shared_queries())
    print("B1/B5 graphs recovered and directed selections", check_grids())
    print("B2 bounded minimal separator tests", check_short_separators())
    print("B3 increasing forests and core decompositions", check_tree_reducts())
    print("B4 graphs, fiber points and greedy selections", check_fibers())
    print("C1 permutations", check_permutation_selectors())
    print("C2/C3 refined divisions and mergers", check_refinements(),
          "star-on-odds sizes", check_star_on_odds())
    print("C4 contraction words, queries, early partners", check_words())
    print("D1 induced power entries", check_partite_power())
    print("D2 guard tests and reference-row matrices", check_directional_patterns())
    print("D4 lifted hosts and matched edges", check_leaf_lift())
    print("D5/A8 incidence, dense positions, list perturbations", check_incidence_and_limits(),
          "all nontrivial lengths", check_every_list_length())
    print("initial-segment examples", check_rank_and_height_examples())
    print("S support partitions and majority counts", check_support_and_majorities())
    print("S ternary profile tests and ranks", check_ternary_profiles(),
          "four-argument lists", check_four_ary_profiles())
    print("S component contact cases", check_contacts())
    print("S orders of both exhibited minors", check_minor_examples())
    print("S ordered four-argument queries", check_graph_decoder(),
          "binary relations, simple graphs preserved", check_simple_graph_output())
    print("S pairs of the complete Gaifman graph", check_gaifman_loss())
    print("S ternary tables by first passing description", check_local_search())
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
