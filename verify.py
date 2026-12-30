"""Finite examples for constructive sparsification of relational structures.

The checks use only the Python standard library. They exercise specific
presentations, graph witnesses and decoders, without implementing the
general logical compiler.
"""

from functools import lru_cache
from itertools import combinations, product


def partitions(total, largest):
    """Enumerate partitions in nonincreasing order with bounded parts."""
    if total == 0:
        yield ()
    for first in range(min(total, largest), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def check_support_and_majorities():
    # In the absence of a group determining the point by itself, split
    # whole groups into two collections, both of determining size.
    tested = 0
    for t in range(1, 7):
        for sizes in partitions(3 * t, t - 1):
            prefix = 0
            for size in sizes:
                prefix += size
                if prefix >= t:
                    break
            assert t <= prefix <= 2 * t - 2
            assert sum(sizes) - prefix >= t
            tested += 1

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
        key = entry[:axis] + entry[axis + 1 :]
        masks[key] = masks.get(key, 0) | (1 << entry[axis])
    return tree_rank(sizes[axis], masks.values())


def check_ternary_profiles():
    # Elements are (group, index), coded as group*k+index.
    # For each test with any true answers the column is one group minus
    # one element. This excludes a 3-ladder and gives row rank at most 2.
    k, limit, d = 17, 2, 2
    assert k % 2 and k > max(
        3 * (2 * limit + 1),
        4 * limit,
        2 * (limit**2 + limit),
        d * limit + 2,
        2 ** (d + 1) * limit,
    )
    axes = range(3)
    tables = {}
    ranks = {}
    tests = 0
    for mask in sorted(range(8), key=lambda n: bin(n).count("1")):
        sizes = tuple(2 if mask & (1 << i) else 2 * k for i in axes)
        current = set()
        for entry in product(*(range(n) for n in sizes)):
            if not mask:
                bit = len({v // k for v in entry}) == 1 and sum(entry) % k != 0
            else:
                outcomes = []
                for i in axes:
                    if not mask & (1 << i):
                        continue
                    old = tables[mask ^ (1 << i)]
                    group = entry[i]
                    votes = sum(
                        entry[:i] + (group * k + j,) + entry[i + 1 :] in old
                        for j in range(k)
                    )
                    assert min(votes, k - votes) <= limit
                    outcomes.append(votes > k // 2)
                    tests += 1
                assert len(set(outcomes)) == 1
                bit = outcomes[0]
                groups = {
                    v if mask & (1 << i) else v // k
                    for i, v in enumerate(entry)
                }
                assert bit == (len(groups) == 1)
            if bit:
                current.add(entry)
        tables[mask] = current
        ranks[mask] = tuple(rank_at(current, sizes, i) for i in axes)
        assert all(
            rank <= d - bool(mask & (1 << i))
            for i, rank in enumerate(ranks[mask])
        )
        if mask:
            assert sum(ranks[mask]) < sum(ranks[0])
    assert ranks[0] == (2, 2, 2)
    assert ranks[7] == (1, 1, 1)
    return tests, ranks[0], ranks[7]


def check_four_ary_profiles():
    # R(x,g,y,z) selects group g except for residue -(y+z) modulo k.
    # All tests with the same column give identical votes.
    k, limit = 17, 2
    columns = {
        (g, frozenset(x for x in range(2 * k)
                      if x // k == g and (x + y + z) % k != 0))
        for g, y, z in product(range(2), range(k), range(k))
    }
    assert len(columns) == 2 * k
    count = 0
    for group in range(2):
        base = {group * k + i for i in range(k)}
        other = set(range(2 * k)) - base
        # Try the full group and every replacement of one member by an
        # outsider. Order does not affect the majority of a list.
        lists = [base] + [(base - {x}) | {u} for x, u in product(base, other)]
        for members in lists:
            assert len(members) == k
            for g, column in columns:
                votes = len(members & column)
                assert min(votes, k - votes) <= limit
                assert (votes > k // 2) == (g == group)
            count += 1
    return count


def components(adj, base):
    """Components off a base and their entire neighborhoods in that base."""
    unseen = set(adj) - base
    result = []
    while unseen:
        start = unseen.pop()
        part = {start}
        frontier = [start]
        while frontier:
            more = adj[frontier.pop()] & unseen
            unseen.difference_update(more)
            part.update(more)
            frontier.extend(more)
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
    # Two branch points, repeated leaves and a path of length two.
    yield simple_graph(
        8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (1, 6), (6, 7)]
    )


def other_stream_allowed(u, w, n, s, vn):
    # Neighbors in N cannot lie in both u and w. If w misses N, it must
    # lie in a different off-N component from the tested copy s.
    return w != u and not (w & vn) and (bool(w & n) or not (w & s))


def check_contact_hypotheses():
    # Off M = {0}, let u = {1}, w = {2} and take the off-N component
    # containing 0. The last two examples each violate one condition.
    for edges, n, allowed in [
        ([(0, 1)], {1, 2}, True),
        ([(0, 1), (0, 2)], {1, 2}, False),
        ([(0, 1), (0, 2)], {1}, False),
    ]:
        graph = simple_graph(3, edges)
        left = components(graph, {0})
        u, um = next(pair for pair in left if 1 in pair[0])
        w, _ = next(pair for pair in left if 2 in pair[0])
        v, vn = next(pair for pair in components(graph, n) if 0 in pair[0])
        assert u & n and um & v and vn & u
        assert other_stream_allowed(u, w, n, v, vn) == allowed


def check_contacts():
    # Equal boundary is necessary for copies. Allow all components with
    # that boundary as candidates, subject to the indicated hypotheses.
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
                            if not other_stream_allowed(u, w, n, s, vn):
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


def path_sentence(graph, order, radius):
    """Try each choice of centers and two paths per connecting edge."""
    def paths(path):
        yield path
        if len(path) <= radius:
            for v in graph[path[-1]]:
                if v not in path:
                    yield from paths(path + (v,))

    options = {v: list(paths((v,))) for v in graph}
    pairs = list(combinations(range(order), 2))

    def extend(centers, branches, index):
        if index == len(pairs):
            check_branch_sets(graph, branches, centers, radius)
            return True
        i, j = pairs[index]
        for p, q in product(options[centers[i]], options[centers[j]]):
            if q[-1] not in graph[p[-1]]:
                continue
            trial = branches.copy()
            trial[i] = branches[i].union(p)
            trial[j] = branches[j].union(q)
            if any(trial[a] & trial[b] for a, b in pairs):
                continue
            if extend(centers, trial, index + 1):
                return True
        return False

    return any(extend(centers, [{v} for v in centers], 0)
               for centers in combinations(graph, order))


def check_path_sentence():
    # On a cycle a triangle minor fits exactly when its three branches
    # can cover the cycle with at most 2r+1 vertices per branch.
    for n in (3, 4, 9, 10):
        cycle = simple_graph(n, [(v, (v + 1) % n) for v in range(n)])
        for radius in range(3):
            assert path_sentence(cycle, 3, radius) == (n <= 6 * radius + 3)
    star = simple_graph(4, [(0, 1), (0, 2), (0, 3)])
    assert not path_sentence(star, 3, 1)
    assert path_sentence(simple_graph(4, combinations(range(4), 2)), 4, 0)


def check_minor_examples():
    m = 9
    # One vertex for each unordered triple including a fixed last element.
    # Keep only the edges needed for the minor.
    edges = []
    branches = [{i} for i in range(m)]
    triples = list(combinations(range(m), 2))
    for idx, (i, j) in enumerate(triples, start=m + 1):
        edges.extend(((idx, i), (idx, j), (idx, m)))
        branches[i].add(idx)
    graph = simple_graph(m + 1 + len(triples), edges)
    check_branch_sets(graph, branches, range(m), 1)
    # Row and column stars on a common set of cells.
    edges = []
    branches = [{i, i + m} for i in range(m)]
    for i, j in product(range(m), repeat=2):
        cell = 2 * m + m * i + j
        branches[i].add(cell)
        edges.extend(((i, cell), (m + j, cell)))
    check_branch_sets(simple_graph(2 * m + m * m, edges), branches, range(m), 2)
    return m


def tagged_host(domains, predicates, unary, nullary, index_tag=0):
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
    marker = vertex(("marker", index_tag))
    for bit in nullary:
        tags["flag", bit] = {marker}
    return graph, tags, number


def read_predicate(graph, tags, name, x, y):
    left = graph[x] & tags.get(("L", name), set())
    right = graph[y] & tags.get(("R", name), set())
    return any(graph[u] & right for u in left)


def check_simple_graph_output():
    # Each ordered pair has a private three-step walk. Vary only the
    # left marks on this fixed host to realize every binary test.
    n = 3
    pairs = list(product(range(n), repeat=2))
    left = range(n, n + len(pairs))
    right = range(left.stop, left.stop + len(pairs))
    edges = []
    for (x, y), lft, rgt in zip(pairs, left, right):
        edges.extend([(x, lft), (lft, rgt), (rgt, y)])
    host = simple_graph(right.stop, edges)
    simple = 0
    for bits in range(1 << len(pairs)):
        marks = {
            ("L", "D"): {v for i, v in enumerate(left) if bits & (1 << i)},
            ("R", "D"): set(right),
        }
        raw = {(x, y) for x, y in pairs if read_predicate(host, marks, "D", x, y)}
        assert raw == {pair for i, pair in enumerate(pairs) if bits & (1 << i)}
        wrapped = {(x, y) for x, y in raw if x != y and (y, x) in raw}
        assert all(x != y and (y, x) in wrapped for x, y in wrapped)
        for x, y in combinations(range(n), 2):
            required = (1 << (n * x + y)) | (1 << (n * y + x))
            assert ((x, y) in wrapped) == (bits & required == required)
        if all(x != y and (y, x) in raw for x, y in raw):
            assert wrapped == raw
            simple += 1
    assert simple == 8
    return 1 << len(pairs), simple


def check_graph_decoder():
    # A small pair domain (a function graph), its two projections and
    # a group quotient encode an ordered relation of arity four.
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
    assert all(
        u not in graph[u] and all(u in graph[v] for v in graph[u])
        for u in graph
    )
    vertices = [ids["O", i] for i in real]
    members = {
        u: {
            v for v in tags["base", "P"]
            if read_predicate(graph, tags, "group", u, v)
        }
        for u in vertices
    }
    assert all(len(s) == 1 for s in members.values())
    lookup = {}
    for i, j in product(real, repeat=2):
        x, y = vertices[i], vertices[j]
        lookup[x, y] = {
            v for v in tags["base", "Z"]
            if read_predicate(graph, tags, "first", v, x)
            and read_predicate(graph, tags, "second", v, y)
        }
        assert len(lookup[x, y]) <= 1
        assert read_predicate(graph, tags, "loop", x, y) == (i == j and i % 2 == 0)

    def decode(a, b, c, d):
        pairs = lookup[a, b]
        if pairs:
            selected = bool(pairs & tags["unary", "selected"])
            return selected == (members[c] == members[d])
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
    assert all(
        (x == y or (x, y) in first_two) == (groups[x] == groups[y])
        for x, y in product(real, repeat=2)
    )
    return len(pairs)


def check_local_search():
    # Three candidate descriptions for one ternary symbol.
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
            if any(
                all((p, z) in pairing for p, z in product(rows, cols))
                for rows in combinations(prefixes, bound)
                for cols in combinations(range(n), bound)
            ):
                continue
            domain = {"O": list(range(n)), "P": sorted(prefixes), "T": sorted(true)}
            predicates = [
                ("left", "P", "O", [(p, p[0]) for p in prefixes]),
                ("right", "P", "O", [(p, p[1]) for p in prefixes]),
                ("prefix", "T", "P", [(t, t[:2]) for t in true]),
                ("last", "T", "O", [(t, t[2]) for t in true]),
            ]
            graph, tags, ids = tagged_host(
                domain, predicates, [], set(), index_tag=branch
            )
            assert len(tags["marker", branch]) == 1
            assert all(not graph[v] for v in tags["marker", branch])

            def project(key, v, role):
                values = [
                    u for u in tags.get(("base", role), ())
                    if read_predicate(graph, tags, key, v, u)
                ]
                assert len(values) == 1
                return values[0]

            recovered = set()
            for t in tags.get(("base", "T"), ()):
                p = project("prefix", t, "P")
                first = project("left", p, "O")
                second = project("right", p, "O")
                last = project("last", t, "O")
                recovered.add((first, second, last))
            assert recovered == {tuple(ids["O", v] for v in t) for t in true}
            chosen[branch] += 1
            break
        else:
            raise AssertionError("no local witness")
    assert sum(chosen) == 2 ** len(triples)
    assert chosen == [1, 140, 115]
    return tuple(chosen)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print("support partitions and majority counts", check_support_and_majorities())
    print("ternary profile tests and ranks", check_ternary_profiles())
    print("four-ary profile presentations", check_four_ary_profiles())
    check_contact_hypotheses()
    print("component contact cases", check_contacts())
    check_path_sentence()
    print("orders of both exhibited minors", check_minor_examples())
    print("binary tests and preserved simple graphs", check_simple_graph_output())
    print("ordered four-argument queries", check_graph_decoder())
    print("pairs of the complete Gaifman graph", check_gaifman_loss())
    print("ternary tables by first passing description", check_local_search())
    print("All finite checks passed.")


if __name__ == "__main__":
    main()

