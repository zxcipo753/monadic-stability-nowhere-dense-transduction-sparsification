"""Finite checks for Sparsification of Monadically Stable Graph Classes
by First-Order Transductions.

Run with OMP_NUM_THREADS=1 python3 -IB -W error verify.py.
Only the Python standard library is needed. The checks exercise specific
identities and finite examples. The general bounds are proved in the paper.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def choose_bits(mask):
    return [j for j in range(mask.bit_length()) if mask & (1 << j)]


def all_ladders(rows, width, size):
    """Independent direct test using all ordered choices on both sides."""
    return {
        (xs, ys)
        for xs in permutations(range(len(rows)), size)
        for ys in permutations(range(width), size)
        if all(((rows[x] >> y) & 1) == (i <= j)
               for i, x in enumerate(xs) for j, y in enumerate(ys))
    }


def height_one(rows):
    return all(a == b or not (a & b) for a, b in combinations(rows, 2))


def height_at_most_two(rows, width):
    # For each ordered triple of rows, columns 100, 110 and 111 are
    # disjoint categories. One column of each type is necessary and sufficient.
    assert all(0 <= r < (1 << width) for r in rows)
    return not any((a & ~b & ~c) and (a & b & ~c) and (a & b & c)
                   for a, b, c in permutations(rows, 3))


def test_ladders():
    counts = [0] * 4
    for rows in product(range(8), repeat=3):
        ranks = [bool(all_ladders(rows, 3, s)) for s in (1, 2, 3)]
        assert ranks == sorted(ranks, reverse=True)
        h = sum(ranks)
        counts[h] += 1
        assert height_one(rows) == (h <= 1)
        assert height_at_most_two(rows, 3) == (h <= 2)
        if h <= 1:
            blocks = [(tuple(i for i, a in enumerate(rows) if a == b), b)
                      for b in set(rows) if b]
            assert all(not (set(l) & set(ll)) and not (r & rr)
                       for (l, r), (ll, rr) in combinations(blocks, 2))
            assert all(any(i in l and r & (1 << j) for l, r in blocks)
                       == bool(rows[i] & (1 << j))
                       for i, j in product(range(3), repeat=2))
    assert counts == [1, 127, 348, 36]
    assert all_ladders(tuple(32 - (1 << i) for i in range(5)), 5, 5)

    # Hitting every old maximum pattern can create a different one.
    before = (0b011, 0b010)
    toggle = (0b001, 0b100)
    after = tuple(a ^ b for a, b in zip(before, toggle))
    old = all_ladders(before, 3, 2)
    new = all_ladders(after, 3, 2)
    assert len(old) == len(new) == 1 and old.isdisjoint(new)
    assert all(any(toggle[i] & (1 << j) for i in xs for j in ys)
               for xs, ys in old)
    # Two labels can cover the same entry, even with C4-free incidences.
    rectangles = [({0, 1}, {0}), ({0}, {0, 1})]
    hits = sum(0 in a and 0 in b for a, b in rectangles)
    assert bool(hits) and hits % 2 == 0
    print("PASS  direct 3x3 counts", counts, "and fresh-ladder/overlap controls")


def c4_free(stars):
    return all(len(a & b) <= 1 for a, b in combinations(stars, 2))


def test_crowns():
    for k in range(3, 10):
        vertices = range(3 * k)
        rows = [{y for y in vertices if x != y and x // k == y // k}
                for x in vertices]
        pred = [set() for _ in vertices]
        left, right = [], []
        for mark in range(0, 3 * k, k):
            a = {x for x in vertices if rows[mark] & rows[x]}
            b = set().union(*(rows[x] for x in a))
            left.append(a)
            right.append(b)
            for x in a:
                pred[x].update(b)
        assert c4_free(left) and c4_free(right)
        assert not c4_free(left + left) and not c4_free(right + right)
        holes = [r ^ p for r, p in zip(rows, pred)]
        assert holes == [{i} for i in vertices]
        masks = tuple(sum(1 << y for y in r) for r in rows)
        assert not height_one(masks) and height_at_most_two(masks, len(rows))
        assert height_one(tuple(1 << i for i in vertices))
        assert all((p ^ h) == r and not (h ^ {i})
                   for i, (p, h, r) in enumerate(zip(pred, holes, rows)))
    print("PASS  seven crown sizes, heights (2, 1, 0), duplicate hubs rejected")


def twin_reduced_components(rows, width):
    left = sorted(set(rows) - {0})
    columns = sorted({tuple(i for i, a in enumerate(left) if a & (1 << j))
                      for j in range(width)} - {()})
    rights = {i: {j for j, c in enumerate(columns) if i in c}
              for i in range(len(left))}
    remaining = set(rights)
    while remaining:
        part = {min(remaining)}
        while True:
            nbr = set().union(*(rights[i] for i in part))
            closure = {i for i in remaining if rights[i] & nbr}
            if closure == part:
                break
            part = closure
        remaining -= part
        yield [rights[i] for i in sorted(part)], nbr


def test_height_two_split():
    valid = dense = 0
    for rows in product(range(16), repeat=4):
        if height_at_most_two(rows, 4):
            valid += 1
            for sets, cols in twin_reduced_components(rows, 4):
                if not c4_free(sets):
                    dense += 1
                    holes = [cols - s for s in sets]
                    assert all(len(h) <= 1 for h in holes)
                    assert sum(map(len, holes)) == len(set().union(*holes))
    assert (valid, dense) == (35872, 2688)
    print("PASS  all 65536 matrices of size 4x4,", valid,
          "of height <= 2,", dense, "dense reduced components")


def depth_model(adj, centers, parts, pairs, radius):
    assert len(centers) == len(parts)
    assert sum(map(len, parts)) == len(set().union(*parts))
    for center, part in zip(centers, parts):
        assert center in part
        reached = {center}
        for _ in range(radius):
            reached |= part & set().union(*(adj[x] for x in reached))
        assert reached == part
    return all(any(adj[u] & parts[j] for u in parts[i]) for i, j in pairs)


def test_joint_minors():
    n = 9
    hubs = list(range(2 * n))
    rows = [{(i, j) for j in range(n)} for i in range(n)]
    cols = [{(i, j) for i in range(n)} for j in range(n)]
    assert c4_free(rows + cols)
    assert all(len(set().union(*family)) == sum(map(len, family)) == n * n
               for family in (rows, cols))
    adj = defaultdict(set)
    for h, cells in enumerate(rows + cols):
        for cell in cells:
            adj[h].add(cell)
            adj[cell].add(h)
    parts = [s | {i} for i, s in enumerate(rows)] + [{j + n} for j in range(n)]
    pairs = list(product(range(n), range(n, 2 * n)))
    assert depth_model(adj, hubs, parts, pairs, 1)
    merged = [parts[i] | parts[n + i] for i in range(n)]
    assert depth_model(adj, hubs[:n], merged, combinations(range(n), 2), 2)
    adj[n].remove((0, 0))
    adj[0, 0].remove(n)
    assert not depth_model(adj, hubs, parts, pairs, 1)
    print("PASS  joint K(9,9) at depth 1, K9 at depth 2, missing contact detected")


def test_words_and_density():
    d, girth = 3, 9
    words = [()]
    layer = [()]
    for _ in range(girth):
        layer = [w + (i,) for w in layer for i in range(d) if w[-1:] != (i,)]
        words.extend(layer)
    assert len(words) == 1 + d * (pow(2, girth) - 1)

    def move(w, letter):
        if w[-1:] == (letter,):
            return w[:-1]
        return w + (letter,) if len(w) < girth else w

    for w in words:
        assert all(move(move(w, i), i) == w for i in range(d))
        image = ()
        for i in w:
            image = move(image, i)
        assert image == w

    # 7 points and 7 translates of a (7,3,1) difference set.
    left = [{i} for i in range(7)]
    right = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    assert c4_free(right)
    edges = [(i, j) for i in range(7) for j in range(7) if left[i] & right[j]]
    assert len(edges) == 21
    observed = Counter()
    for colors in product(range(3), repeat=7):
        private_l, private_r, shared = (
            {z for z, c in enumerate(colors) if c == v} for v in range(3)
        )
        keep = [(i, j) for i, j in edges if not left[i] & private_r
                and not right[j] & private_l
                and left[i] & shared == right[j] & shared]
        assert len(keep) <= len(left) + len(right)
        for i, j in keep:
            assert left[i] & right[j] == left[i] & shared
            observed[i, j] += 1
    assert all(observed[i, j] == pow(3, 7 - len(left[i] | right[j]))
               for i, j in edges)
    print("PASS  1534 reduced words and all 2187 label colorings on 21 edges")


def test_majorities():
    # Enumerate rows with at most one exception, then filter by columns.
    choices = [row for row in product((0, 1), repeat=5) if sum(row) in (0, 1, 4, 5)]
    assert len(choices) == 12
    ok = 0
    for matrix in product(choices, repeat=5):
        cols = list(map(sum, zip(*matrix)))
        if all(z in (0, 1, 4, 5) for z in cols):
            ok += 1
            by_rows = sum(sum(r) >= 4 for r in matrix)
            by_cols = sum(z >= 4 for z in cols)
            assert (by_rows >= 4 and by_cols >= 4) or (by_rows <= 1 and by_cols <= 1)
    assert ok == 5712
    for loss in range(1, 1001):
        # The least prohibited exceptional count with the least majority size
        # just above the bound in Section 3 already contradicts (2).
        majority = pow(loss, 2) + loss + 1
        exceptions = loss + 1
        assert exceptions * majority - loss * (exceptions + majority) == 1
        # Keeping 2L+1 of the good children under simultaneous tests.
        n = 2 * (pow(loss, 2) + loss) + 1
        assert n - 2 * loss >= 2 * loss + 1 and n > 4 * loss
    print("PASS  248832 row-admissible 5x5 arrays,", ok,
          "also column-admissible, 1000 threshold checks")


def alternating_arm(first, length, tags):
    # Tag 0 is A, tag 1 is B. Each path leaves the corner on the first move.
    return tuple(((first + j) % 2, tags[j]) for j in range(length))


def quadrant_edges(horizontal, vertical):
    """Local equalities forced by (6) in one quadrant, without telescoping.

    At positive distance the previous map fixes the point by idempotence.
    Thus only the next letter can move it, unless both maps fix it.
    The two axes at distance zero have *both* maps active, with known tag.
    """
    width, height = len(horizontal), len(vertical)
    a = 2 * horizontal[0][0] - 1
    b = 2 * vertical[0][0] - 1
    links = []
    for i in range(width + 1):
        for j in range(height + 1):
            if i + j > 0:
                cell = (a * i, b * j)
                if i < width:
                    tag_conflict = (horizontal[i][1] == 0 if j == 0 else
                                    j == height or horizontal[i] != vertical[j])
                    if tag_conflict:
                        links.append((cell, (a * (i + 1), b * j)))
                if j < height:
                    tag_conflict = (vertical[j][1] == 1 if i == 0 else
                                    i == width or vertical[j] != horizontal[i])
                    if tag_conflict:
                        links.append((cell, (a * i, b * (j + 1))))
    return links


def test_comparison():
    # Unroll the two possible alternating paths out of each endpoint. The
    # unrolled diagrams have fewer coincidences than the original maps.
    def arms(first, tag):
        return [alternating_arm(first, length, (tag,) + tail)
                for length in range(1, 5)
                for tail in product((0, 1), repeat=length - 1)]

    left0, left1 = arms(0, 0), arms(1, 0)
    right0, right1 = arms(0, 1), arms(1, 1)
    table = {(a, b): quadrant_edges(a, b) for a in left0 + left1
             for b in right0 + right1}
    trials = 0
    for a, b, c, d in product(left0, left1, right0, right1):
        equal = defaultdict(list)
        for key in ((a, c), (a, d), (b, c), (b, d)):
            for u, v in table[key]:
                equal[u].append(v)
                equal[v].append(u)
        reached = {(-1, 0)}
        stack = list(reached)
        while stack:
            cell = stack.pop()
            for other in equal[cell]:
                if other not in reached:
                    reached.add(other)
                    stack.append(other)
        assert {(1, 0), (0, 1), (0, -1)} <= reached
        assert (0, 0) not in reached
        trials += 1
    assert trials == pow(15, 4)

    # Check (9) index by index and (10) as an integer coefficient identity.
    # Subtract the common terminal value, so z[n]=0 after the cut.
    for cut in range(1, 65):
        terms = Counter()
        for n in range(1, cut + 1):
            for s in (0, 1):
                t = (s + n - 1) % 2
                path = [(s + step) % 2 for step in range(n + 2)]
                for k in range(1, n + 1):
                    ell = n + 1 - k
                    assert (s + k) % 2 == (t + ell) % 2
                    assert (s + n - k) % 2 == (t + n - ell) % 2
                    assert path[k - 1] == path[k + 1]
                    assert path[:k] + path[k + 2:] == path[:n]
            for k in range(1, n + 1):
                terms[n, k] += pow(-1, n - k)
                if n + 2 <= cut:
                    terms[n + 2, k] -= pow(-1, n - k)
            terms[n, n] -= 1
            if n + 1 <= cut:
                terms[n + 1, n] += 1
        assert all(value == 0 for value in terms.values())
    print("PASS  all", trials, "four-arm projection diagrams through length 4,"
          " alternating coefficients through 64")


def test_decoder():
    # An explicit hierarchy with two raised levels on both sides. The original
    # simple graph is complete between groups, with a matching in each group.
    # Every row/column list below uses distinct vertices or distinct profiles.
    n, loss = 25, 3
    assert n > max(2 * (pow(loss, 2) + loss), 4 * loss, 3 * loss + 2, 4 * loss)
    sizes = [n * n, n + 1, 1]
    groups = [range(i * n, (i + 1) * n) for i in range(n)]
    transversal = range(0, n * n, n)
    members = [groups + [transversal], [range(n)]]

    def original(x, y):
        g, a = divmod(x, n)
        h, b = divmod(y, n)
        return int(g != h or (a ^ 1) == b)

    # A full depth-3 decision tree is impossible. After an initial zero
    # answer the candidates are in one group, in which a further split
    # leaves at most one candidate on the one branch. Also, in a ladder
    # of size 4 the first column would force rows 2,3,4 into a single group.
    # Columns 2,3 miss row 4, so row 2 could not see both.
    for y in range(sizes[0]):
        zeros = {x for x in range(sizes[0]) if not original(x, y)}
        assert zeros <= set(groups[y // n])
        assert sum(original(x, y) for x in groups[y // n]) <= 1
    witness_x, witness_y = (n, 0, n - 1), (2, 1, 2 * n)
    assert all(original(x, y) == (i <= j) for i, x in enumerate(witness_x)
               for j, y in enumerate(witness_y))

    # Exhaust the possibilities for an N-list by group counts. In a group
    # with k selected rows the unmatched column sees k zeros. Each other
    # column sees k or k-1 zeros. At both admissible extremes of k, every
    # admissible column in that group has the same majority as the unmatched
    # one. At most one group is heavy. The displayed lists witness every
    # possible profile, including all ones.
    for k in range(n + 1):
        if min(k, n - k) <= loss:
            for zeros in {k, max(0, k - 1)}:
                if min(zeros, n - zeros) <= loss:
                    assert (2 * k > n) == (2 * zeros > n)
    assert 2 * (n - loss) > n

    def vote(values):
        total = sum(values)
        assert min(total, n - total) <= loss
        return int(2 * total > n)

    relation = {}
    for i in range(3):
        for j in range(3):
            block = []
            for x in range(sizes[i]):
                row = []
                for y in range(sizes[j]):
                    values = []
                    if i == j == 0:
                        values.append(original(x, y))
                    if i:
                        values.append(vote(relation[i - 1, j][u][y]
                                           for u in members[i - 1][x]))
                    if j:
                        values.append(vote(relation[i, j - 1][x][v]
                                           for v in members[j - 1][y]))
                    assert len(set(values)) == 1
                    row.append(values[0])
                block.append(tuple(row))
            relation[i, j] = tuple(block)
    for i in range(3):
        assert len(set(relation[i, 0])) == sizes[i]
        assert len(set(zip(*relation[0, i]))) == sizes[i]
    assert all(relation[1, 0][i][y] == (i != y // n)
               for i in range(n + 1) for y in range(n * n))
    assert all(relation[0, 1][y][i] == (i != y // n)
               for i in range(n + 1) for y in range(n * n))
    # Exhaust every second-level witness up to permutation on both sides.
    second_level = list(combinations(range(n + 1), n))
    assert len(second_level) == n + 1
    for indices in second_level:
        assert all(vote(relation[1, 0][u][y] for u in indices)
                   for y in range(n * n))
        assert all(vote(relation[0, 1][x][v] for v in indices)
                   for x in range(n * n))
    assert sizes[2] < n
    assert all(not relation[0, 0][x][x] for x in range(sizes[0]))

    # Implement one example of the error encoder in (11) and Section 7.
    # All noninitial levels predict one. At (0,0) test the two absent links
    # to level one and the relation between those level-one vertices.
    def initial_prediction(matrix):
        row_gaps = [choose_bits(sum((1 - bit) << j for j, bit in enumerate(row)))
                    for row in matrix[0, 1]]
        col_gaps = [[a for a, row in enumerate(matrix[1, 0]) if not row[y]]
                    for y in range(sizes[0])]
        assert all(len(g) == 1 for g in row_gaps + col_gaps)
        return tuple(tuple(int(any(matrix[1, 1][a][b] for a in ys for b in xs))
                           for ys in col_gaps) for xs in row_gaps)

    def guess(matrix, i, j):
        if (i, j) == (0, 0):
            return initial_prediction(matrix)
        return ((1,) * sizes[j],) * sizes[i]

    adj = {("O", v): set() for v in range(sizes[0])}
    adj.update({(tag, i, v): set() for tag in ("X", "Y")
                for i, count in enumerate(sizes) for v in range(count)})
    assert len(adj) == sizes[0] + 2 * sum(sizes)

    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for v in range(sizes[0]):
        link(("O", v), ("X", 0, v))
        link(("O", v), ("Y", 0, v))
    errors = {}
    for (i, j), block in relation.items():
        prediction = guess(relation, i, j)
        errors[i, j] = 0
        for x, row in enumerate(block):
            for y, bit in enumerate(row):
                if bit ^ prediction[x][y]:
                    errors[i, j] += 1
                    link(("X", i, x), ("Y", j, y))
    assert errors[0, 0] == n * (n - 1)
    assert errors[1, 1] == n and errors[0, 1] == errors[1, 0] == n * n
    assert sum(errors.values()) == n * (n - 1) + n + 2 * n * n

    # Use only tagged adjacency and the fixed formulas for decoding.
    recovered = {}
    for i, j in sorted(relation, key=sum, reverse=True):
        p = guess(recovered, i, j)
        recovered[i, j] = tuple(
            tuple(bit ^ int(("Y", j, y) in adj["X", i, x])
                  for y, bit in enumerate(row))
            for x, row in enumerate(p)
        )
    assert recovered == relation
    partners = [dict((a, k) for a, level, k in adj["O", v] if level == 0)
                for v in range(sizes[0])]
    assert all(recovered[0, 0][p["X"]][q["Y"]] == original(x, y)
               for x, p in enumerate(partners) for y, q in enumerate(partners))

    # Count all triples of common neighbors across the combined host.
    triples = Counter(frozenset(t) for neighbors in adj.values()
                      for t in combinations(neighbors, 3))
    assert max(triples.values()) < 3
    print("PASS  two raised levels, all nine relations,",
          pow(sizes[0], 2), "ordered pairs decoded, joint K(3,3) exclusion")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires active assertions")
    test_ladders()
    test_crowns()
    test_height_two_split()
    test_joint_minors()
    test_words_and_density()
    test_majorities()
    test_comparison()
    test_decoder()
    print("PASS  all 8 finite test groups. No skipped checks.")
