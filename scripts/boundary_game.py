"""Enumerate the eleven terminal games and construct their strategy trees.

A word uses two bits per colour, in cyclic order and lowest position first.
A key is a tuple of dihedral representatives, sorted within each length.
The four colour names may then be permuted globally. All data produced by
this module is checked again in the formal proof.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations


# Shape, number of improper orbits, number of leaves in the chosen order.
SIZES = {
    (5,): (1, 2),
    (6,): (4, 8),
    (5, 5): (50, 141),
    (7,): (7, 14),
    (5, 6): (175, 571),
    (5, 5, 5): (825, 4143),
    (8,): (10, 20),
    (5, 7): (146, 482),
    (6, 6): (83, 271),
    (5, 5, 6): (2011, 9851),
    (5, 5, 5, 5): (5029, 35152),
}
PALETTE = list(permutations(range(4)))
INVERSE = [PALETTE.index(tuple(p.index(i) for i in range(4))) for p in PALETTE]


def code(shape):
    return "".join(map(str, shape))


def digits(w, n):
    return tuple((w >> (2 * i)) & 3 for i in range(n))


def pack(colours):
    return sum(c << (2 * i) for i, c in enumerate(colours))


def fields(values, bits):
    result = 0
    for i, x in enumerate(values):
        assert 0 <= x < 2**bits
        result |= x << (bits * i)
    return result


def affine(index):
    """Write an element of S4 as a translation and two binary columns."""
    a, b, c, d = PALETTE[index]
    assert d == a ^ b ^ c
    return fields([a, a ^ b, a ^ c], 2)


def plus(t, u):
    return tuple(a + b for a, b in zip(t, u))


def compatible(n, counts, left):
    return max(counts) <= (n + 3) // 4 and n // 4 <= min(counts) + left


class Polygons:
    """Dihedral classes of all words of a fixed length and both readings."""

    def __init__(self, n):
        self.n = n
        self.mask = 4**n - 1
        self.reps = []
        self.canon = [-1] * (4**n)
        self.orientation = {}
        self.counts = {}
        self.cost = {}
        self.by_count = defaultdict(list)
        self.actions = {}
        for w in range(4**n):
            if self.canon[w] != -1:
                continue
            self.reps.append(w)
            seq = digits(w, n)
            counts = tuple(seq.count(i) for i in range(4))
            self.counts[w] = counts
            self.by_count[counts].append(w)
            self.cost[w] = sum(x == y for x, y in zip(seq, seq[1:] + seq[:1]))
            for reverse, t in enumerate((seq, seq[::-1])):
                for k in range(n):
                    z = pack(t[k:] + t[:k])
                    self.canon[z] = w
                    self.orientation[z] = (reverse, k)
        for w in self.reps:
            seq = digits(w, n)
            self.actions[w] = [
                self.canon[pack(p[x] for x in seq)] for p in PALETTE
            ]


@lru_cache(None)
def polygon(n):
    return Polygons(n)


def parts(shape, word):
    return tuple(
        (word >> (2 * sum(shape[:i]))) % (4**n) for i, n in enumerate(shape)
    )


def concatenate(shape, rings):
    return sum(w << (2 * sum(shape[:i])) for i, w in enumerate(rings))


def counts(shape, rings):
    profiles = [polygon(n).counts[w] for n, w in zip(shape, rings)]
    return tuple(sum(row[i] for row in profiles) for i in range(4))


def order(shape, rings):
    # For all the shapes in SIZES and their prefixes the equal-length
    # runs are either the whole list, or just the initial pair.
    if shape[0] == shape[-1]:
        return tuple(sorted(rings))
    if len(shape) == 3:
        return tuple(sorted(rings[:2])) + (rings[2],)
    return tuple(rings)


def orbit(shape, rings):
    actions = [polygon(n).actions[w] for n, w in zip(shape, rings)]
    for transformed in zip(*actions):
        yield order(shape, transformed)


class Game:
    def __init__(self, shape):
        self.shape = shape
        self.n = sum(shape)
        self.polygons = [polygon(n) for n in shape]
        self.offsets = [2 * sum(shape[:i]) for i in range(len(shape))]
        self.proper = []
        self.improper = []
        self.won = {}
        self.rows = []

        hi, lo = (self.n + 3) // 4, self.n // 4
        self.goals = set(permutations([hi] * (self.n % 4) + [lo] * (4 - self.n % 4)))
        seen = set()
        for rings in self.initial((), (0, 0, 0, 0)):
            if rings in seen:
                continue
            seen.update(orbit(shape, rings))
            words = self.improper if self.conflicts(rings) else self.proper
            words.append(concatenate(shape, rings))
        assert len(self.improper) == SIZES[shape][0]

    def conflicts(self, rings):
        return sum(poly.cost[w] for poly, w in zip(self.polygons, rings))

    def initial(self, prefix, profile):
        """Sorted ring tuples with the last ring restricted by the final counts."""
        i = len(prefix)
        poly = self.polygons[i]
        low = prefix[-1] if i and self.shape[i] == self.shape[i - 1] else 0
        if i + 1 == len(self.shape):
            candidates = []
            for goal in self.goals:
                remaining = tuple(x - y for x, y in zip(goal, profile))
                candidates.extend(poly.by_count.get(remaining, ()))
            for w in sorted(candidates):
                if w >= low:
                    yield prefix + (w,)
        else:
            for w in poly.reps:
                next_profile = plus(profile, poly.counts[w])
                if w >= low and max(next_profile) <= (self.n + 3) // 4:
                    yield from self.initial(prefix + (w,), next_profile)

    def key(self, w):
        return order(self.shape, [
            p.canon[(w >> k) & p.mask] for p, k in zip(self.polygons, self.offsets)
        ])

    def record(self, w, strategy):
        rank = len(self.rows)
        self.rows.append((w, strategy))
        for p, key in enumerate(orbit(self.shape, parts(self.shape, w))):
            self.won.setdefault(key, (rank, p))

    def branches(self, minor, major, delta, cube):
        """Return a response for every injection, or fail at one escaping branch.

        Each element of the cube represents a subset of previously fixed
        switches. Try adding the new switch to each such subset. When that
        suffices, ignore all extensions of the current partial injection.
        """
        if not major:
            return None
        u = minor & -minor
        remaining = major
        leaves = []
        while remaining:
            v = remaining & -remaining
            remaining -= v
            change = (u | v) * delta
            extra = []
            for j, y in enumerate(cube):
                z = y ^ change
                extra.append(z)
                target = self.won.get(self.key(z))
                if target is not None:
                    leaves.append((len(cube) + j, target))
                    break
            else:
                sub = self.branches(minor - u, major - v, delta, cube + extra)
                if not sub:
                    return None
                leaves.extend(sub)
            if not u:
                # Balance leaves at most one unpaired position.
                assert not remaining
                break
        return leaves

    def strategy(self, w):
        masks = [0] * 4
        for i, c in enumerate(digits(w, self.n)):
            masks[c] |= 1 << (2 * i)
        best = None
        for a, b in combinations(range(4), 2):
            if masks[a].bit_count() > masks[b].bit_count():
                a, b = b, a
            leaves = self.branches(masks[a], masks[b], a ^ b, [w])
            if leaves and (best is None or len(leaves) < len(best[2])):
                best = (a, b, leaves)
        return best

    def solve(self, priorities):
        # Equal-conflict tie breaks affect the sizes, but never the validity
        # of the certificates. The supplied order is a permutation of the
        # initial list of improper representatives.
        assert sorted(priorities) == list(range(len(self.improper)))
        pending = [self.improper[i] for i in priorities]
        costs = [self.conflicts(parts(self.shape, w)) for w in pending]
        assert costs == sorted(costs)
        for w in self.proper:
            self.record(w, None)
        while pending:
            later = []
            for w in pending:
                strategy = self.strategy(w)
                if strategy:
                    self.record(w, strategy)
                else:
                    later.append(w)
            assert len(later) < len(pending)
            pending = later
        leaves = sum(len(rule[2]) for _, rule in self.rows if rule)
        assert leaves == SIZES[self.shape][1]
        return self.rows


def extensions(shape, rows):
    """Build the smaller prefix tables separately from the search for moves.

    At each stage consider every allowed next ring, with no restriction on
    the order of equal lengths. The last stage must land in the given rows.
    """
    source = [()]
    total = sum(shape)
    for k, n in enumerate(shape):
        pre, new = shape[:k], shape[:k + 1]
        left = sum(shape[k + 1:])
        dest = []
        refs = {}

        def register(z):
            idx = len(dest)
            dest.append(z)
            for p, word in enumerate(orbit(new, z)):
                refs.setdefault(word, idx + 8192 * affine(INVERSE[p]))

        if not left:
            for w, _ in rows:
                register(parts(shape, w))

        decisions = {}
        poly = polygon(n)
        for i, z in enumerate(source):
            t = counts(pre, z)
            for j, u in enumerate(poly.reps):
                if not compatible(total, plus(t, poly.counts[u]), left):
                    continue
                candidate = order(new, z + (u,))
                if candidate not in refs:
                    assert left, (shape, candidate)
                    register(min(orbit(new, candidate)))
                decisions[i, j] = refs[candidate]

        if left:
            indices = sorted(
                range(len(dest)), key=lambda i: (counts(new, dest[i]), dest[i])
            )
            renumber = {v: i for i, v in enumerate(indices)}
            dest = [dest[i] for i in indices]
            decisions = {
                key: renumber[r % 8192] + 8192 * (r // 8192)
                for key, r in decisions.items()
            }
        assert len(dest) <= 8192
        yield k, source, dest, decisions
        source = dest
