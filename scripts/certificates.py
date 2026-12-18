"""Reproduce the checked polygon, strategy and prefix data with Python 3.10+.

    python3 -B scripts/certificates.py
    python3 -B scripts/certificates.py --output .lake/reproduced

The first invocation compares every generated file with the committed text.
The second writes a separate copy in a new directory. The hand-written
Library.lean only joins the four catalogues and is not generated.
"""

import argparse
from collections import defaultdict
from itertools import groupby
import json
from pathlib import Path

from boundary_game import (
    Game, SIZES, affine, code, concatenate, counts, digits, extensions,
    fields, pack, polygon,
)

PROOF = Path(__file__).resolve().parents[1] / "StrongColoring" / "Proof" / "CertLe4"
END = "\nend Proof.CertLe4\n"


def header(imports, title):
    lines = "".join(f"import StrongColoring.Proof.{mod}\n" for mod in imports)
    return lines + f"""
/-!
# {title}
-/

namespace Proof.CertLe4

open Packed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

"""


def chunks(n, k):
    for i in range(0, n, k):
        yield i, min(k, n - i)


def lookup(items, bits):
    """A balanced tree of fixed-width pages, with at most 2048 entries per page."""
    def render(first, last, indent):
        if last - first <= 2048:
            offset = f"(i-{first})" if first else "i"
            page = fields(items[first:last], bits)
            return f"field {page:#x} ({bits}*{offset}) {bits}"
        mid = (first + last) // 2
        pad = indent + "  "
        low = render(first, mid, pad)
        high = render(mid, last, pad)
        return f"if i < {mid} then\n{pad}{low}\n{indent}else\n{pad}{high}"

    return "fun i =>\n    " + render(0, len(items), "    ")


def table(shape, words):
    return f"⟨{len(words)},\n  {lookup(words, 2 * sum(shape))}⟩"


def join(proofs, space="  "):
    """Compose interval proofs with logarithmic nesting depth."""
    assert proofs
    if len(proofs) == 1:
        return proofs[0]
    mid = len(proofs) // 2
    pad = space + "  "
    left = join(proofs[:mid], pad)
    right = join(proofs[mid:], pad)
    return f"(Interval.join\n{pad}{left}\n{pad}{right})"


def catalogue(n):
    poly = polygon(n)
    readings = [w + (pack(digits(w, n)[::-1]) << 16) for w in poly.reps]
    index = {w: i for i, w in enumerate(poly.reps)}
    hints = []
    for w in range(4**n):
        mirror, k = poly.orientation[w]
        i = index[poly.canon[w]]
        x = readings[i] >> 16 if mirror else readings[i] & 65535
        assert w == (x >> (2 * k)) | ((x % (4**k)) << (2 * (n - k)))
        hints.append((i << 4) + (mirror << 3) + k)
    text = header(["Catalogue"], f"Dihedral catalogue for cycles of length {n}")
    text += f"""def polygon{n} : Atlas where
  count := {len(readings)}
  readings := {lookup(readings, 32)}
  hints := {lookup(hints, max(hints).bit_length())}

"""
    checks = []
    for kind, length in (("Readings", len(readings)), ("Hint", len(hints))):
        proofs = []
        for i, k in chunks(length, 512):
            name = f"polygon{n}{kind}{i}"
            text += f"""private theorem {name} :
    Interval (fun j => check{kind} {n} polygon{n} j = true) {i} {i+k} :=
  checkRange_sound (test := check{kind} {n} polygon{n}) (lo := {i}) (len := {k}) (by decide +kernel)

"""
            proofs.append(name)
        checks.append(join(proofs, "    "))
    return text + f"""theorem polygon{n}_verified : Verified {n} polygon{n}.book :=
  atlas_sound {n} polygon{n} (by decide)
    {checks[0]}
    {checks[1]}
""" + END


def encode(shape, word, strategy):
    """Encode the preorder traversal. A zero selector descends one level."""
    a, b, leaves = strategy
    colours = digits(word, sum(shape))
    xs = [i for i, c in enumerate(colours) if c == a]
    ys = [i for i, c in enumerate(colours) if c == b]
    assert 1 <= len(xs) <= len(ys) <= 5 and len(ys) - len(xs) <= 1
    row = a + (b << 2) + (len(xs) << 4) + (len(ys) << 7)
    row += (fields(xs, 5) << 10) + (fields(ys, 5) << 35)
    at = 0
    entries = []

    def leaf(depth):
        nonlocal at
        mask, (target, action) = leaves[at]
        at += 1
        assert mask.bit_length() == depth
        # The search assigns the newest move the highest bit.
        # The verifier keeps the newest move at the front of the list.
        selector = int(f"{mask:b}"[::-1], 2)
        assert 0 < selector < 32 and 0 <= target < 8192
        entries.append((selector + (target << 5) + (affine(action) << 18), 24))

    def descend(x, y, depth):
        if not x:
            assert len(y) == 1
            leaf(depth + 1)
            return
        for i in range(len(y)):
            if leaves[at][0].bit_length() == depth + 1:
                leaf(depth + 1)
            else:
                entries.append((0, 5))
                descend(x[1:], y[:i] + y[i+1:], depth + 1)

    descend(xs, ys, 0)
    assert at == len(leaves)
    data = width = 0
    for value, length in entries:
        assert value < 2**length
        data |= value << width
        width += length
    return row, data, width, at


def trees(shape, rows, lo, n):
    records = []
    stream = width = count = 0
    for w, strategy in rows[lo:lo+n]:
        row, bits, length, k = encode(shape, w, strategy)
        assert width < 65536 and k < 64
        records.append(row + (width << 60) + (k << 76))
        stream |= bits << width
        width += length
        count += k
    return fields(records, 82), stream, count


def batches(shape, rows):
    first = len(rows) - SIZES[shape][0]
    used = 0
    for i in range(first, len(rows)):
        leaves = len(rows[i][1][2])
        if used + leaves > 1000:
            yield first, i - first
            first = i
            used = 0
        used += leaves
    yield first, len(rows) - first


def descent(files, games):
    text = header(["CertLe4.Library"], "Balanced representatives in topological order")
    groups = defaultdict(list)
    for shape, rows in games.items():
        key = code(shape)
        base = len(rows) - SIZES[shape][0]
        assert all(rule is None for _, rule in rows[:base])
        text += f"""def table{key} : Table := {table(shape, [w for w, _ in rows])}

theorem initial{key} : Interval (Descends {list(shape)} table{key}) 0 {base} :=
  baseRows (s := {list(shape)}) (t := table{key}) (k := {base}) (by decide +kernel)

"""
        for i, (lo, width) in enumerate(batches(shape, rows)):
            module = f"Steps{key}_{i//4}" if sum(shape) >= 15 else "ShortSteps"
            groups[module].append((shape, lo, width))
    files["Tables"] = text + END

    proofs = defaultdict(list)
    for module, intervals in groups.items():
        total = 0
        body = ""
        ranges = defaultdict(list)
        for shape, lo, n in intervals:
            key = code(shape)
            name = f"part{key}_{lo}"
            rec, stream, count = trees(shape, games[shape], lo, n)
            total += count
            ranges[shape].append((lo, lo+n, name))
            body += f"""private def {name}Rows : ℕ := {rec:#x}
private def {name}Tree : ℕ := {stream:#x}

private theorem {name}Count :
    checkRows library {list(shape)} table{key} {lo} {name}Rows {name}Tree {n} = {count} := by
  decide +kernel

private theorem {name} : Interval (Descends {list(shape)} table{key}) {lo} {lo+n} :=
  rows_sound (lo := {lo}) (len := {n}) (sound _ (by decide)) (by decide)
    (lt_of_eq_of_lt {name}Count (by decide))

"""
        for shape, items in ranges.items():
            lo, hi = items[0][0], items[-1][1]
            key = code(shape)
            name = f"ranks{key}_{lo}"
            body += f"""theorem {name} : Interval (Descends {list(shape)} table{key}) {lo} {hi} :=
  {join([x[2] for x in items])}

"""
            proofs[shape].append(name)
        title = f"Kempe descent for {len(intervals)} batches with {total} leaves"
        files[module] = header(["CertLe4.Tables"], title) + body + END

    imports = ["CertLe4." + name for name in groups]
    text = header(imports, "Verified descent for the eleven nonempty shapes")
    for shape in games:
        key = code(shape)
        text += f"""theorem clear{key} : Clear {list(shape)} table{key} :=
  SoundnessAndEvaluator
    {join(['initial'+key] + proofs[shape], '    ')}

"""
    files["Descent"] = text + END


def group_extensions(shape, k, source, decisions):
    """Rows sharing one histogram have the same eligible next rings."""
    size = len(polygon(shape[k]).reps)
    by_counts = groupby(
        range(len(source)), key=lambda i: counts(shape[:k], source[i])
    )
    for hist, group in by_counts:
        ids = list(group)
        choices = [j for j in reversed(range(size)) if (ids[0], j) in decisions]
        cap = min(320, max(1, 1000 // max(1, len(choices))))
        for start, width in chunks(len(ids), cap):
            lo = ids[start]
            refs = [decisions[i, j] for j in choices for i in range(lo, lo + width)]
            yield fields(hist, 5), lo, width, fields(refs, 19), len(refs)


def coverage(files, games):
    tables = header(["CertLe4.Tables", "Survey"], "Tables of representative prefixes")
    groups = []
    shapes = {}
    total = 0
    for shape, rows in games.items():
        key = code(shape)
        previous = "start"
        stages = []
        for k, source, dest, decisions in extensions(shape, rows):
            stage = f"stage{key}_{k}"
            pre, new, rest = shape[:k], shape[:k+1], shape[k+1:]
            current = f"prefixes{key}_{k+1}" if rest else f"table{key}"
            if rest:
                codes = [concatenate(new, z) for z in dest]
                tables += f"def {current} : Table := {table(new, codes)}\n\n"
            tables += f"""def {stage} : Stage :=
  ⟨{sum(shape)}, {list(pre)}, {shape[k]}, {list(rest)}, {previous}, {current}⟩

"""
            previous = current
            proofs = []
            entries = 0
            for hist, lo, width, bits, count in group_extensions(shape, k, source, decisions):
                name = f"route{key}_{k}_{lo}"
                proofs.append(name)
                body = f"""theorem {name} : Interval (Routed library {stage}) {lo} {lo+width} :=
  group_sound (counts := {hist}) (lo := {lo}) (width := {width})
    (bits := {bits:#x}) (by decide +kernel)

"""
                # Weight accounts for the catalogue scan as well as the witnesses.
                groups.append((count + len(polygon(shape[k]).reps) * 0.45, body))
                entries += count
            assert entries == len(decisions)
            total += entries
            stages.append((stage, proofs))
        shapes[shape] = stages
    assert total == 52698
    files["Prefixes"] = tables + END

    batches = []
    weight = 0
    body = ""
    for cost, group in groups:
        if weight and weight + cost > 4000:
            batches.append(body)
            body = ""
            weight = 0
        weight += cost
        body += group
    if body:
        batches.append(body)
    imports = ["CertLe4.Descent"]
    for i, body in enumerate(batches):
        name = f"Routes{i:02d}"
        imports.append("CertLe4." + name)
        title = f"Extension certificates for representative prefixes, part {i+1}"
        files[name] = header(["CertLe4.Prefixes"], title) + body + END

    text = header(imports, "Coverage of all balanced starting words")
    for shape, stages in shapes.items():
        key = code(shape)
        for stage, proofs in stages:
            text += f"""private theorem {stage}Checked : Interval (Routed library {stage}) 0 {stage}.src.size :=
  {join(proofs)}

"""
        proof = f"(clear_covered clear{key})"
        for stage, _ in reversed(stages):
            proof = f"""(advance (a := {stage}) (sound _ (by decide)) (by decide) {stage}Checked
      {proof})"""
        text += f"""theorem won{key} : Kempe.Wins {list(shape)} :=
  covered_wins
    {proof}

"""
    files["Completeness"] = text + END
    print(f"{total:,} checked prefix extensions")


def generate():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    priorities = json.loads(Path(__file__).with_name("priorities.json").read_text())
    files = {f"Polygon{n}": catalogue(n) for n in range(5, 9)}
    games = {}
    for shape, (bad, leaves) in SIZES.items():
        games[shape] = Game(shape).solve(priorities[code(shape)])
        print(f"{str(shape):16s} {bad:5d} improper orbits   {leaves:5d} leaves")
    assert tuple(map(sum, zip(*SIZES.values()))) == (8341, 50655)
    descent(files, games)
    coverage(files, games)
    return {name + ".lean": text.encode() for name, text in files.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write a separate copy to a new directory")
    output = parser.parse_args().output
    files = generate()
    if output:
        output.mkdir(parents=True, exist_ok=False)
        for name, data in files.items():
            (output / name).write_bytes(data)
        print(f"Wrote {len(files)} files to {output}.")
    else:
        expected = {p.name for p in PROOF.glob("*.lean")} - {"Library.lean"}
        if files.keys() != expected:
            raise ValueError(f"File set differs by {sorted(expected ^ files.keys())}")
        for name, data in files.items():
            if (PROOF / name).read_bytes() != data:
                raise ValueError(f"Mismatch in {name}")
        print(f"All {len(files)} generated modules match byte for byte.")


if __name__ == "__main__":
    main()
