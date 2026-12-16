"""Exact certificates for disjunctions split at a maximising affine form.

The checker and the rational system use only the Python standard library.
The optional search reuses HiGHS bases. Candidate supports are reconstructed
over the rationals and each weighted sum is checked with integers.
"""

from collections import defaultdict
import gzip
import json
from argparse import ArgumentParser
from pathlib import Path

from integer_branches import System, exact_ray


class MaximumSystem(System):
    def expand(self):
        """Split max r_j >= 0 into r_j >= 0 and r_j >= r_k for every k.

        Deduplication of primitive rows keeps one representative of each
        positive ray. We compare the chosen representatives throughout.
        """
        return {
            (i, j): {j} | {self.idx(self.rows[j] - self.rows[k]) for k in a if k != j}
            for i, a in enumerate(self.clauses)
            for j in a
        }

    def verify(self, proof):
        ext = self.expand()
        stats = [0, 0, 0]
        rows = [r.primitive() for r in self.rows]

        def visit(node, got):
            if not isinstance(node, list) or not node:
                raise ValueError("malformed proof")
            if node[0] == "false":
                stats[1] += 1
                stats[2] += len(node) - 1
                acc = defaultdict(int)
                for j, w in node[1:]:
                    if (
                        type(j) is not int
                        or j not in got
                        or type(w) is not int
                        or w <= 0
                    ):
                        raise ValueError("bad or unavailable inequality")
                    for v, z in rows[j]:
                        acc[v] += w * z
                if acc[""] >= 0 or any(val for k, val in acc.items() if k):
                    raise ValueError("invalid integer combination")
                return
            i = node[0]
            if (
                type(i) is not int
                or not 0 <= i < len(self.clauses)
                or len(node) - 1 != len(self.clauses[i])
            ):
                raise ValueError("bad or incomplete split")
            stats[0] += 1
            for child, j in zip(node[1:], self.clauses[i]):
                visit(child, got | ext[i, j])

        visit(proof, self.singles())
        return tuple(stats)


def generate(sy, verbose=False):
    """Find an integer proof. No SciPy imports are needed to check it."""
    from scipy.optimize._highspy._core import _Highs as Hi
    from scipy.sparse import csr_matrix
    import numpy as np

    ext = sy.expand()
    keys = [""] + sorted({k for r in sy.rows for k in r.d if k})
    mat = np.array([[float(r.d.get(k, 0)) for k in keys] for r in sy.rows])
    rhs = -mat[:, 0]
    mat[:, 0] = 1
    m, n = mat.shape
    h = Hi()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("presolve", "off")
    h.setOptionValue("solver", "simplex")
    h.setOptionValue("primal_feasibility_tolerance", 1e-9)
    h.setOptionValue("dual_feasibility_tolerance", 1e-9)
    h.setOptionValue("threads", 1)
    cost = np.zeros(n)
    cost[0] = 1
    lo = np.full(n, -np.inf)
    lo[0] = 0
    h.addCols(n, cost, lo, np.full(n, np.inf), 0, [], [], [])
    a = csr_matrix(mat)
    h.addRows(
        m, np.full(m, -np.inf), np.full(m, np.inf), a.nnz, a.indptr, a.indices, a.data
    )
    singles = sy.singles()
    for j in singles:
        h.changeRowBounds(j, rhs[j], np.inf)
    clauses = [i for i, r in enumerate(sy.clauses) if len(r) > 1]
    opts = [sy.clauses[i] for i in clauses]
    width = max(map(len, opts), default=1)
    optmatrix = np.array(
        [list(c) + [c[-1]] * (width - len(c)) for c in opts], dtype=int
    ).reshape(-1, width)

    def priority(i):
        # This heuristic can only change the search order.
        name = sy.names[i]
        if name.endswith("weak"):
            return 44
        if name.endswith("double"):
            return -2
        if not name:
            return -2
        if len(name) < 2 or not name[1].isdigit():
            return 0
        letter = name[0]
        j = int(name[1])
        typ = name[2:]
        if typ == "gate":
            return 16 + j
        if typ == "tree":
            return 4
        if typ == "mcap":
            return j
        if typ == "dir" and j not in (3, 9):
            return 80 + j
        if typ == "ftree" and j in (3, 4):
            return 4 + j
        if typ in ("small", "keep") and j == 2:
            return 4
        if typ in ("switch", "mswitch") and j >= 5:
            return 20 + j + (10 if letter == "B" else 0)
        if typ in ("switch", "mswitch") and j == 4:
            return 9
        if typ == "dir" and j == 9:
            return 18
        return 11 + j

    pr = np.array([priority(i) for i in clauses])
    counts = [0, 0, 0, 0]
    cache = []
    leaves = {}

    # got is a bitset for the non-singleton rows already imposed.
    def rec(got, depth):
        counts[2] = max(counts[2], depth)
        for used, proof in reversed(cache[-500:]):
            if not used & ~got:
                counts[3] += 1
                return used, proof
        h.run()
        sol = h.getSolution()
        x = np.asarray(sol.col_value)
        if x[0] > 1e-9:
            ids = np.asarray(sol.row_dual)
            active = tuple(map(int, np.where(ids > 1e-12)[0]))
            used = sum(1 << i for i in active if i not in singles)
            if used & ~got:
                raise ValueError("unexpected rows")
            counts[1] += 1
            proof = ("l", active)
            cache.append((used, proof))
            return used, proof
        vals = np.asarray(sol.row_value) - rhs
        scores = np.max(vals[optmatrix], axis=1)
        bad = np.where(scores < -2e-8)[0]
        if bad.size == 0:
            if (vals[list(singles)] < -2e-8).any():
                raise ValueError("bad")
            raise ValueError(
                (
                    "unresolved or feasible",
                    {k: round(float(v), 9) for k, v in zip(keys[1:], x[1:])},
                )
            )
        jj = bad[(pr[bad] * 20 + scores[bad]).argmin()]
        i = clauses[jj]
        a = opts[jj]
        counts[0] += 1
        if verbose and (counts[0] % 5000 == 0 or depth < 3):
            print("nodes", counts, depth, i, sy.names[i], flush=True)
        used = 0
        kids = {}
        base = h.getBasis()
        for j in sorted(a, key=lambda j: vals[j]):
            rows = [v for v in ext[i, j] if v not in singles and not got & (1 << v)]
            mask = sum(1 << v for v in rows)
            for v in rows:
                h.changeRowBounds(v, rhs[v], np.inf)
            u, p = rec(got | mask, depth + 1)
            for v in rows:
                h.changeRowBounds(v, -np.inf, np.inf)
            h.setBasis(base)
            # A contradiction independent of this branch proves its parent.
            if not u & mask:
                return u, p
            used |= u & ~mask
            kids[j] = p
        ans = used, tuple([i] + [kids[j] for j in a])
        cache.append(ans)
        return ans

    node = rec(0, 0)[1]
    if verbose:
        print("done", counts, flush=True)

    def conv(z):
        if z[0] == "l":
            if z[1] not in leaves:
                proof = exact_ray(sy.rows, z[1])
                if not proof:
                    raise ValueError(("missing ray", z[1]))
                leaves[z[1]] = proof
            return leaves[z[1]]
        return [z[0]] + [conv(v) for v in z[1:]]

    ans = conv(node)
    sy.verify(ans)
    return ans


CASES = ("prior", "q_high", "s_high", "main")


def check_file(script, setup):
    parser = ArgumentParser(description="Check the four maximum-branch certificates.")
    parser.add_argument(
        "--build", action="store_true", help="search and recheck before writing"
    )
    args = parser.parse_args()
    path = Path(script).with_suffix(".json.gz")
    if args.build:
        proofs = {case: generate(setup(case)) for case in CASES}
        data = json.dumps(proofs, separators=(",", ":")).encode()
        path.write_bytes(gzip.compress(data, mtime=0))
    proofs = json.loads(gzip.decompress(path.read_bytes()))
    for case in CASES:
        n, leaves, weights = setup(case).verify(proofs[case])
        print(f"{case}: {n} splits, {leaves} contradictions, {weights} integer weights")
