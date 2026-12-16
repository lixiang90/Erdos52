"""Scalar check for the 54/29 deduction in paper/erdos52.tex.

Rows A and B are (1,1) and (2,1). Rows X and Y are (1,2) and (2,2).
All guards are closed on the side where the estimate may be skipped.
"""

from integer_branches import Form, F
from maximum_branches import MaximumSystem, CASES, check_file

N0 = F(29, 4)


def setup(case, n=N0, system=None):
    """Build the constraints at the test value, or at a symbolic n."""
    if case not in CASES:
        raise ValueError(case)
    high = case == "prior"
    t, u, s, v, q = map(Form, "tusvq")
    sy = MaximumSystem() if system is None else system
    add = sy.add
    z = n - 2 * t
    z2 = 2 * z - 1 - s
    delta = n - 1 - 3 * t - s / 2 - q / 4
    m, c, d, e = t + u / 2 - 2, s + v / 2 - 2 * u, t + q / 3 - 2 * u, s + q / 3 - 2 * v
    for y in (t - F(3, 2), u, 2 * t - 3 * u, s, 2 - s, q, 2 - q, delta, m):
        add(y)
    add(s - 3 * u / 2)

    def weak(tag, T, L, g):
        B, C = 1 + 2 * L - T, 1 + L + t - g
        P = (z - 1 - L) / 6 + F(9, 2) * g
        a = [0]
        for i in range(5):
            a = [w + B - P - F(7, 6) * i * g for w in a] + [C - P - F(7, 6) * i * g]
        # cancel R*d4 against d5 before replacing d4 by 4g
        add(
            4 * g - 1,
            *[z - s / 2 - q / 4 - L + 10 * g - 4 * g - w for w in a],
            label=tag + "weak",
        )

    def weak_vis(tag, T, L, g, k):
        B, C = 1 + 2 * L - T, 1 + L + t - g
        P = (z - 1 - 3 * L + T - s / 2 - q / 4 + k * g) / (k - 1) + (1 + F(k, 2)) * g
        a = [0]
        for i in range(5):
            a = [w + B - P - F(k, k - 1) * i * g for w in a] + [
                C - P - F(k, k - 1) * i * g
            ]
        add(
            4 * g - 1,
            *[z - s / 2 - q / 4 - L + 10 * g - 4 * g - w for w in a],
            label=tag + "vweak",
        )

    def single(name, T, L, g, ks):
        J = len(ks)
        weak_vis(name, T, L, g, 5 if name == "A" else 7)
        weak(name, T, L, g)

        def arr(pref):
            return [Form(f"{name}_{pref}_{i}") for i in range(J + 1)]

        # r, D and Lv stand for q_i, d_i and l_i respectively.
        E, r, p, D, Lv = map(arr, "Eqpdl")
        Lv[0] = Form()
        D[0] = Form()
        H = 2 * L - T - delta
        B, C = 1 + 2 * L - T, 1 + L + t - g

        def here(*rows, lab=""):
            add(*rows, label=name + str(i) + lab)

        for i in range(J + 1):
            if i:
                here(Lv[i] - Lv[i - 1])
            here(i * g - D[i] - Lv[i])
            here(p[i] - r[i] - Lv[i])
            for w in [
                E[i],
                i * g - D[i],
                r[i],
                g - r[i],
                p[i],
                z - s / 2 - q / 4 - L + 2 * i * g - E[i] - p[i] - D[i] - Lv[i],
            ]:
                here(w)
            cap = m if name == "A" else c
            here(T - L - p[i])
            here(E[i] + p[i] - T + L + cap - g)
            here(p[i] + 2 * T - 3 * L - 3 * r[i])
            here(p[i] - H - 2 * r[i])
            R = L - H + i * g - p[i] - D[i] - Lv[i]
            if 1 <= i <= 5:
                here(R - L, R - E[i], lab="small")
            if i in (1, 2, 3):
                here(p[i] + (4 - i) * (g - r[i]) - p[4])
                if i == 2:
                    here(p[2] + g - r[2] - p[3])
            if i < J:
                here(E[i + 1] - E[i] + g - r[i])
                here(E[i + 1] + p[i + 1] - E[i] - p[i] + g - r[i])
                here(p[i] + g - r[i] - p[i + 1])
            if i in (1, 2, 3):
                for j in range(i + 1, 6):
                    floor = L - H + i * g - p[j] - D[i] - Lv[i]
                    here(floor - L, floor - E[i] + (j - i) * (g - r[i]), lab="keep")
            if i in (3, 4, 5, 6, 7, 9):
                cap = m if name == "A" else c
                tau = 2 * (cap - g)
                # The positive parts in the orientation bound form a suffix.
                base = D[i] - i * g + tau + F(i, 2) * (g - D[1] - 2 * H)
                a = [base]
                for j in range(i - 1, 1, -1):
                    a.append(a[-1] + (T - 1 - L + D[j] - g) / 2)
                a.append(T - 1 - L + D[1] - g)
                here(D[i] - 1, *a, lab="dir")
            if i == J:
                break
            # Fst is the required increment F_i on active steps.
            Fst = Form(f"{name}_F_{i}")
            here(D[i + 1] - D[i])
            if i:
                here(2 * D[i] - D[i + 1] - D[i - 1])
            k = 6 if name == "A" else 7
            cap = m if name == "A" else c
            fee = (
                g
                + (
                    z
                    - 1
                    - 3 * L
                    + T
                    - s / 2
                    - q / 4
                    - g
                    + 2 * k * g
                    + sum(D[:k])
                    - D[k]
                )
                / (k - 1)
                + F(2 * (k - 2), k - 1) * (cap - g)
            )
            target = fee - Fst
            if i <= 4:
                here((k - 1) * g - 1, target, lab="tree")
            # The all-raw bound makes no further extremal selection.
            for kk in (3, 4) if name == "A" else (3,):
                K = T + t - L - cap
                M = F((kk - 1) * (kk - 2), 2) * g
                R0 = (
                    z
                    - 1
                    - 3 * L
                    + T
                    - s / 2
                    - q / 4
                    - g
                    + 2 * kk * g
                    + M
                    + 2 * (kk - 2) * (cap - g)
                )
                if i == 0:
                    here(
                        (kk - 1) * g - 1,
                        R0 - (kk - 1) * B,
                        R0 + (kk - 1) * (E[1] - B) - K,
                        lab="all",
                    )
            # Use le+1 raw terms, then k-le-1 noisy terms.
            if name == "A" and i <= 4:
                K = T + t - L - cap
                for le in (1, 2):
                    raw = (k - 1) * fee - le * (B + g) - (k - 1 - le) * Fst
                    here((k - 1) * g - 1, raw, raw + le * E[1] - K, lab="raw")
                    if 1 <= i <= 4:
                        rb = raw + (k - 1 - le) * ((p[i] - H) / 2 - g)
                        here((k - 1) * g - 1, rb, rb + le * E[1] - K, lab="rb")
            # For j noisy branches, the weights of theta are j,...,2,2.
            if i == 0:
                U = z - 1 - 3 * L + T - s / 2 - q / 4
                K = T + t - L - cap
                rng = range(1, 9 if name == "A" else 13)
                psi = {j: Form(f"{name}_psi_{j}") for j in rng}
                for j in rng:
                    if j < 2:
                        continue
                    for le in [0, 1, 2] if name == "A" and j <= 8 else [0]:
                        cost = (
                            U
                            + (j * le + F((le + 1) * (le + 2), 2) - 1) * g
                            - le * B
                            - sum(psi[v] for v in range(1, j))
                            - psi[1]
                        )
                        if le == 0:
                            here(j * g - 1, cost, lab="mix")
                        else:
                            here(
                                (j + le) * g - 1, cost, cost + le * E[1] - K, lab="mix"
                            )
            for j in rng:
                here(psi[j] + 2 * g + (j + 1) * (r[i] + Lv[i]) - Fst)
                here(psi[j] + 2 * g + (j + 1) * (p[i] - H) / 2 - Fst)

            if 2 <= i <= 4:
                better = target + (p[i] - H) / 2 - g
                here((k - 1) * g - 1, better, lab="ftree")
            for k in ks[i]:
                fee = (
                    (z - L - 1 + D[i]) / (k - 1)
                    + (1 - F(1, k - 1)) * g
                    + (F(k, 2) + 1 + F(1, k - 1)) * r[i]
                )
                target = fee - Fst
                if high:
                    here(target)
                target += (T - 2 * L - s / 2 - q / 4 + k * r[i]) / (k - 1)
                more = target - r[i] + Lv[i] / (k - 1)
                # The two alternatives encode F^3 including its positive part.
                here(more, more + r[i] + (D[i] - 1) / (k - 1), lab="gate")
                here(target)
            tot = E[i + 1] + Fst + D[i]
            gate = i * g - 1
            if i <= 5:
                here(gate, tot - g - E[i] - B, tot - g - C, lab="mcap")
            if i >= 4:
                here(gate, tot - E[i] - 1, tot - E[i] - T + i * g, lab="mswitch")

    def double(name, T, L, g, ks, rs):
        a = [0]
        add(g)
        for i, k in enumerate(ks):
            fee = (z2 - 2 - L + i * g) / (k - 1) + (1 + F(k, 2)) * g
            if i < rs:
                a = [w + 2 + 2 * L - T - fee - i * g for w in a] + [
                    2 + L + s - g - fee - i * g
                ]
            else:
                a = [w + T - g - fee - 2 * i * g for w in a]
        add(*[z2 - T + L + len(ks) * g - w for w in a], label=name + "double")

    # Actual mutual information densities are separate variables.
    gm, gc = Form("gA"), Form("gB")
    add(m - gm)
    add(gm)
    add(t - 2 if high else 2 - t)
    add(t + delta - 2)
    if case in ("q_high", "s_high"):
        weak("A", t, 1, gm)
        weak_vis("A", t, 1, gm, 5)
    if case == "q_high":
        add(q - 2)
        return sy
    if not high:
        add(d)
    if case == "s_high":
        add(s - 2)
        return sy
    add(s + delta - 2 * u)
    for a in (v, 2 * s - 3 * v, c, c - gc, gc):
        add(a)
    if not high:
        double("X", t, u, d, [9] * 3 + [10] * 4, 3)
    double("Y", s, v, e, [11] * 4 + [12] * 4, 2)
    single(
        "A",
        t,
        1,
        gm,
        [
            [7, 10],
            [7, 10],
            [6, 10],
            [6, 9],
            [7, 10],
            [7, 9, 20],
            [7, 10],
            [7, 12],
            [7, 17],
            [7, 18],
        ],
    )
    single(
        "B",
        s,
        u,
        gc,
        [
            [7, 16, 40],
            [7, 16, 40],
            [7, 15, 40],
            [7, 16, 36],
            [7, 20, 40],
            [8, 18, 40],
            [9, 20],
            [10],
            [14],
            [18],
        ],
    )
    return sy


if __name__ == "__main__":
    if 2 - 1 / N0 != F(54, 29):
        raise AssertionError("exponent")
    check_file(__file__, setup)
