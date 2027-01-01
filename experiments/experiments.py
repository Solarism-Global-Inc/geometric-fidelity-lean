"""Numerical experiments for the ScienceOfReality Lean library (standard library only).

Each experiment checks a proven theorem on concrete numbers or explores an open question.
Run: python experiments/experiments.py
"""
import math
import random

random.seed(42)
N = 3


def dot(a, b): return sum(x * y for x, y in zip(a, b))
def mv(M, x): return [dot(r, x) for r in M]
def norm(a): return math.sqrt(dot(a, a))
def rv(n=N): return [random.gauss(0, 1) for _ in range(n)]
def outer(a, b): return [[x * y for y in b] for x in a]
def madd(A, B, s=1.0): return [[a + s * b for a, b in zip(r, q)] for r, q in zip(A, B)]
def mm(A, B): return [[dot(r, c) for c in zip(*B)] for r in A]
def eye(n=N): return [[float(i == j) for j in range(n)] for i in range(n)]


def eigs(A, sweeps=60):
    """Eigenvalues of a symmetric matrix (cyclic Jacobi)."""
    A = [r[:] for r in A]
    n = len(A)
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                t = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
                G = eye(n)
                G[p][p] = G[q][q] = math.cos(t)
                G[p][q], G[q][p] = math.sin(t), -math.sin(t)
                A = mm([list(c) for c in zip(*G)], mm(A, G))
    return sorted(A[i][i] for i in range(n))


def spd():
    B = [rv() for _ in range(N)]
    return madd(mm(B, [list(c) for c in zip(*B)]), eye(), 0.1)


def skew(s=1.0):
    B = [rv() for _ in range(N)]
    return [[s * (B[i][j] - B[j][i]) for j in range(N)] for i in range(N)]


def absorb(w, v):
    """Lean's `absorb` with the identity as reference geometry."""
    p = dot(w, v)
    P = madd(eye(), outer(v, w), -1 / p)
    return madd(mm(P, [list(c) for c in zip(*P)]), outer(v, v), 1 / p)


def rk4(f, y, h):
    k1 = f(y)
    k2 = f([a + h / 2 * b for a, b in zip(y, k1)])
    k3 = f([a + h / 2 * b for a, b in zip(y, k2)])
    k4 = f([a + h * b for a, b in zip(y, k3)])
    return [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]


def convergence():
    worst, lo = 0.0, math.inf
    for _ in range(1000):
        K = madd(spd(), skew(2.0))
        w = rv()
        v = mv(K, w)
        A = absorb(w, v)
        worst = max(worst, norm([a - b for a, b in zip(mv(A, w), v)]) / norm(v))
        e = eigs(A)
        lo = min(lo, e[0] / e[-1])
    print(f"1. Convergence: 1000 random deflecting Fidelities absorbed into metrics;"
          f" worst relative error {worst:.1e}, all positive: {lo > 0}")


def price():
    print("2. Price of absorption: alignment -> strength ratio M/m of `absorb`,"
          " least ratio allowed by the Fidelity bound, and 1/alignment^2")
    for deg in (0, 30, 60, 80, 89):
        t = math.radians(deg)
        e = eigs(absorb([1.0, 0, 0], [math.cos(t), math.sin(t), 0]))
        least = ((1 + math.sin(t)) / math.cos(t)) ** 2
        print(f"   {math.cos(t):.4f} -> {e[-1] / e[0]:12.2f} {least:12.2f} {1 / math.cos(t)**2:12.2f}")


def fidelity_bound():
    gap = math.inf
    for _ in range(3000):
        A, w = spd(), rv()
        e = eigs(A)
        Aw = mv(A, w)
        gap = min(gap, dot(w, Aw) / norm(w) / norm(Aw)
                  - 2 * math.sqrt(e[0] * e[-1]) / (e[0] + e[-1]))
    print(f"3. Fidelity bound: 3000 random cases, smallest margin {gap:.2e} (never below 0)")


def euler_vs_midpoint():
    h, n = 0.1, 1000
    z = m = 1 + 0j
    c = (1 + 0.5j * h) / (1 - 0.5j * h)
    for _ in range(n):
        z, m = z + h * 1j * z, c * m
    print(f"4. Deflecting system, {n} steps of {h}: |z|^2 should stay 1."
          f" Euler {abs(z)**2:.1f} (theorem: {(1 + h*h)**n:.1f}), midpoint {abs(m)**2:.12f}")


def dynamic():
    # Value V = -|x|^2/2 (bounded above by 0), anisotropic G plus deflection, k' = eta * power.
    G = [[1.0, 0.6], [-0.6, 0.3]]
    for eta in (0.5, -0.5):
        def f(y):
            w = [-y[0], -y[1]]
            v = [y[2] * c for c in mv(G, w)]
            return v + [eta * dot(w, v)]
        y = [2.0, 1.0, 1.0]
        V = lambda y: -(y[0] ** 2 + y[1] ** 2) / 2
        c0, V0 = y[2] - eta * V(y), V(y)
        for _ in range(20000):
            y = rk4(f, y, 0.005)
        print(f"5. Dynamic Fidelity eta={eta:+}: k-eta*V drift {abs(y[2] - eta*V(y) - c0):.1e};"
              f" k {1.0} -> {y[2]:.4f}; Value gained {V(y) - V0:.4f}"
              + (f" (fatigue bound {1/-eta})" if eta < 0 else f" (learning bound on k {1 - eta*V0})"))


def tensor():
    eta, w = 0.5, [1.0, 0.0]
    K = [1.0, 0.7, 0.7, 2.0]

    def f(k):
        v = [k[0] * w[0] + k[1] * w[1], k[2] * w[0] + k[3] * w[1]]
        return [eta * v[0] * v[0], eta * v[0] * v[1], eta * v[1] * v[0], eta * v[1] * v[1]]
    T = 1 / (eta * K[0])
    a0 = math.atan2(K[2], K[0])
    t, h = 0.0, 1e-4
    while t < 0.99 * T:
        K = rk4(f, K, h)
        t += h
    print(f"6. Tensor learning, constant Will: predicted singularity at t={T};"
          f" at t={t:.3f} power {K[0]:.1f} (formula {1/(1 - t/T):.1f});"
          f" direction turned by {abs(math.atan2(K[2], K[0]) - a0):.1e} rad")


def tensor_varied():
    # Does a Will that keeps changing direction reduce misalignment? No: see Duality.lean.
    eta, cap = 0.02, 40.0
    res = []
    for _ in range(20):
        K = [[1.0, 0.0], [0.0, 0.05]]
        start = 2 * math.sqrt(0.05) / 1.05
        while K[0][0] + K[1][1] < cap:
            t = random.uniform(0, 2 * math.pi)
            v = mv(K, [math.cos(t), math.sin(t)])
            K = madd(K, outer(v, v), eta)
        e = eigs(K)
        res.append(2 * math.sqrt(e[0] * e[1]) / (e[0] + e[1]))
    # Linear metric law: g = diag(1, 20) - c I, stopped when trace(K) reaches the same cap.
    lo, hi = 0.0, 1.0
    for _ in range(200):
        c = (lo + hi) / 2
        lo, hi = (c, hi) if 1 / (1 - c) + 1 / (20 - c) < cap else (lo, c)
    r = (20 - lo) / (1 - lo)
    print(f"7. Varied Wills: worst-case alignment {start:.3f} before learning,"
          f" mean {sum(res)/len(res):.3f} after (range {min(res):.3f}..{max(res):.3f});"
          f" linear metric law predicts about {2 * math.sqrt(r) / (1 + r):.3f}")


def exchange():
    worst = 0.0
    for _ in range(1000):
        J, ws = skew(), [rv() for _ in range(5)]
        worst = max(worst, abs(sum(dot(a, mv(J, b)) for a in ws for b in ws)))
    print(f"8. Exchange: 1000 random groups of 5 Wills, net transfer at most {worst:.1e}")


if __name__ == "__main__":
    for e in (convergence, price, fidelity_bound, euler_vs_midpoint, dynamic, tensor,
              tensor_varied, exchange):
        e()
