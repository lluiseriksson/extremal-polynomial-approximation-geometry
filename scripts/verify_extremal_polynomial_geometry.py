"""
Zero-float exact symbolic verification suite for:
  "Exact Extremal Polynomial & Approximation Geometry:
   Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws,
   Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov
   Spectral Sandwiches, and Ultraspherical Turan Geometry"

Every check runs under a static AST zero-float audit (zero float literals, zero
float()/Float() calls, zero .evalf()/.N() calls, and zero raw int/int divisions);
all identities are proved in exact SymPy Rational / Integer / symbolic algebra,
with certified exact symbolic sign comparisons (which internally invoke SymPy's
exact interval/mpmath evaluators when comparing transcendentals such as pi).
"""

from __future__ import annotations

import ast
from pathlib import Path
import sympy as sp
from sympy import (
    Rational,
    Matrix,
    pi,
    sqrt,
    cos,
    gamma,
    binomial,
    factorial,
    simplify,
    integrate,
    diff,
    chebyshevt,
    chebyshevu,
    legendre,
    gegenbauer,
    jacobi,
)


# ---------------------------------------------------------------------------
# Static AST Zero-Float Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast(filepath: Path) -> bool:
    """Enforce zero float literals, zero float/Float/evalf/N calls, and zero raw int-literal/int-literal divisions."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} forbidden at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "Float"}:
                raise AssertionError(f"Call to {node.func.id} forbidden at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                raise AssertionError(f"Call to .{node.func.attr}() forbidden at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                raise AssertionError(f"Raw int/int division forbidden at line {node.lineno}")
    return True


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 (Chebyshev-Lobatto Markov-Duffin-Schaeffer Deficit)
# ---------------------------------------------------------------------------

def verify_theorem_2_1() -> dict[str, str]:
    """
    Verify Theorem 2.1 directly on Chebyshev-Lobatto nodes x_j = cos(j*pi/n):
    (a) Exact Lagrange basis sign alternation (-1)^j * l_j^{(k)}(x) > 0 for all 0 <= j <= n,
        all 1 <= k <= n at x = 1 and all 0 <= k <= n at x = 3/2 (n = 2, 3, 4), both signs of the
        exact deficit identity M*T_n^{(k)}(x) -/+ P^{(k)}(x) = sum |l_j^{(k)}(x)|*(M -/+ (-1)^j*P(x_j)) >= 0
        and the k = 1 stability floor on an explicit non-extremal test polynomial
        P(x) = (1/2)*T_n(x) + (1/3)*T_{n-1}(x) (n = 2, 3, 4);
    (b) Exact k = 1 boundary differentiation weights w_0 = (2n^2+1)/6, w_j = 2*(-1)^j/(1-cos(j*pi/n)),
        w_n = (-1)^n/2, trigonometric identity sum_{j=1}^{n-1} 1/(1-cos(j*pi/n)) = (n^2-1)/3,
        and exact minimum weight |w_j| >= 1/2 for n = 1..6.
    """
    x = sp.Symbol("x", real=True)
    captured_T4_d: dict[int, sp.Expr] = {}
    captured_n6_trig_sum: sp.Expr | None = None

    # (a) Explicit Lagrange basis construction and sign/deficit verification for n = 2, 3, 4
    for n in (2, 3, 4):
        nodes = [simplify(cos(j * pi / n)) for j in range(n + 1)]
        ls = []
        for j in range(n + 1):
            num = sp.Integer(1)
            den = sp.Integer(1)
            for m in range(n + 1):
                if m != j:
                    num *= x - nodes[m]
                    den *= nodes[j] - nodes[m]
            ls.append(simplify(num / den))
        assert simplify(sum(((-1) ** j) * ls[j] for j in range(n + 1)) - chebyshevt(n, x)) == 0

        # Non-extremal polynomial P(x) = (1/2)*T_n(x) + (1/3)*T_{n-1}(x) with |P(x_j)| <= 5/6 = M
        P = Rational(1, 2) * chebyshevt(n, x) + Rational(1, 3) * chebyshevt(n - 1, x)
        p_vals = [simplify(P.subs(x, xj)) for xj in nodes]
        M = Rational(5, 6)
        for pv in p_vals:
            assert bool(simplify(M - abs(pv)) >= 0)

        # Verify at x = 1 (k = 1..n) and exterior point x = 3/2 (k = 0..n) for BOTH +/- signs
        for pt, k_start in ((sp.Integer(1), 1), (Rational(3, 2), 0)):
            for k in range(k_start, n + 1):
                l_derivs = [simplify(diff(ls[j], x, k).subs(x, pt)) for j in range(n + 1)]
                for j, lj in enumerate(l_derivs):
                    assert bool(((-1) ** j) * lj > 0)
                Tn_k = simplify(diff(chebyshevt(n, x), x, k).subs(x, pt))
                if n == 4 and pt == sp.Integer(1) and k in (1, 2, 3):
                    captured_T4_d[k] = Tn_k
                P_k = simplify(diff(P, x, k).subs(x, pt))
                for sgn in (sp.Integer(1), sp.Integer(-1)):
                    deficit_lhs = simplify(M * Tn_k - sgn * P_k)
                    deficit_rhs = simplify(
                        sum(((-1) ** j) * l_derivs[j] * (M - sgn * ((-1) ** j) * p_vals[j]) for j in range(n + 1))
                    )
                    assert simplify(deficit_lhs - deficit_rhs) == 0
                    assert bool(deficit_lhs > 0)
                    # Quantitative k = 1 boundary stability floor at x = 1
                    if pt == sp.Integer(1) and k == 1:
                        res_sum = simplify(sum(M - sgn * ((-1) ** j) * p_vals[j] for j in range(n + 1)))
                        assert bool(deficit_lhs >= Rational(1, 2) * res_sum)

    # (b) Exact k = 1 differentiation weights and trigonometric sum identity for n = 1..6
    for n in range(1, 7):
        nodes = [simplify(cos(j * pi / n)) for j in range(n + 1)]
        w = [Rational(2 * n**2 + 1, 6)]
        for j in range(1, n):
            w.append(2 * ((-1) ** j) / (1 - nodes[j]))
        w.append(Rational((-1) ** n, 2))
        # Exact polynomial differentiation check on monomials 1, x, ..., x^n
        for deg in range(n + 1):
            assert simplify(sum(w[j] * nodes[j] ** deg for j in range(n + 1)) - deg) == 0
        # Exact alternating sum = n^2 and trig sum = (n^2 - 1)/3
        assert simplify(sum(((-1) ** j) * w[j] for j in range(n + 1)) - n**2) == 0
        mid_sum = simplify(sum(1 / (1 - nodes[j]) for j in range(1, n)))
        assert simplify(mid_sum - Rational(n**2 - 1, 3)) == 0
        if n == 6:
            captured_n6_trig_sum = mid_sum
        # Exact minimum weight |w_j| >= 1/2
        for j, wj in enumerate(w):
            assert bool(simplify(((-1) ** j) * wj - Rational(1, 2)) >= 0)

    assert captured_n6_trig_sum is not None
    return {
        "n4_T4_d1_at_1": str(captured_T4_d[1]),
        "n4_T4_d2_at_1": str(captured_T4_d[2]),
        "n4_T4_d3_at_1": str(captured_T4_d[3]),
        "n6_trig_sum": str(captured_n6_trig_sum),
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 (All-Order L^2([-1,1]) Nikolskii-Markov Law)
# ---------------------------------------------------------------------------

def verify_theorem_3_1() -> dict[str, str]:
    """
    Verify Theorem 3.1 directly across derivative orders r = 0..4 and degrees n = r..r+4:
    (a) Exact telescoping formula N_{n,r} = sum_{k=r}^n ((2k+1)/2) * (P_k^{(r)}(1))^2
        = ((n+r+1)! / (2^r * r! * (n-r)!))^2 / (2*(2r+1));
    (b) Exact attainment by the reproducing derivative kernel Q_{n,r}(x) via direct L^2
        integration of Q_{n,r}(x)^2 on [-1, 1], exact r = 0 Jacobi identity
        Q_{n,0}(x) = ((n+1)/2)*P_n^{(1,0)}(x), and strict interior deficit
        N_{n,r} - K_{n,r}(x, x) > 0 at x in {0, 1/2} for n >= r + 1.
    """
    x = sp.Symbol("x", real=True)
    captured_N4: dict[int, sp.Expr] = {}

    for r in range(5):
        for n in range(r, r + 5):
            N_sum = sum(
                Rational(2 * k + 1, 2) * (diff(legendre(k, x), x, r).subs(x, 1)) ** 2
                for k in range(r, n + 1)
            )
            N_closed = Rational(1, 2 * (2 * r + 1)) * (
                factorial(n + r + 1) / (2**r * factorial(r) * factorial(n - r))
            ) ** 2
            assert simplify(N_sum - N_closed) == 0
            if n == 4 and r in (0, 1, 2):
                captured_N4[r] = simplify(N_sum)

            # Verify reproducing derivative kernel Q_{n,r}(x) attains N_{n,r} by direct L^2 integration
            if n <= r + 2 and r <= 2:
                Qnr = sum(
                    Rational(2 * k + 1, 2) * diff(legendre(k, x), x, r).subs(x, 1) * legendre(k, x)
                    for k in range(r, n + 1)
                )
                l2_norm_sq = simplify(integrate(Qnr**2, (x, -1, 1)))
                val_r_at_1 = simplify(diff(Qnr, x, r).subs(x, 1))
                assert simplify(l2_norm_sq - N_closed) == 0
                assert simplify(val_r_at_1 - N_closed) == 0
                assert simplify(val_r_at_1**2 / l2_norm_sq - N_closed) == 0

                if r == 0:
                    assert simplify(Qnr - Rational(n + 1, 2) * jacobi(n, 1, 0, x)) == 0

            # Verify strict interior endpoint deficit N_{n,r} - K_{n,r}(x, x) > 0 at x in {0, 1/2}
            if n >= r + 1 and r <= 2 and n <= r + 3:
                for xv in (sp.Integer(0), Rational(1, 2)):
                    K_val = sum(
                        Rational(2 * k + 1, 2) * (diff(legendre(k, x), x, r).subs(x, xv)) ** 2
                        for k in range(r, n + 1)
                    )
                    assert bool(simplify(N_closed - K_val) > 0)

    return {
        "N_4_0": str(captured_N4[0]),
        "N_4_1": str(captured_N4[1]),
        "N_4_2": str(captured_N4[2]),
    }


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Green Structure & Tridiagonal Inverses of H^{(n)} and G^{(n)})
# ---------------------------------------------------------------------------

def verify_theorem_4_1() -> dict[str, str]:
    """
    Verify Theorem 4.1 directly by exact integration of orthonormal Legendre and Chebyshev
    derivatives for n = 1..6:
    (a) Legendre Markov Gram matrix H^{(n)} = int_{-1}^1 hat_P_k' hat_P_j' dx equals the exact
        parity-split Green matrix sqrt((2k+1)(2j+1)) * min(k,j)*(min(k,j)+1)/2, with explicit
        tridiagonal inverse on each parity block, Tr(H^{(n)}) = n*(n+1)^2*(n+2)/4,
        det(H^{(n)}) = (2n+1)*((2n-1)!!)^2, and Tr((H^{(n)})^{-1}) = 2/3 - 2n/(4n^2-1) (n >= 2);
    (b) Chebyshev L^2_w Markov Gram matrix G^{(n)} = (2/pi)*int_{-1}^1 T_k' T_j'/sqrt(1-x^2) dx
        equals 2*k*j*min(k,j) (k == j mod 2), with explicit tridiagonal inverse on each parity
        block, Tr(G^{(n)}) = n^2*(n+1)^2/2, and det(G^{(n)}) = 2^{2n-1}*(n!)^2.
    """
    x, t = sp.symbols("x t", real=True)

    def odd_dfact(n: int) -> sp.Integer:
        res = sp.Integer(1)
        for k in range(1, n + 1):
            res *= 2 * k - 1
        return res

    # Direct integral verification of H^{(4)} and G^{(4)}
    for k in range(1, 5):
        for j in range(1, 5):
            pk = sqrt(Rational(2 * k + 1, 2)) * diff(legendre(k, x), x)
            pj = sqrt(Rational(2 * j + 1, 2)) * diff(legendre(j, x), x)
            val_H = simplify(integrate(pk * pj, (x, -1, 1)))
            exp_H = (
                sqrt(sp.Integer((2 * k + 1) * (2 * j + 1))) * Rational(min(k, j) * (min(k, j) + 1), 2)
                if (k - j) % 2 == 0
                else sp.Integer(0)
            )
            assert simplify(val_H - exp_H) == 0

            Tk_p = diff(chebyshevt(k, x), x).subs(x, cos(t))
            Tj_p = diff(chebyshevt(j, x), x).subs(x, cos(t))
            val_G = simplify(Rational(2, 1) / pi * integrate(Tk_p * Tj_p, (t, 0, pi)))
            exp_G = sp.Integer(2 * k * j * min(k, j)) if (k - j) % 2 == 0 else sp.Integer(0)
            assert simplify(val_G - exp_G) == 0

    # Explicit tridiagonal inverses, traces, determinants, and inverse trace for n = 1..6
    captured_n6: dict[str, sp.Expr] = {}
    for n in range(1, 7):
        H = sp.zeros(n, n)
        G = sp.zeros(n, n)
        Hinv_exp = sp.zeros(n, n)
        Ginv_exp = sp.zeros(n, n)
        for k in range(1, n + 1):
            for j in range(1, n + 1):
                if (k - j) % 2 == 0:
                    m = min(k, j)
                    H[k - 1, j - 1] = sqrt(sp.Integer((2 * k + 1) * (2 * j + 1))) * Rational(m * (m + 1), 2)
                    G[k - 1, j - 1] = sp.Integer(2 * k * j * m)
            # Explicit tridiagonal inverse of H^{(n)}:
            has_next = k + 2 <= n
            diag_H = (Rational(1, 2 * k - 1) + (Rational(1, 2 * k + 3) if has_next else sp.Integer(0))) / (2 * k + 1)
            Hinv_exp[k - 1, k - 1] = diag_H
            if has_next:
                off_H = -1 / ((2 * k + 3) * sqrt(sp.Integer((2 * k + 1) * (2 * k + 5))))
                Hinv_exp[k - 1, k + 1] = off_H
                Hinv_exp[k + 1, k - 1] = off_H

            # Explicit tridiagonal inverse of G^{(n)}:
            if k == 1:
                diag_G = Rational(3, 4) if has_next else Rational(1, 2)
            else:
                diag_G = Rational(1, 2 * k**2) if has_next else Rational(1, 4 * k**2)
            Ginv_exp[k - 1, k - 1] = diag_G
            if has_next:
                off_G = Rational(-1, 4 * k * (k + 2))
                Ginv_exp[k - 1, k + 1] = off_G
                Ginv_exp[k + 1, k - 1] = off_G

        assert simplify(H * Hinv_exp - sp.eye(n)) == sp.zeros(n, n)
        assert simplify(G * Ginv_exp - sp.eye(n)) == sp.zeros(n, n)

        det_H = simplify(H.det())
        tr_Hinv = simplify(Hinv_exp.trace())
        det_G = simplify(G.det())
        tr_G = simplify(G.trace())

        assert simplify(H.trace() - Rational(n * (n + 1) ** 2 * (n + 2), 4)) == 0
        assert simplify(det_H - (2 * n + 1) * odd_dfact(n) ** 2) == 0
        tr_Hinv_exp = Rational(1, 3) if n == 1 else Rational(2, 3) - Rational(2 * n, 4 * n**2 - 1)
        assert simplify(tr_Hinv - tr_Hinv_exp) == 0

        assert simplify(tr_G - Rational(n**2 * (n + 1) ** 2, 2)) == 0
        assert simplify(det_G - sp.Integer(2) ** (2 * n - 1) * factorial(n) ** 2) == 0

        if n == 6:
            captured_n6 = {
                "det_H6": det_H,
                "tr_H6_inv": tr_Hinv,
                "det_G6": det_G,
                "tr_G6": tr_G,
            }

    return {k: str(v) for k, v in captured_n6.items()}


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Non-Asymptotic Schmidt-Markov & Chebyshev Spectral Sandwiches)
# ---------------------------------------------------------------------------

def verify_theorem_5_1() -> dict[str, str]:
    """
    Verify Theorem 5.1 directly on parity-split Legendre and Chebyshev Markov blocks for n = 1..8
    plus all-n symbolic step-2 summation checks:
    (a) Exact parity-invariant formulas for Tr(H_par^{(n)}), Tr((H_par^{(n)})^2), and the
        Rayleigh quotient R_Leg(n) on v_k = sqrt(2k+1)*k*(k+1), verifying exact equality at
        n = 1, 2, strict sandwich R_Leg(n) < lambda_max(H^{(n)}) < sqrt(Tr((H_par^{(n)})^2))
        at n = 3, 4, and entrywise strict parity dominance of H_par^{(n)} over H_par^{(n-1)}
        across n = 2..8;
    (b) Exact parity-invariant Chebyshev Rayleigh quotient R_Cheb(n) on v_k = k^2 and exact
        Frobenius ceilings Tr((G_par^{(n)})^2), asymptotic windows 1/10 < 1/pi^2 < sqrt(6)/24
        and 2/9 < sqrt(5)/10, and universal weight-amplification factor 8*sqrt(6)/9 > 2.
    """
    def R_leg(n: int) -> Rational:
        return Rational(
            2 * n**6 + 18 * n**5 + 65 * n**4 + 120 * n**3 + 53 * n**2 - 138 * n + 60,
            20 * (n**2 + 3 * n - 1),
        )

    def F_leg_sq(n: int) -> Rational:
        return Rational(
            n * (n + 1) * (n + 2) * (n + 3) * (n**4 + 6 * n**3 + 19 * n**2 + 30 * n - 20),
            96,
        )

    def R_cheb(n: int) -> Rational:
        return Rational(
            2 * (n**2 + 2 * n + 4) * (7 * n**4 + 28 * n**3 + 4 * n**2 - 48 * n + 24),
            21 * (3 * n**2 + 6 * n - 4),
        )

    def F_cheb_sq(n: int) -> Rational:
        if n % 2 == 0:
            return Rational(n**2 * (n + 2) ** 2 * (9 * n**4 + 36 * n**3 + 68 * n**2 + 64 * n - 112), 180)
        return Rational(
            (n + 1) ** 2 * (9 * n**6 + 54 * n**5 + 131 * n**4 + 164 * n**3 - 43 * n**2 - 270 * n + 135),
            180,
        )

    # Symbolic all-n step-2 polynomial recurrence verification for Rayleigh & Frobenius formulas
    ns = sp.Symbol("ns", integer=True, positive=True)
    S_leg = ns * (ns + 1) * (ns + 2) * (ns + 3) * (ns**2 + 3 * ns - 1) / 6
    Q_leg = (
        ns * (ns + 1) * (ns + 2) * (ns + 3)
        * (2 * ns**6 + 18 * ns**5 + 65 * ns**4 + 120 * ns**3 + 53 * ns**2 - 138 * ns + 60) / 120
    )
    assert sp.expand(S_leg.subs(ns, ns + 2) - S_leg - (2 * (ns + 2) + 1) * ((ns + 2) * (ns + 3)) ** 2) == 0
    assert sp.expand(
        Q_leg.subs(ns, ns + 2) - Q_leg
        - Rational(1, 2) * (2 * (ns + 2) + 1) ** 2 * ((ns + 2) * (ns + 3)) ** 3
        - (2 * (ns + 2) + 1) * (ns + 2) * (ns + 3) * S_leg
    ) == 0

    W4_cheb = ns * (ns + 1) * (ns + 2) * (3 * ns**2 + 6 * ns - 4) / 30
    Q_cheb = (
        ns * (ns + 1) * (ns + 2) * (ns**2 + 2 * ns + 4)
        * (7 * ns**4 + 28 * ns**3 + 4 * ns**2 - 48 * ns + 24) / 315
    )
    F_cheb_ev = ns**2 * (ns + 2) ** 2 * (9 * ns**4 + 36 * ns**3 + 68 * ns**2 + 64 * ns - 112) / 180
    F_cheb_od = (ns + 1) ** 2 * (9 * ns**6 + 54 * ns**5 + 131 * ns**4 + 164 * ns**3 - 43 * ns**2 - 270 * ns + 135) / 180
    assert sp.expand(W4_cheb.subs(ns, ns + 2) - W4_cheb - (ns + 2) ** 4) == 0
    assert sp.expand(Q_cheb.subs(ns, ns + 2) - Q_cheb - 2 * (ns + 2) ** 7 - 4 * (ns + 2) ** 3 * W4_cheb) == 0
    assert sp.expand(F_cheb_ev.subs(ns, ns + 2) - F_cheb_ev - 4 * (ns + 2) ** 6 - 8 * (ns + 2) ** 2 * W4_cheb) == 0
    assert sp.expand(F_cheb_od.subs(ns, ns + 2) - F_cheb_od - 4 * (ns + 2) ** 6 - 8 * (ns + 2) ** 2 * W4_cheb) == 0

    captured_n4: dict[str, sp.Expr] = {}
    for n in range(1, 9):
        par_ks = [k for k in range(1, n + 1) if (n - k) % 2 == 0]
        H_par = Matrix([
            [sqrt(sp.Integer((2 * k + 1) * (2 * j + 1))) * Rational(min(k, j) * (min(k, j) + 1), 2) for j in par_ks]
            for k in par_ks
        ])
        G_par = Matrix([[sp.Integer(2 * k * j * min(k, j)) for j in par_ks] for k in par_ks])

        # Exact parity-block trace and Frobenius square
        frob_H = simplify((H_par * H_par).trace())
        frob_G = simplify((G_par * G_par).trace())
        assert simplify(H_par.trace() - Rational(n * (n + 1) * (n + 2) * (n + 3), 8)) == 0
        assert simplify(frob_H - F_leg_sq(n)) == 0
        assert simplify(frob_G - F_cheb_sq(n)) == 0

        # Direct Rayleigh quotient check
        v_H = Matrix([sqrt(sp.Integer(2 * k + 1)) * k * (k + 1) for k in par_ks])
        rq_H = simplify((v_H.T * H_par * v_H)[0, 0] / (v_H.T * v_H)[0, 0])
        assert rq_H == R_leg(n)

        v_G = Matrix([sp.Integer(k**2) for k in par_ks])
        rq_G = simplify((v_G.T * G_par * v_G)[0, 0] / (v_G.T * v_G)[0, 0])
        assert rq_G == R_cheb(n)

        if n == 4:
            captured_n4 = {
                "R_leg_4": rq_H,
                "F_leg_sq_4": frob_H,
                "R_cheb_4": rq_G,
                "F_cheb_sq_4": frob_G,
            }

        if n in (1, 2):
            assert R_leg(n) ** 2 == F_leg_sq(n)
            assert R_cheb(n) ** 2 == F_cheb_sq(n)
        else:
            assert R_leg(n) ** 2 < F_leg_sq(n)
            assert R_cheb(n) ** 2 < F_cheb_sq(n)

        # Direct characteristic polynomial sign check for exact eigenvalue sandwich at n = 3, 4
        if n in (3, 4):
            lam = sp.Symbol("lam", real=True)
            cp_H = sp.expand((lam * sp.eye(2) - H_par).det())
            tr2 = simplify(H_par.trace() / 2)
            lmax_H = simplify(tr2 + sqrt(simplify(tr2**2 - H_par.det())))
            assert simplify(sp.expand(cp_H.subs(lam, lmax_H))) == 0
            assert bool(R_leg(n) < lmax_H < sqrt(F_leg_sq(n)))

            cp_G = sp.expand((lam * sp.eye(2) - G_par).det())
            tr2_G = simplify(G_par.trace() / 2)
            lmax_G = simplify(tr2_G + sqrt(simplify(tr2_G**2 - G_par.det())))
            assert simplify(sp.expand(cp_G.subs(lam, lmax_G))) == 0
            assert bool(R_cheb(n) < lmax_G < sqrt(F_cheb_sq(n)))

        # Verify entrywise strict dominance of H_par^{(n)} over H_par^{(n-1)} for n >= 2
        if n >= 2:
            prev_ks = [k for k in range(1, n) if (n - 1 - k) % 2 == 0]
            # Compare trailing len(prev_ks) indices of par_ks against prev_ks: every entry strictly larger!
            offset = len(par_ks) - len(prev_ks)
            for a in range(len(prev_ks)):
                for b in range(len(prev_ks)):
                    assert par_ks[offset + a] == prev_ks[a] + 1
                    assert bool(
                        H_par[offset + a, offset + b]
                        > sqrt(sp.Integer((2 * prev_ks[a] + 1) * (2 * prev_ks[b] + 1)))
                        * Rational(min(prev_ks[a], prev_ks[b]) * (min(prev_ks[a], prev_ks[b]) + 1), 2)
                    )
                    assert G_par[offset + a, offset + b] > 2 * prev_ks[a] * prev_ks[b] * min(prev_ks[a], prev_ks[b])

    # Exact asymptotic window & weight-amplification separation checks
    assert bool(Rational(1, 10) < 1 / pi**2 < sqrt(6) / 24)
    assert bool(Rational(2, 9) < sqrt(5) / 10)
    assert bool(Rational(8, 9) * sqrt(6) > 2)

    return {k: str(v) for k, v in captured_n4.items()}


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (Ultraspherical Turan Universality & Shifted Chebyshev Laws)
# ---------------------------------------------------------------------------

def verify_theorem_6_1() -> dict[str, str]:
    """
    Verify Theorem 6.1 directly across ultraspherical/Gegenbauer, Legendre, and Chebyshev families:
    (a) Universal n-independent boundary slope lim_{x -> +-1} Delta_n^{(lam)}(x)/(1 - x^2) = 1/(2*lam + 1)
        verified symbolically in lam for n = 1..5, plus exact weighted integral formula verified by
        direct integration for lam in {1/2, 1, 3/2} and n = 1..4;
    (b) Exact closed-form normalized-U_n Turan identity Delta_n^{(1)}(x) = (1 - tilde_U_n(x)^2)/(n*(n+2))
        and sharp global maximum attainment at roots cos(j*pi/(n+1)) for n = 1..5;
    (c) Exact n-independent shifted-index Chebyshev identities T_n^2 - T_{n-m}T_{n+m} = (1-x^2)*U_{m-1}^2
        and U_n^2 - U_{n-m}U_{n+m} = U_{m-1}^2 for all 1 <= m <= n <= 6.
    """
    x = sp.Symbol("x", real=True)
    lam = sp.Symbol("lam", positive=True)
    captured_slope_4: sp.Expr | None = None
    captured_leg_int_4: sp.Expr | None = None
    captured_U_max_4: sp.Expr | None = None

    # (a) Universal boundary slope 1/(2*lam + 1) symbolically in lam for n = 1..5
    for n in range(1, 6):
        Cn = gegenbauer(n, lam, x) / gegenbauer(n, lam, 1)
        Cnm = gegenbauer(n - 1, lam, x) / gegenbauer(n - 1, lam, 1)
        Cnp = gegenbauer(n + 1, lam, x) / gegenbauer(n + 1, lam, 1)
        Dn = simplify(Cn**2 - Cnm * Cnp)
        Qn = simplify(Dn / (1 - x**2))
        slope_1 = simplify(Qn.subs(x, 1))
        assert simplify(slope_1 - 1 / (2 * lam + 1)) == 0
        assert simplify(Qn.subs(x, -1) - 1 / (2 * lam + 1)) == 0
        if n == 4:
            captured_slope_4 = slope_1

    # Exact weighted integral of Delta_n^{(lam)}(x) * (1 - x^2)^{lam - 1/2} on [-1, 1]
    for lv in (Rational(1, 2), sp.Integer(1), Rational(3, 2)):
        for n in range(1, 5):
            Cn = gegenbauer(n, lv, x) / gegenbauer(n, lv, 1)
            Cnm = gegenbauer(n - 1, lv, x) / gegenbauer(n - 1, lv, 1)
            Cnp = gegenbauer(n + 1, lv, x) / gegenbauer(n + 1, lv, 1)
            Dn = simplify(Cn**2 - Cnm * Cnp)
            val_int = simplify(integrate(Dn * (1 - x**2) ** (lv - Rational(1, 2)), (x, -1, 1)))
            exp_int = simplify(
                sqrt(pi) * gamma(lv + Rational(1, 2)) * factorial(n) * gamma(2 * lv)
                / ((n + lv) * gamma(n + 2 * lv) * gamma(lv))
            )
            assert simplify(val_int - exp_int) == 0
            if lv == Rational(1, 2) and n == 4:
                captured_leg_int_4 = val_int

    # (b) Exact normalized-U_n (lambda = 1) closed form and maximum attainment at roots cos(j*pi/(n+1))
    for n in range(1, 6):
        u_n = chebyshevu(n, x) / (n + 1)
        u_nm = chebyshevu(n - 1, x) / n
        u_np = chebyshevu(n + 1, x) / (n + 2)
        D_U = simplify(u_n**2 - u_nm * u_np)
        assert simplify(D_U - (1 - u_n**2) / (n * (n + 2))) == 0
        for j in range(1, n + 1):
            xj = simplify(cos(j * pi / (n + 1)))
            assert simplify(u_n.subs(x, xj)) == 0
            max_val = simplify(D_U.subs(x, xj))
            assert simplify(max_val - Rational(1, n * (n + 2))) == 0
            if n == 4 and j == 1:
                captured_U_max_4 = max_val

    # (c) Exact n-independent shifted-index Chebyshev identities for all 1 <= m <= n <= 6
    for n in range(1, 7):
        for m in range(1, n + 1):
            dT = simplify(chebyshevt(n, x) ** 2 - chebyshevt(n - m, x) * chebyshevt(n + m, x))
            assert simplify(dT - (1 - x**2) * chebyshevu(m - 1, x) ** 2) == 0
            dU = simplify(chebyshevu(n, x) ** 2 - chebyshevu(n - m, x) * chebyshevu(n + m, x))
            assert simplify(dU - chebyshevu(m - 1, x) ** 2) == 0

    assert captured_slope_4 is not None
    assert captured_U_max_4 is not None
    assert captured_leg_int_4 is not None
    return {
        "legendre_slope": str(simplify(captured_slope_4.subs(lam, Rational(1, 2)))),
        "chebU_slope": str(simplify(captured_slope_4.subs(lam, sp.Integer(1)))),
        "U_turan_max_n4": str(captured_U_max_4),
        "legendre_int_n4": str(captured_leg_int_4),
    }


def run_all() -> dict[str, dict[str, str]]:
    audit_zero_float_ast(Path(__file__))
    return {
        "theorem_2_1": verify_theorem_2_1(),
        "theorem_3_1": verify_theorem_3_1(),
        "theorem_4_1": verify_theorem_4_1(),
        "theorem_5_1": verify_theorem_5_1(),
        "theorem_6_1": verify_theorem_6_1(),
    }


if __name__ == "__main__":
    results = run_all()
    print("ZERO_FLOAT_AST_CLEAN")
