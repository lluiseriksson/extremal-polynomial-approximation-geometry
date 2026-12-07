"""Pytest suite for exact zero-float verification of Theorems 2.1 through 6.1."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_extremal_polynomial_geometry as vepg


def test_zero_float_ast_audit() -> None:
    assert vepg.audit_zero_float_ast(ROOT / "scripts" / "verify_extremal_polynomial_geometry.py")
    assert vepg.audit_zero_float_ast(Path(__file__))


def test_theorem_2_1_cheb_lobatto_markov_deficit() -> None:
    res = vepg.verify_theorem_2_1()
    assert res["n4_T4_d1_at_1"] == "16"
    assert res["n4_T4_d2_at_1"] == "80"
    assert res["n4_T4_d3_at_1"] == "192"
    assert res["n6_trig_sum"] == "35/3"


def test_theorem_3_1_all_order_nikolskii_markov() -> None:
    res = vepg.verify_theorem_3_1()
    assert res["N_4_0"] == "25/2"
    assert res["N_4_1"] == "600"
    assert res["N_4_2"] == "19845/2"


def test_theorem_4_1_green_tridiagonal_markov_matrices() -> None:
    res = vepg.verify_theorem_4_1()
    assert res["det_H6"] == "1404728325"
    assert res["tr_H6_inv"] == "250/429"
    assert res["det_G6"] == "1061683200"
    assert res["tr_G6"] == "882"


def test_theorem_5_1_schmidt_chebyshev_spectral_sandwiches() -> None:
    res = vepg.verify_theorem_5_1()
    assert res["R_leg_4"] == "95"
    assert res["F_leg_sq_4"] == "9135"
    assert res["R_cheb_4"] == "2320/17"
    assert res["F_cheb_sq_4"] == "18688"


def test_theorem_6_1_ultraspherical_turan_geometry() -> None:
    res = vepg.verify_theorem_6_1()
    assert res["legendre_slope"] == "1/2"
    assert res["chebU_slope"] == "1/3"
    assert res["U_turan_max_n4"] == "1/24"
    assert res["legendre_int_n4"] == "2/9"
