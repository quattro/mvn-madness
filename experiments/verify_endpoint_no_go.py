"""Check spectral identities and numerically evaluate the endpoint no-go family."""

from __future__ import annotations

from itertools import combinations
from math import acosh, sqrt

import sympy as sp
from scipy.optimize import brentq


def lift(precision, mean, skew):
    dimension = len(mean)
    factors = sp.BlockMatrix(
        [
            [sp.eye(dimension), sp.zeros(dimension, 1), sp.zeros(dimension)],
            [mean.T, sp.ones(1, 1), sp.zeros(1, dimension)],
            [skew - mean * mean.T / 2, -mean, sp.eye(dimension)],
        ]
    ).as_explicit()
    return factors * sp.diag(precision, 1, precision.inv()) * factors.T


def exchange(dimension):
    identity = sp.eye(dimension)
    zero = sp.zeros(dimension)
    column = sp.zeros(dimension, 1)
    return sp.BlockMatrix(
        [
            [zero, column, identity],
            [column.T, sp.ones(1, 1), column.T],
            [identity, column, zero],
        ]
    ).as_explicit()


def spectral_invariants(a, b, u, v, gauge):
    a, b, u, v, gauge = map(sp.sympify, (a, b, u, v, gauge))
    total = (
        (a + 1) * (b + 1) + (b + 1) * u**2 / 2 + (a + 1) * v**2 / 2 + gauge**2
    ) / sp.sqrt(a * b)
    product = (
        a
        + b
        + u**2
        + v**2
        + ((1 + u**2 / 2) ** 2 + (gauge + u * v / 2) ** 2) / a
        + ((1 + v**2 / 2) ** 2 + (gauge - u * v / 2) ** 2) / b
    )
    return total, product


def check_spectral_identities():
    a, b = sp.symbols("a b", positive=True)
    u, v, w = sp.symbols("u v w", real=True)
    skew = sp.Matrix([[0, w], [-w, 0]])
    mean = sp.Matrix([u, v])
    gauge = lift(sp.diag(1 / a, 1 / b), mean, skew)
    swap = exchange(2)
    assert all(sp.cancel(entry) == 0 for entry in gauge * swap * gauge - swap)

    total, product = spectral_invariants(a, b, u, v, w)
    second_symmetric = sum(
        gauge.extract(indices, indices).det()
        for indices in combinations(range(gauge.rows), 2)
    )
    trace = sp.trace(gauge)
    assert sp.cancel(trace - 1 - product) == 0
    assert sp.cancel(second_symmetric + trace + 1 - total**2) == 0

    p, q = sp.symbols("p q", positive=True)
    eigenvalues = [1, p**2, p**-2, q**2, q**-2]
    high = p * q + 1 / (p * q)
    low = p / q + q / p
    assert sp.cancel(high * low - sum(eigenvalues) + 1) == 0
    assert sp.cancel(
        (high + low)**2
        - sum(x * y for x, y in combinations(eigenvalues, 2))
        - sum(eigenvalues)
        - 1
    ) == 0

    product_poly = sp.Poly(product, w)
    assert sp.cancel(product_poly.nth(2) - 1 / a - 1 / b) == 0
    assert sp.cancel(product_poly.nth(1) - u * v * (1 / a - 1 / b)) == 0

    theta_11, theta_12, theta_22 = sp.symbols("theta_11 theta_12 theta_22")
    theta = sp.Matrix([[theta_11, theta_12], [theta_12, theta_22]])
    shear = skew - mean * mean.T / 2
    row = sp.Matrix.hstack(theta, theta * mean, theta * shear.T)
    squared_upper_left = row * row.T
    for index in (0, 1):
        entry = sp.Poly(squared_upper_left[index, index], w)
        assert entry.degree() == 2
        assert sp.cancel(entry.nth(2) - (theta**2)[index, index]) == 0

    base_point = {a: 8, b: 2, u: 0, v: 0, w: 0}
    assert gauge.subs(base_point) == sp.diag(sp.Rational(1, 8), sp.Rational(1, 2), 1, 8, 2)
    assert gauge.diff(w).subs(base_point)[0, 4] == -sp.Rational(1, 8)

    scalar_mean = sp.Symbol("m", real=True)
    variance = sp.Symbol("V", positive=True)
    scalar_gauge = lift(sp.Matrix([[1 / variance]]), sp.Matrix([scalar_mean]), sp.zeros(1))
    swap_scalar = exchange(1)
    assert all(
        sp.cancel(entry) == 0
        for entry in scalar_gauge * swap_scalar * scalar_gauge - swap_scalar
    )
    sigma = sp.sqrt(variance)
    half_plane_cosh = 1 + (scalar_mean**2 / 2 + (sigma - 1)**2) / (2 * sigma)
    assert sp.cancel(sp.trace(scalar_gauge) + 1 - 4 * half_plane_cosh**2) == 0
    print("Verified the spectral, confinement, midpoint, and scalar identities.")


def check_envelope_identity():
    x, y, sw, pw, st, pt = sp.symbols("x y S_w P_w S_t P_t")
    xw, yw = (sw * x - pw) / (x - y), (pw - sw * y) / (x - y)
    xt, yt = (st * x - pt) / (x - y), (pt - st * y) / (x - y)
    assert sp.cancel((xw * yt - yw * xt) * (x - y) - (sw * pt - pw * st)) == 0

    denominator = (sw * x - pw)**2 * (y**2 - 4) + (sw * y - pw)**2 * (x**2 - 4)
    total, product = x + y, x * y
    symmetric = (
        sw**2 * (2 * product**2 - 4 * total**2 + 8 * product)
        - 2 * sw * pw * total * (product - 4)
        + pw**2 * (total**2 - 2 * product - 8)
    )
    assert sp.cancel(denominator - symmetric) == 0

    t = sp.Symbol("t", positive=True)
    total_zero, product_zero = spectral_invariants(t, 2, 0, 0, 0)
    quotient_zero = 8 * sp.diff(total_zero, t)**2 / (total_zero**2 - 2 * product_zero - 8)
    assert sp.cancel(quotient_zero.subs(t, 8) - sp.Rational(49, 928)) == 0

    finite_root = (t + 2) / sp.sqrt(2 * t)
    quotient_infinity = 8 * sp.diff(finite_root, t)**2 / (finite_root**2 - 4)
    assert sp.cancel(quotient_infinity - 2 / t**2) == 0
    print("Verified the distance-envelope identity and its distinct comparison values.")


def check_numerical_envelope():
    t, w, epsilon = sp.symbols("t w epsilon", real=True)
    total, product = spectral_invariants(t, 2, epsilon, epsilon, w)
    evaluate = sp.lambdify(
        (t, w, epsilon),
        [total, product, total.diff(t), product.diff(t), total.diff(w), product.diff(w)],
        "math",
    )

    def branch_terms(scale, gauge, mean):
        s, p, st, pt, sw, pw = evaluate(scale, gauge, mean)
        separation = sqrt(s**2 - 4 * p)
        x = (s + separation) / 2
        y = p / x
        dx, dy = sqrt(x**2 - 4), sqrt(y**2 - 4)
        log_x, log_y = acosh(x / 2), acosh(y / 2)
        x_t = (st * x - pt) / (separation * dx)
        y_t = (pt - st * y) / (separation * dy)
        x_w = (sw * x - pw) / (separation * dx)
        y_w = (pw - sw * y) / (separation * dy)
        energy = 2 * (log_x**2 + log_y**2)
        energy_t = 4 * (log_x * x_t + log_y * y_t)
        energy_w = 4 * (log_x * x_w + log_y * y_w)
        quotient = 8 * (x_w * y_t - y_w * x_t)**2 / (x_w**2 + y_w**2)
        return energy, energy_t, energy_w, quotient

    def stationary_terms(scale, mean):
        center = mean**2 * (scale - 2) / (2 * (scale + 2))
        # This root is a numerical diagnostic within the stationarity bracket.
        gauge = brentq(lambda x: branch_terms(scale, x, mean)[2], 0, center)
        return gauge, branch_terms(scale, gauge, mean)

    for mean in (0.1, 0.01, 0.001):
        gauge, (energy, energy_t, _, quotient) = stationary_terms(8.0, mean)
        lower = stationary_terms(8.0 - 1e-4, mean)[1][0]
        upper = stationary_terms(8.0 + 1e-4, mean)[1][0]
        assert abs((upper - lower) / 2e-4 - energy_t) < 1e-8
        assert abs(quotient - energy_t**2 / energy) < 1e-9

        at_zero = branch_terms(8.0, 0.0, mean)[3]
        at_large_gauge = branch_terms(8.0, 1e4, mean)[3]
        assert at_zero > at_large_gauge
        assert abs(at_large_gauge - 1 / 32) < 1e-6
        print(
            f"{mean=:.3g} {gauge=:.8g} envelope={quotient:.8f} "
            f"zero_gauge={at_zero:.8f} large_gauge={at_large_gauge:.8f}"
        )


def main():
    check_spectral_identities()
    check_envelope_identity()
    check_numerical_envelope()


if __name__ == "__main__":
    main()
