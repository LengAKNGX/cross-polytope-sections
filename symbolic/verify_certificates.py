"""Reproduce Appendix A with exact rational arithmetic (Python 3.9+)."""

import json
from fractions import Fraction
from math import comb, lcm
from pathlib import Path


def add(left, right):
    result = [Fraction(0)] * max(len(left), len(right))
    for polynomial in (left, right):
        for index, coefficient in enumerate(polynomial):
            result[index] += coefficient
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def scale(polynomial, scalar):
    return [scalar * coefficient for coefficient in polynomial]


def multiply(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def power(polynomial, exponent):
    result = [Fraction(1)]
    for _ in range(exponent):
        result = multiply(result, polynomial)
    return result


def shift(polynomial, offset):
    """Return the coefficients of p(x+offset), starting with the constant."""
    result = [Fraction(0)] * len(polynomial)
    for degree, coefficient in enumerate(polynomial):
        for index in range(degree + 1):
            result[index] += coefficient * comb(degree, index) * offset ** (degree - index)
    return result


def divide_by_x_minus_one(polynomial):
    quotient = [Fraction(0)] * (len(polynomial) - 1)
    quotient[-1] = polynomial[-1]
    for index in range(len(quotient) - 2, -1, -1):
        quotient[index] = polynomial[index + 1] + quotient[index + 1]
    assert polynomial[0] + quotient[0] == 0
    return quotient


def verify():
    h = {1: [Fraction(1)]}
    b = Fraction(1)
    for j in range(1, 8):
        b *= Fraction(2 * j - 1, 2 * j)
        numerator = add([0, 0] + h[j], scale(power([1, 1], j), -b))
        h[j + 1] = divide_by_x_minus_one(numerator)

    endpoint_differences = [
        '-389/16384', '-25671/5000000', '8404853/644972544',
        '1924779387611/64793042714624', '100890627170063/2251799813685248',
        '6310843160645696233/107946249863639334912',
        '116097104130938445121/1638400000000000000000',
    ]
    maximum_degrees = [8, 12, 18, 22, 26, 30, 34]
    stability_pairs = [
        (10077696, 3366005),
        (64793042714624, 141858374140300),
        (140737488355328, 749685970130823),
        (107946249863639334912, 1071632564382858730084),
        (6400000000000000000, 103297104130938445121),
    ]
    rows = []
    for n in range(4, 11):
        m = n - 2
        # A is D_n squared, so all calculations stay in Q[x].
        A = [m + m*m, 2*m, 2]
        plus_one = power([1, 1], m)
        shifted_plus_one = power([m + 1, 1], m)
        N = add(
            multiply(multiply(power([m, 1], 2), shift(h[m], m)), plus_one),
            scale([0, 0] + multiply(shifted_plus_one, h[m]), -1),
        )
        Q = scale(multiply(multiply([m, 2], shifted_plus_one), plus_one), m)
        assert sum(Q) > 0
        if n == 6:
            assert (sum(N), sum(Q)) == (65080, 497664)
        E = n * (n - 1) * (sum(N) / sum(Q)) ** 2
        assert E - Fraction(1, 2) == Fraction(endpoint_differences[n - 4])
        target = Fraction(1, 2) if n < 6 else E
        delta = add(scale(power(Q, 2), target), scale(multiply(A, power(N, 2)), -1))
        shifted_delta = shift(delta, 1)
        first = 0 if n < 6 else 2
        assert len(shifted_delta) - 1 == maximum_degrees[n - 4]
        assert shifted_delta[:first] == [0] * first
        assert all(coefficient > 0 for coefficient in shifted_delta[first:])
        row = {
            'n': n,
            'endpoint_difference': str(E - Fraction(1, 2)),
            'delta_at_1_plus_z': list(map(str, shifted_delta)),
        }

        if n >= 6:
            # C(z)=(1+z)^2 Delta(1+z) - z^2 Q(1+z)^2/128.
            residual = add(
                multiply([1, 2, 1], shifted_delta),
                scale([0, 0] + power(shift(Q, 1), 2), -Fraction(1, 128)),
            )
            assert residual[:2] == [0, 0]
            coefficients = residual[2:]
            assert len(coefficients) - 1 == 4*n - 6
            assert all(coefficient > 0 for coefficient in coefficients)
            denominator = lcm(*(coefficient.denominator for coefficient in coefficients))
            minimum = min(denominator * coefficient for coefficient in coefficients)
            assert (denominator, minimum) == stability_pairs[n - 6]
            row['C_divided_by_z_squared'] = list(map(str, coefficients))
        rows.append(row)
    return rows


if __name__ == '__main__':
    destination = Path(__file__).with_name('certificate_coefficients.json')
    destination.write_text(json.dumps(verify(), indent=2) + '\n', encoding='utf-8')
    print('Verified both tables and wrote', destination.name)
