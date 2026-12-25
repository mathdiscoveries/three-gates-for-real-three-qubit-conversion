"""Exact integer checks of the two worked pairs and the orientation example.

Amplitudes are listed in the order 000, 001, ..., 111 of the bits
(b2, b1, b0). Qubits are named by the positions 2, 1, 0.
"""
from fractions import Fraction
from itertools import product

from ouropen_emit import Emitter

BASIS = list(product((0, 1), repeat=3))
QUBITS = (2, 1, 0)


def bit(b, q):
    return b[2 - q]


def cz(i, j, x):
    """Negate the amplitudes whose bits i and j are both one."""
    return [-a if bit(b, i) and bit(b, j) else a for b, a in zip(BASIS, x)]


def turn(q, x):
    """Apply the quarter turn J = [[0, -1], [1, 0]] to qubit q."""
    out = []
    for b in BASIS:
        k = BASIS.index(tuple(1 - c if 2 - p == q else c
                              for p, c in enumerate(b)))
        out.append(x[k] if bit(b, q) else -x[k])
    return out


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def marginal(q, x):
    """Determinant of the unnormalized reduced matrix of qubit q."""
    s = [[a for b, a in zip(BASIS, x) if bit(b, q) == v] for v in (0, 1)]
    return dot(s[0], s[0]) * dot(s[1], s[1]) - dot(s[0], s[1])**2


def correlation(i, k, x):
    """Unnormalized value of Y_i Y_k, using Y = iJ."""
    return -dot(x, turn(i, turn(k, x)))


def determinant(rows):
    m, out = [[Fraction(a) for a in r] for r in rows], Fraction(1)
    for c in range(len(m)):
        p = next(r for r in range(c, len(m)) if m[r][c])
        if p != c:
            m[c], m[p], out = m[p], m[c], -out
        out *= m[c][c]
        for r in range(c + 1, len(m)):
            f = m[r][c] / m[c][c]
            m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return out


def phase_product(x):
    """Product of the four coordinates z_s, as a pair (real, imaginary)."""
    total = (1, 0)
    powers = [(1, 0), (0, -1), (-1, 0), (0, 1)]
    for s in product((1, -1), repeat=3):
        if s[0] * s[1] * s[2] != 1:
            continue
        z = [0, 0]
        for b, a in zip(BASIS, x):
            sign = 1
            for c, t in zip(b, s):
                sign *= t if c else 1
            re, im = powers[sum(b)]
            z[0] += a * sign * re
            z[1] += a * sign * im
        total = (total[0] * z[0] - total[1] * z[1],
                 total[0] * z[1] + total[1] * z[0])
    return total


def tangent(x):
    """The source and the seven angle derivatives at zero, pulled back."""
    rows = [x] + [turn(q, x) for q in QUBITS]
    y = cz(2, 1, x)
    rows += [cz(2, 1, turn(q, y)) for q in (2, 1)]
    y = cz(1, 0, y)
    rows += [cz(2, 1, cz(1, 0, turn(q, y))) for q in (1, 0)]
    return rows


def flip_bit(q, x):
    """Apply X to qubit q."""
    return [x[BASIS.index(tuple(1 - c if 2 - p == q else c
                                for p, c in enumerate(b)))] for b in BASIS]


def sign_bit(q, x):
    """Apply Z to qubit q."""
    return [-a if bit(b, q) else a for b, a in zip(BASIS, x)]


def spectral_matrix(p, q, x):
    """The matrix a a^T + J^T T T^T J for A = p and B = q."""
    size, spins = dot(x, x), (sign_bit, flip_bit)
    a = [Fraction(dot(x, s(p, x)), size) for s in spins]
    t = [[Fraction(dot(x, s(p, u(q, x))), size) for u in spins]
         for s in spins]
    g = [[dot(r, c) for c in t] for r in t]
    turned = [[g[1][1], -g[1][0]], [-g[0][1], g[0][0]]]
    return [[a[i] * a[j] + turned[i][j] for j in (0, 1)] for i in (0, 1)]


def main():
    out = Emitter()
    x = list(range(1, 9))
    y = cz(1, 0, cz(2, 1, x))
    out.check('target', y == [1, 2, 3, -4, 5, 6, -7, 8], str(y))
    out.emit('norm', dot(x, x), note='Squared length of both vectors')
    for name, v in (('x', x), ('y', y)):
        for q in QUBITS:
            out.emit(f'{name}{q}', marginal(q, v),
                     note=f'Marginal determinant of qubit {q}')
    out.check('strict', all(marginal(q, x) != marginal(q, y)
                            for q in QUBITS))
    out.emit('jacobian', determinant(tangent(x)).numerator,
             note='Determinant of the source and seven derivatives')
    re, im = phase_product(x)
    out.emit('phasere', re, note='Real part of the phase product')
    out.emit('phaseim', im, note='Imaginary part of the phase product')
    flip = [-a if sum(b) % 2 else a for b, a in zip(BASIS, x)]
    out.check('mirror', phase_product(flip) == (re, -im))
    pairs = ((2, 1), (2, 0), (1, 0))
    out.check('mirror_correlations', all(
        correlation(i, k, x) == correlation(i, k, flip) for i, k in pairs))
    w = [int(sum(b) == 1) for b in BASIS]
    out.check('w', {Fraction(correlation(i, k, w), dot(w, w))
                    for i, k in pairs} == {Fraction(2, 3)})
    found = {str(spectral_matrix(p, q, w)) for p in QUBITS for q in QUBITS
             if p != q}
    m = spectral_matrix(2, 1, w)
    out.check('w_symmetric', len(found) == 1 and m[0][1] == m[1][0] == 0)
    out.emit('radius', 1 - 4 * Fraction(marginal(2, w), dot(w, w)**2),
             note='Squared radius of W at each qubit')
    out.emit('reach', max(m[0][0], m[1][1]),
             note='Largest squared radius after one gate from W')
    words = list(product(range(3), repeat=3))
    out.emit('words', len(words), note='Ordered three-gate words')
    out.emit('universal', sum(p[0] != p[1] for p in words),
             note='Words whose first two pairs differ')
    out.save()


if __name__ == '__main__':
    main()
