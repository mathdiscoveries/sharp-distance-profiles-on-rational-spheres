"""Recompute the finite diagnostics with the standard library."""

# Standard Library
from collections import Counter
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from itertools import permutations, product
from math import fsum, gcd, isqrt, log, sqrt

if not __debug__:
    raise RuntimeError('Run without optimization so all checks execute.')


def representatives(limit):
    # Odd leg h-2r positive, with even legs 2a >= 2b >= 0.
    pairs = {}
    for a in range(limit // 2 + 1):
        for b in range(a + 1):
            n = a * a + b * b
            if 4 * n > limit**2:
                break
            pairs.setdefault(n, []).append((a, b))
    for h in range(1, limit + 1, 2):
        for r in range(h // 2 + 1):
            for a, b in pairs.get(r * (h - r), ()):
                x = h - 2 * r
                if gcd(x, a, b, h) == 1:
                    yield x, 2 * a, 2 * b, h


def signed(legs):
    for p in sorted(set(permutations(legs))):
        yield from product(*[(a, -a) if a else (0,) for a in p])


def allowed(v, j):
    return all(a % (1 << j) for a in v[:3])


def pairing(v, w):
    a, b, c, h = v
    x, y, z, k = w
    return h * k - a * x - b * y - c * z


def null(w):
    assert w[3] > 0 and pairing(w, w) == 0 and gcd(*w) == 1


def frame(v, partners):
    t = next(w for w in partners if pairing(v, w) == 1)
    # Projecting each spatial coordinate vector off the null plane
    # bounds the corresponding coordinate of a perpendicular unit.
    bounds = [isqrt(1 + 2 * x * y) for x, y in zip(v[:3], t[:3])]
    units = {}
    for x, y, z in product(*(range(-a, a + 1) for a in bounds)):
        ht, rem = divmod(x * v[0] + y * v[1] + z * v[2], v[3])
        u = (x, y, z, ht)
        if rem == 0 and pairing(u, t) == 0 and pairing(u, u) == -1:
            units[z % 2] = u
    basis = v, t, units[1], units[0]
    parity = [tuple(a % 2 for a in w) for w in basis]
    assert parity == [(1, 0, 0, 1), (0, 1, 0, 1),
                      (0, 0, 1, 0), (1, 1, 0, 1)]
    gram = [[pairing(a, b) for a in basis] for b in basis]
    assert gram == [[0, 1, 0, 0], [1, 0, 0, 0],
                    [0, 0, -1, 0], [0, 0, 0, -1]]
    return tuple(zip(*basis))


def two_squares(n):
    for x in range(isqrt(n) + 1):
        y = isqrt(n - x * x)
        if x * x + y * y == n:
            yield x, y


def split(n):
    e = (n & -n).bit_length() - 1
    return e, n >> e


def row(v, j, e):
    m = 1 << (j - 1)
    a, b = v[1] % (2 * m), v[2] % (2 * m)
    if e <= 2 * j - 4:
        return True
    if e == 2 * j - 3:
        return (a, b) not in ((0, 0), (m, m))
    if e == 2 * j - 2:
        return m not in (a, b)
    return 0 not in (a, b)


def changes(n, j, s, r):
    # Include every subset of the two optional changes.
    yield 1, s, r
    e, u = split(n)
    if e == 0:
        yield 1 + 2 * r + 2 * n, s, r + 2 * n
        return
    k = (e + 1) // 2
    if k == j - 1 and e % 2:
        yield 1, r, s
    if k > j - 2:
        return

    def change(t):
        a, rem = divmod(t, 1 << k)
        assert rem == 0
        if a % 2:
            return 0, -t
        assert e % 2
        return 4 * (a + u), t + (2 * u << k)

    dc, x = change(s)
    dd, y = change(r)
    yield 1 + dc, x, r
    yield 1 + dd, s, y
    yield 1 + dc + dd, x, y


def witness_checks(v, basis, n, j, reps, stats):
    best = None
    for s, r in reps:
        has_prime = gcd(split(n)[1], s, r) > 1
        for c, x, y in changes(n, j, s, r):
            assert 2 * n * c == x * x + y * y and gcd(c, n, x, y) == 1
            w = tuple(c * a + n * b + x * u + y * z
                      for a, b, u, z in basis)
            null(w)
            assert pairing(v, w) == n
            if has_prime and c != 1:
                stats['shared'] += 1
            if allowed(w, j) and (best is None or w[3] < best):
                best = w[3]
    return best


def spectra(small):
    centers = [v for v in small if v[3] <= 31]
    assert len(centers) == 41
    partners = [(*xyz, h) for a, b, c, h in centers
                for xyz in signed((a, b, c)) if xyz[1] % 2]
    bases = [frame(v, partners) for v in centers]
    records = {}
    for n in range(1, 641):
        e, u = split(n)
        reps = list(two_squares(2 * n))
        assert bool(reps) == bool(list(two_squares(u)))
        records[n] = e, u, reps
    for j in (3, 4, 5):
        rivals = [(*xyz, h) for a, b, c, h in small
                  if allowed((a, b, c), j) for xyz in signed((a, b, c))]
        reference = {3: (370224, 8611, 4510), 4: (463488, 8988, 5166),
                     5: (523560, 9048, 5330)}
        for w in rivals:
            null(w)
        stats = Counter()
        for v, basis in zip(centers, bases):
            a, b, c, h = v
            seen = set()
            for x, y, z, k in rivals:
                n = h * k - a * x - b * y - c * z
                if 1 <= n <= 640:
                    seen.add(n)
            for n, (e, u, reps) in records.items():
                ok = bool(reps) and row(v, j, e)
                assert n not in seen or ok, (j, v, n)
                best = witness_checks(v, basis, n, j, reps, stats)
                assert (best is not None) == ok, (j, v, n)
                if ok and n not in seen:
                    assert best > 601
                    stats['missing'] += 1
                stats['predicted'] += ok
                stats['observed'] += n in seen
                if u in (1, 3, 5, 9):
                    stats['odd', u] += 1
        assert stats['shared'] and stats['predicted'] == (
            stats['observed'] + stats['missing'])
        counts = len(rivals), stats['observed'], stats['shared']
        assert counts == reference[j] and not stats['missing']
        assert [stats['odd', u] for u in (1, 3, 5, 9)] == [
            410, 328, 328, 287
        ]
        print('pairings', j, len(rivals), dict(stats))


def primitive(x, y, z):
    d = gcd(x, y, z)
    return x // d, y // d, z // d


def clip(polygon, a, b, c):
    # Homogeneous normal coordinates. Retain dot >= 0.
    values = [a * x + b * y + c * z for x, y, z in polygon]
    if min(values) >= 0:
        return polygon
    result = []
    prev, t = polygon[-1], values[-1]
    for cur, s in zip(polygon, values):
        if s * t < 0:
            l, r = abs(s), abs(t)
            result.append(primitive(l * prev[0] + r * cur[0],
                                    l * prev[1] + r * cur[1],
                                    l * prev[2] + r * cur[2]))
        if s >= 0:
            result.append(cur)
        prev, t = cur, s
    return result


def min_plane(points):
    # In the ordered positive chamber, construct each vertex's normal
    # cone by intersecting exact half planes in the chart x = 1.
    ans = Q(2)
    normals = set()
    for a, b, c, h in points:
        polygon = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
        for u, v, w, k in points:
            polygon = clip(polygon, a * k - u * h, b * k - v * h,
                           c * k - w * h)
        assert len(polygon) >= 3
        for x, y, z in polygon:
            assert x >= y >= z >= 0 and x
            offset = a * x + b * y + c * z
            value = Q(offset**2, h**2 * (x * x + y * y + z * z))
            if value < ans:
                ans, normals = value, set()
            if value == ans:
                normals.update(signed((x, y, z)))
    return ans, normals


def hulls(small):
    for j in (3, 4):
        for top in (91, 161, 211):
            height = max(k for k in range(1, top + 1)
                         if any(allowed((x, y, k - 1), j)
                                for x, y in two_squares(2 * k - 1)))
            assert height == {91: 91, 161: 159, 211: 211}[top]
            for f in (Q(0), Q(1, 2), Q(3, 4), Q(9, 10)):
                pts = [(*sorted(v[:3], reverse=True), v[3])
                       for v in small if f * top <= v[3] <= top
                       and allowed(v, j)]
                dist, axes = min_plane(pts)
                print('hull', j, top, f, height, height >= f * top,
                      dist, sorted(axes))
                assert height >= f * top
                assert dist == Q(height - 1, height)**2
                assert axes == set(signed((1, 0, 0)))


def catalan():
    # Integrate (-log x) times the geometric expansion of 1/(1+x^2)
    # in (1-x^2)/2. The remainder after n terms is <= 2^-n.
    n = 84
    weights = [Q(1, (2 * k + 1)**2) for k in range(n)]
    total = Q(0)
    for k in range(n):
        total += weights[0] / (2 << k)
        weights = [u - v for u, v in zip(weights, weights[1:])]
    return total, total + Q(1, 1 << n)


def root_bounds(q):
    scale = 10**22
    a = isqrt(q.numerator * scale**2 // q.denominator)
    return Q(a, scale), Q(a + 1, scale)


def tent(left, right):
    # J(2) = (left+right)*(right-left)^3/48 for a full tent.
    a, b = root_bounds(left)
    c, d = root_bounds(right)
    assert c > b
    return (a + c) * (c - b)**3 / 48, (b + d) * (d - a)**3 / 48


def profiles(g):
    half = Q(1, 2) / g[1], Q(1, 2) / g[0]
    expected = {
        Q(0): '-0.17058500995374',
        Q(49, 100): '0',
        Q(1, 2): '0',
        Q(501, 1000): '0.00000001086304',
        Q(3, 4): '0.10566706384398',
    }
    for f, reference in expected.items():
        central, low, high = Q(0), Q(0), Q(0)
        for a, b in product(range(0, 8, 2), repeat=2):
            if (a - b) % 4:
                continue
            v = (1, a, b)
            central += Q(1, 12 if f == 0 and allowed(v, 3) else 6)
            seq = [n for n in range(1, 66) if row(v, 3, split(n)[0])
                   and list(two_squares(split(n)[1]))]
            assert seq[-1] == 65
            for x, y in zip(seq, seq[1:]):
                if f * y > x:
                    l, r = tent(2 * x / f, Q(2 * y))
                    low += l
                    high += r
        kmin = 3 * (central + low) / (8 * g[1])
        kmax = 3 * (central + high) / (8 * g[0])
        delta = kmin - half[1], kmax - half[0]
        assert delta[1] - delta[0] < Q(1, 10**15)
        if f == 0:
            assert central == Q(11, 12) and low == high == 0
        elif f <= Q(1, 2):
            assert delta[0] <= 0 <= delta[1]
        else:
            assert delta[0] > 0
        assert all(abs(x - Q(reference)) < Q(1, 10**14) for x in delta)
        print('profile', f, 'mean J central', central / 8,
              'annular', float(low / 8), 'K', float(kmin),
              'change', tuple(map(float, delta)))


def normalization(g):
    counts = Counter()
    for a, b, c, h in representatives(1601):
        # Three odd-leg positions, two odd signs, and even-leg orbit.
        counts[h] += 6 * (1 if b == c else 2) * (2 if b else 1) * (
            2 if c else 1)
    assert counts[1] == 6
    for x in (201, 601, 1601):
        total = fsum(counts[h] / h**2 for h in range(1, x + 1))
        residual = total - 3 * log(x) / float(g[0])
        print('sum', x, total, residual)
        reference = {201: 3.8848881230, 601: 3.8732232830,
                     1601: 3.8709342004}
        assert abs(residual - reference[x]) < 1e-10


def circle_points(bound):
    yield 0, 1, 1
    yield 1, 0, 1
    for a in range(2, isqrt(bound) + 1):
        for b in range(1 + a % 2, a, 2):
            h = a * a + b * b
            if h > bound:
                break
            if gcd(a, b) == 1:
                x, y = a * a - b * b, 2 * a * b
                yield x, y, h
                yield y, x, h


def circle():
    for m in (101, 301, 701):
        t = ((D(m) + D('0.5'))**2 + 1) / 2
        r = (2 / t).sqrt() - 10 / t
        x, y = r * (1 - r * r / 4).sqrt(), 1 - r * r / 2
        assert 2 * r > (2 / t).sqrt()
        above = D(2).sqrt()
        assert above < 10
        # A non-north center contributing to TM would require
        # sqrt(h) >= (sqrt(2) - sqrt(2/t))/r, including reflected signs.
        lower = (above - (2 / t).sqrt()) / r
        assert lower > 0 and (2 * t).sqrt() / lower < 10
        closest = [D(100), D(100)]
        model = [D(0), D(0)]
        for a, b, h in circle_points(int(t)):
            # Reflection in either axis can only increase distance.
            dist = ((x - D(a) / h)**2 + (y - D(b) / h)**2).sqrt()
            for i in (0, 1):
                present = i == 0 or 4 * h >= t
                if present:
                    closest[i] = min(closest[i], t * dist)
                gap = (2 * t / h).sqrt() - t * dist
                if present:
                    gap = min(gap, t * dist)
                model[i] = max(model[i], gap)
        for i in (0, 1):
            assert abs(model[i] - 10) < D('1e-22')
            error = closest[i] - model[i]
            print('circle', m, Q(i, 4), t, closest[i], model[i], error)
            reference = {101: '0.502912260613', 301: '0.500883732081',
                         701: '0.500366648192'}
            assert abs(D(reference[m]) - error) < D('1e-12')


if __name__ == '__main__':
    data = list(representatives(601))
    spectra(data)
    hulls(data)
    interval = catalan()
    profiles(interval)
    normalization(interval)
    with localcontext() as context:
        context.prec = 36
        circle()
