"""Check the window example and the two central radial integrals."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd

from ouropen_emit import Emitter

out = Emitter()
j = 3
modulus = 2**j
height = 2*modulus - 1
lower = Q(9, 10)*height
heights = [n for n in range(1, height+1) if n >= lower and n % 2]
out.check('single odd height', heights == [height])
legs = [v for v in combinations_with_replacement(range(1, height), 3)
        if sum(a*a for a in v) == height**2 and gcd(*v, height) == 1
        and all(a % modulus for a in v)]
out.check('two ordered triples', len(legs) == 2)
for key, triple in zip(('first', 'second'), legs):
    out.emit(key, ','.join(map(str, triple)))
remainders = [height**2-c*c for c in range(1, height)
              if 3*c*c >= height**2]
out.emit('remainders', ','.join(map(str, remainders)))
diagonal = max(map(sum, legs))
pole = max(max(v) for v in legs)
out.emit('diagonal', diagonal)
out.emit('pole', pole)
out.emit('diagSquare', diagonal**2)
out.emit('poleSquare', 3*pole**2)
out.check('strict distance comparison', diagonal**2 < 3*pole**2)


def primitive(x):
    """Integral of 2u(1-u)^2 after substituting r = sqrt(2) u."""
    return x**2 - Q(4, 3)*x**3 + x**4/2


half = Q(1, 2)
excluded = primitive(Q(1))
included = half**4/2 + excluded - primitive(half)
out.check('central integrals', excluded == Q(1, 6) and 2*included == excluded)
q = 2**(j-2)
fraction = Q(2*q-1, 2*q*q)
constant = 3*(excluded*fraction + included*(1-fraction))
out.emit('numerator', constant.numerator)
out.emit('denominator', constant.denominator)
out.save()
