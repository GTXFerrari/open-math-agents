"""Reproduce the reported counterexample with Python's standard library."""
from itertools import chain, compress
from math import isqrt

n, last, target = 3**16, 839001721, 37296024
# Bit i corresponds to 2*i+1. Strike odd multiples starting at p*p.
s = bytearray([1]) * ((last + 1) // 2)
s[0] = 0
for p in range(3, isqrt(last) + 1, 2):
    if s[p // 2]:
        j = p * p // 2
        s[j::p] = bytes(len(range(j, len(s), p)))

r, earlier, negatives = 1, [], []
for k, p in enumerate(chain([2], compress(range(1, last + 1, 2), s)), 1):
    r = r * p % n
    if k < n:
        if (r - target) % (n // 3) == 0:
            earlier.append((k, r))
        if r == n - target:
            negatives.append(k)

print(k, p, r)
print("Positive candidates modulo 3^15", earlier)
print("All negative matches modulo 3^16", negatives)
if (k, p, r) != (n, last, target):
    raise ValueError("wrong terminal prefix")
if any(a == r for _, a in earlier) or not negatives:
    raise ValueError("unexpected sign counts")
