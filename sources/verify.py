#!/usr/bin/env python3
"""Finite probes of the box firefighting law. Standard library only."""

# Standard Library
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod


def require(ok, *case):
    if not ok:
        raise AssertionError(case)


def neighbors(p, free, sides=None):
    for i, value in enumerate(p):
        for step in (-1, 1):
            x = value + step
            if i >= free and x < 0:
                continue
            if sides is None or x < sides[i]:
                yield p[:i] + (x,) + p[i + 1:]


def boundary(points, free):
    return {v for p in points for v in neighbors(p, free)} - points


def partitions(k, cap):
    if not k:
        yield ()
        return
    for first in range(1, min(cap, k) + 1):
        for rest in partitions(k - first, first):
            yield (first,) + rest


def quadrant_minima(limit):
    # Initial-interval compression on each axis gives a Ferrers diagram.
    out = []
    for k in range(limit + 1):
        best = min(len(boundary({(x, y)
                                 for y, width in enumerate(rows)
                                 for x in range(width)}, 0))
                   for rows in partitions(k, k))
        if k:
            # Smallest b with k <= b(b-1)/2.
            require((best - 1) * (best - 2) < 2 * k <= best * (best - 1),
                    k, best)
        out.append(best)
    return out


def compress(points, axis):
    lengths = {}
    for p in points:
        line = p[1 - axis]
        lengths[line] = lengths.get(line, 0) + 1
    out = set()
    for line, size in lengths.items():
        for j in range(size):
            value = (j + 1) // 2 if j % 2 else -(j // 2)
            out.add((value, line) if axis == 0 else (line, value))
    return out


def split(points, free):
    parts = {signs: set() for signs in product((False, True), repeat=free)}
    for p in points:
        signs = tuple(x > 0 for x in p[:free])
        folded = tuple(x - 1 if x > 0 else -x for x in p[:free])
        parts[signs].add(folded + p[free:])
    return list(parts.values())


def check_window(window, free, minima):
    total = tight = 0
    for k in range(1, len(window) + 1):
        for subset in combinations(window, k):
            total += 1
            points = set(subset)
            beta = prev = len(boundary(points, free))
            for axis in range(free):
                points = compress(points, axis)
                now = len(boundary(points, free))
                require(len(points) == k and now <= prev, subset, axis)
                prev = now
            for axis in range(free):
                require(compress(points, axis) == points, subset, axis)
            parts = split(points, free)
            sizes = list(map(len, parts))
            count = 2 ** free
            require(sum(sizes) == k and len(sizes) == count, subset)
            for size in sizes:
                require(2 * abs(count * size - k) <= count * free * beta,
                        subset, sizes, beta)
            lower = sum(minima[size] for size in sizes)
            actual = sum(len(boundary(part, 0)) for part in parts)
            require(lower <= actual <= prev <= beta, subset, sizes, beta)
            tight += lower == beta
    require(total == 2 ** len(window) - 1, total)
    require(tight == {1: 157, 2: 57}[free], free, tight)
    print('free axes, subsets, tight sums', free, total, tight)


def sphere(radius):
    return [p for p in product(range(-radius, radius + 1), repeat=3)
            if sum(map(abs, p)) == radius]


def check_sphere():
    inner = sphere(2)
    outer = {p: 1 << i for i, p in enumerate(sphere(3))}
    require((len(inner), len(outer)) == (18, 38), 'spheres')
    masks = [sum(outer.get(v, 0) for v in neighbors(p, 3)) for p in inner]
    least = []
    total = 0
    for k in range(5, len(inner) + 1):
        best = len(outer)
        for subset in combinations(masks, k):
            total += 1
            union = 0
            for mask in subset:
                union |= mask
            best = min(best, union.bit_count() - k)
        require(best >= 6, k, best)
        least.append(best)
    require(total == sum(comb(18, k) for k in range(5, 19)), total)
    require(total == 258096 and min(least) == 8, total, least)
    print('sphere subsets, minimum excess by sizes 5..18', total, least)


def adjacent(points, sides):
    return {v for p in points for v in neighbors(p, 0, sides)} - points


def feasible(group, start, sides, k):
    # By turn t all outside neighbors of the intrinsic radius-t ball
    # must be defended. Sorting those jobs by first contact suffices.
    ball = {start}
    for turn in range(len(group)):
        edge = adjacent(ball, sides)
        if len(edge - group) > (turn + 1) * k:
            return False
        if ball == group:
            return True
        new = edge & group
        require(new, group, ball)
        ball.update(new)
    raise AssertionError(group)


def check_burns(sides, start, k, expected):
    level = {frozenset([start])}
    for size in range(1, expected + 1):
        count = sum(feasible(group, start, sides, k) for group in level)
        require(bool(count) == (size == expected), sides, start, k, size)
        if count:
            print('box, start, k, minimum burned, saved',
                  sides, start, k, size, prod(sides) - size)
            return
        level = {group.union([v]) for group in level
                 for v in adjacent(group, sides)}
    raise AssertionError((sides, start, k))


def check_wall():
    sides = (60, 6, 6)
    turns = {t: set() for t in range(15, 30)}
    for i, (y, z) in enumerate(product(range(6), repeat=2)):
        turns[15 + i * 15 // 36].add((40, y, z))
    require(all(2 <= len(batch) <= 3 for batch in turns.values()), turns)
    burn = {(0, 0, 0)}
    defended = set()
    for t in range(prod(sides) + 30):
        batch = turns.get(t, set())
        require(batch.isdisjoint(burn | defended), t, batch)
        defended.update(batch)
        new = adjacent(burn, sides) - defended
        if not new and t >= 29:
            break
        burn.update(new)
    else:
        raise AssertionError('no stabilization')
    whole = set(product(*(range(s) for s in sides)))
    saved = whole - burn
    require(len(defended) == 36 and len(saved) == 720 and
            saved == {v for v in whole if v[0] >= 40}, len(saved))
    print('wall placements, survivors including wall', len(defended),
          len(saved))


def check_slab(n, w):
    # Count pairs x+y=h-j by a sliding sum through the first crossing.
    side = isqrt(n)
    require(side * side == n, n)
    layer = volume = 0
    for h in range(n):
        previous = layer
        layer += h + 1 - max(0, h - w + 1)
        volume += layer
        require(layer == comb(h + 2, 2) - comb(max(0, h - w + 2), 2),
                n, w, h, layer)
        if layer >= 2 * n:
            break
    require(previous < 2 * n <= layer, n, w, h)
    direct = sum(comb(h - j + 2, 2) for j in range(min(w, h + 1)))
    require(volume == direct, volume, direct)
    c = Fraction(w, side)
    target = 2 / c + c ** 3 / 24 if c <= 2 else Fraction(4, 3)
    observed = Fraction(volume, side ** 3)
    error = observed / target - 1
    # Independent inversion at b=2. Use the linear branch only when
    # the layer just before truncation has not reached 2n.
    if w * (w + 1) // 2 < 2 * n:
        first = (2 * n + w * (w - 1) // 2 + w - 1) // w - 1
    else:
        first = 2 * side - 1
    require(h == first, n, w, h, first)
    exact = (Fraction(2 * n * n, w) + Fraction(w ** 3, 24)
             if w < 2 * side else Fraction(4 * side ** 3, 3))
    require(error == volume / exact - 1, n, w, error)
    print(n, w, h, volume, f'{float(observed):.9f}',
          f'{float(target):.9f}', f'{float(error):+.9%}')


def main():
    minima = quadrant_minima(15)
    check_window(list(product(range(-2, 3), range(3))), 1, minima)
    check_window(list(product(range(-1, 2), repeat=2)), 2, minima)
    check_sphere()
    check_burns((3, 4, 5), (0, 0, 0), 2, 3)
    check_burns((3, 4, 5), (0, 0, 0), 3, 1)
    check_burns((7, 3, 3), (3, 0, 0), 3, 2)
    check_burns((7, 3, 3), (3, 0, 0), 4, 1)
    check_wall()
    print('n w h volume normalized Lambda_2 signed_relative_error')
    for n in (10 ** 4, 10 ** 6):
        mid = 2 * isqrt(n)
        for width in (isqrt(isqrt(n)), mid - 1, mid, mid + 1,
                      isqrt(isqrt(n ** 3))):
            check_slab(n, width)
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
