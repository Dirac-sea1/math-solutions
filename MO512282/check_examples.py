"""Exact coordinate checks for the two examples in PROOF.md. No dependencies."""

from fractions import Fraction as Q


def require(test, message):
    if not test:
        raise ValueError(message)


def points(scale, *vertices):
    return tuple((Q(x, scale), Q(y, scale)) for x, y in vertices)


def reflected(triangle):
    return tuple((-x, y) for x, y in reversed(triangle))


def sides(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def det(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def longest_squared_after_shear(triangle):
    moved = tuple((x + y, y) for x, y in triangle)
    return max((x - u) ** 2 + (y - v) ** 2 for (x, y), (u, v) in sides(moved))


def certify(polygon, triangles, area, expected):
    """Use counterclockwise vertex lists. Check the fixed-base hypotheses."""
    n = len(polygon)
    require(n == len(set(polygon)), "repeated vertex")
    for a, b in sides(polygon):
        require(all(det(a, b, p) > 0 for p in polygon if p not in (a, b)),
                "not strictly convex in counterclockwise order")

    used = set()
    lengths = []
    for tri in triangles:
        require(det(*tri) == 2 * area > 0, "orientation or area")
        covered = set()
        for a, b in sides(tri):
            require(all(det(a, b, p) >= 0 for p in polygon), "failed enclosure")
            m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
            gaps = [det(p, q, m) for p, q in sides(polygon)]
            require(min(gaps) == 0, "missing midpoint contact")
            if m not in polygon:
                i = gaps.index(0)
                p, q = polygon[i], polygon[(i + 1) % n]
                require(det(a, b, p) == det(a, b, q) == 0, "not flush")
                covered.add(i)
        require(len(covered) >= 2, "too few interior midpoint contacts")
        used.update(covered)
        lengths.append(longest_squared_after_shear(tri))

    if n == 5:
        require(used == {1, 2, 3, 4}, "pentagon coverage")
        require(polygon[0][1] == polygon[1][1] == 0, "remaining base")
        x, y = polygon[2]
        u, v = polygon[4]
        require(y == v > 0 and 2 * y * abs(x - u) == 6 > area,
                "strict lower bound for the remaining base")
    else:
        require(n == 6 and used == set(range(n)), "hexagon coverage")

    require(lengths == expected and len(set(lengths)) == len(triangles),
            "squared longest sides")
    print(f"PASS  N={n}  area={area}  squared maxima=" + ", ".join(map(str, lengths)))


def main():
    pentagon = points(6, (-6, 0), (6, 0), (9, 6), (0, 8), (-9, 6))
    t = points(8, (15, 14), (-21, 6), (5, -6))
    certify(pentagon, [t, reflected(t)], 5, [Q(125, 4), Q(397, 16)])

    hexagon = points(1, (0, 0), (2, 6), (1, 12), (0, 13), (-1, 12), (-2, 6))
    u = points(1, (-3, 0), (3, 0), (0, 18))
    v = points(4, (-11, 63), (-5, -15), (13, 39))
    certify(hexagon, [u, v, reflected(v)], 54, [765, Q(2817, 4), Q(3285, 4)])


if __name__ == "__main__":
    main()
