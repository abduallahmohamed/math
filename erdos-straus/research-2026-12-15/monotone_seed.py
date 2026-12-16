"""Strict descent. Run with assertions enabled, from the archive directory."""
from fractions import Fraction
from math import ceil, gcd
from closure_check import cert, ff, divs


def info(p, d, q):
    assert d > 0 and q > 0 and d % 4 == q % 4 == 3
    n, m, h = (p+d)//4, (p*q+1)//4, (d*q-1)//4
    assert m == q*n-h and gcd(n, m) == gcd(n, h)
    return n, m, h, n*n % h, gcd(n, m)


def check(p, d, q):
    n, m, h, e, _ = info(p, d, q)
    assert e == 0 and n*m % h == 0
    den = n, n*m//h, p*m
    assert sum(Fraction(1, x) for x in den) == Fraction(4, p)
    return den


def targets(p):
    out = set()
    for d in range(3, p, 4):
        n = (p+d)//4
        for h in divs(n*n):
            q, rem = divmod(4*h+1, d)
            if rem:
                continue
            x, y, z = check(p, d, q)
            other = 4*y-p
            assert other > p and check(p, other, q) == (y, x, z)
            out.update(((d, q), (other, q)))
    return sorted(out)


def seed(p):
    cert(p)
    assert p % 24 == 1
    nu = next(i for i in range(2, p) if pow(i, p//2, p) == p-1)
    z = (Fraction((p+3)**2, 4*nu)+1)/3
    u = 4*p-5
    v = 8*ceil(max(z-3+4*nu, Fraction(4*(p+1), 3))/8)
    return u+v, u+2*v


def step(p, state, r, t):
    d, q = state
    nxt = d-4*r, q-4*r*t
    _, _, h, _, g = info(p, d, q)
    _, _, hh, _, gg = info(p, *nxt)
    assert t > 0 and r > 1 and g % r == gg % r == 0 and h > hh
    return nxt


def route(p, d, q):
    h = info(p, d, q)[2]
    f = ff(h)
    r = min(x for x in f if f.count(x) % 2 and pow(x, p//2, p) == p-1)
    u, v = 2*d-q, q-d
    a, b = int(u % 8 != 7), int(v % 8 != 0)
    x, y = seed(p)
    i, rem = divmod(2*x-y-u-4*r*a, 8)
    j, rem2 = divmod(y-x-v-4*r*b, 8)
    assert min(i, j) >= 0 and rem == rem2 == 0
    state = x, y
    for k, t, count in [(2, 1, i), (2, 2, j), (r, 1, a), (r, 2, b)]:
        for _ in range(count):
            state = step(p, state, k, t)
    assert state == (d, q)


def incoming(p, pairs):
    edges = bad = equal = weak = 0
    for d, q in pairs:
        n, _, h, _, g = info(p, d, q)
        for r in sorted(set(ff(g))):
            for t in (1, 2):
                prev = d+4*r, q+4*r*t
                assert step(p, prev, r, t) == (d, q)
                e = info(p, *prev)[3]
                edges += 1
                bad += bool(e)
                equal += e == h
                weak += bool(e) and e % h == 0
        if p == 97:
            for r in divs(g)[1:]:
                a, b = h+r*q, r*(d+4*r)
                diff = (n+r)**2-h
                assert diff > 0 and not any(k > a and (k-a) % b == 0 for k in divs(diff))
    return len(pairs), edges, bad, equal, weak


def greedy(p):
    state = seed(p)
    count = 0
    while True:
        _, _, _, e, g = info(p, *state)
        if not e:
            check(p, *state)
            break
        moves = []
        for r in sorted(set(ff(g))):
            for t in (1, 2):
                if state[0] > 4*r and state[1] > 4*r*t:
                    nxt = step(p, state, r, t)
                    _, _, h2, e2, _ = info(p, *nxt)
                    moves.append((e2, h2, r, t, nxt))
        if not moves:
            break
        state = min(moves)[-1]
        count += 1
    return count, state, e


def relaxed_seed(p):
    nu = next(i for i in range(2, p) if pow(i, p//2, p) == p-1)
    z = (Fraction((p+3)**2, 4*nu)+1)/3
    d0 = 9*p-2
    return d0, d0+8*ceil((z-3+4*p)/8)


def strict_route(p, d, q):
    n, _, h, e, _ = info(p, d, q)
    f = ff(h)
    r = min(x for x in f if f.count(x) % 2 and pow(x, p//2, p) == p-1)
    assert not e and n*n % (h*r) == 0
    d0, q0 = relaxed_seed(p)
    v0, v = q0-d0, q-d
    # Largest V* <= V0 divisible by 8 with V* = V (mod 4r).
    t = 1+(v0-v)//(4*r)
    if (v+4*r*(t-1)) % 8:
        t -= 1
    k = 1 if (d+4*r) % 8 == 7 else 2
    vs = v+4*r*(t-1)
    j, rem = divmod(v0-vs, 8)
    i, rem2 = divmod(d0-d-4*r*k-8*j, 8)
    assert t >= 1 and 0 <= j < r and i >= 0 and rem == rem2 == 0
    state = d0, q0
    for prime, slope, count in [(2, 1, i), (2, 2, j), (r, 1, k-1), (r, t, 1)]:
        for _ in range(count):
            x, _, hh, prev, _ = info(p, *state)
            assert hh > x*x == prev
            state = step(p, state, prime, slope)
            assert info(p, *state)[3] < prev
    assert state == (d, q)
    return i, j, r, k, t


def controls():
    for p, start, end in [(73, (27, 23), (7, 3)), (97, (23, 27), (3, 7))]:
        assert step(p, start, 5, 1) == end
        print('mod 5', p, start, 'error', info(p, *start)[3], end, check(p, *end))
    for path, dest, error in [([1]*47+[2]*23, (7, 7), 4),
                              ([2]*23+[1]*46, (15, 15), 0)]:
        state = seed(97)
        for t in path:
            assert info(97, *state)[3]
            state = step(97, state, 2, t)
        assert state == dest and info(97, *dest)[3] == error
        print('two orders', len(path), dest, 'error', error)
    assert check(97, 15, 15) == (28, 182, 35308)
    assert greedy(97) == (5, (115, 59), 1113)
    print('greedy steps, sink, error', greedy(97))
    cert(4801)
    assert info(4801, 7, 7)[4] == 2
    for q in (15, 23):
        check(4801, 15, q)
    for d, q, r, t, ratio in [(47, 11, 43, 3, 30), (71, 11, 15, 1, 10),
                                (31, 1391, 2, 2327, 1), (11, 31, 5, 2, 0)]:
        prev = d+4*r, q+4*r*t
        assert step(3049, prev, r, t) == (d, q)
        check(3049, d, q)
        assert info(3049, *prev)[3] == ratio*info(3049, d, q)[2]
        print('3049 predecessor', prev, 'target', (d, q), 'r,t,ratio', r, t, ratio)


def check_routes():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    controls()
    for p in (73, 97, 241, 3049):
        pairs = targets(p)
        counts = incoming(p, pairs)
        print('p, original seed, strict seed', p, seed(p), relaxed_seed(p))
        print('targets, edges, positive errors, equal, positive multiples', counts)
        if p == 97:
            assert counts == (10, 44, 44, 0, 2)
        if p == 3049:
            assert counts == (30, 196, 195, 0, 0)
        for d, q in pairs:
            if d < p:
                route(p, d, q)
                result = strict_route(p, d, q)
                print('target', d, q, 'strict i,j,r,k,t', *result)


def one_prime(p, r, loose=False):
    assert pow(r, p//2, p) == p-1
    rows, count, hits = 0, 0, []
    for u in range(p//(4*r)+1, p//(2*r)+1):
        rows += 1
        d = 4*r*u-p
        for k in divs(u*u*(r if loose else 1)):
            count += 1
            q, rem = divmod(4*r*k+1, d)
            if not rem:
                n, _, h, _, g = info(p, d, q)
                check(p, d, q)
                assert g*g//h == gcd(h, n*n//h)
                hits.append((d, q, g, g*g//h))
    return rows, count, hits


def least_factor_test():
    p = 120121
    cert(p)
    assert [x for x in range(2, 24) if pow(x, p//2, p) == p-1] == [19, 23]
    exact, loose = one_prime(p, 19), one_prime(p, 19, True)
    assert exact == (1581, 52291, [])
    assert loose == (1581, 101848, [(35, 1279, 589, 31)])
    # Independent enumeration of k | u² by complementary divisors.
    tested = 0
    for u in range(1581, 3162):
        for a in range(1, u+1):
            b, rem = divmod(u*u, a)
            if not rem:
                for k in {a, b}:
                    assert (76*k+1) % (76*u-p)
                    tested += 1
    assert tested == exact[1]
    print('least factor exact and loose', p, exact, loose)
    for d, q, r in ((31, 3, 23), (3, 79, 59)):
        assert info(p, d, q)[2] == r and pow(r, p//2, p) == p-1
        print('alternative', d, q, r, check(p, d, q))
    assert (31, 3, 23, 23) in one_prime(p, 23)[2]


def shared_prefix_test():
    for p in (97, 337):
        i, j, r, k, t = strict_route(p, 3, 7)
        prev = (23, 7+20*t)
        assert r == 5 and k == 1 and t > 1
        assert step(p, prev, 5, t-1) == (3, 27)
        assert info(p, 3, 27)[3] == 5 < info(p, *prev)[3]
        print('shared predecessor', p, prev, 'winning slope', t, 'losing slope', t-1)


def orientation_test():
    p, r = 1672609, 37
    cert(p)
    assert [a for a in range(2, 42) if pow(a, p//2, p) == p-1] == [37, 41]
    loose = one_prime(p, r, True)
    assert loose == (11301, 1047000, [])
    print('small orientation, shared only', p, r, loose)
    for d, q, ds in ((7, 131, 400096437671), (14351, 2351, 194942579)):
        x, y, z = check(p, d, q)
        assert check(p, ds, q) == (y, x, z)
        assert info(p, ds, q)[4] % r == 0 and info(p, d, q)[4] % r != 0
        assert ds > relaxed_seed(p)[0]
        print('shared after swap', ds, q)
    x, y, z = check(p, 191, 4671)
    n, _, h, _, g = info(p, 191, 4671)
    assert (g*g//h) % 41 == 0
    print('alternative 41', (x, y, z), strict_route(p, 191, 4671))


if __name__ == '__main__':
    check_routes()
    least_factor_test()
    shared_prefix_test()
    orientation_test()
