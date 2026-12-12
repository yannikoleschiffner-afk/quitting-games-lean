"""Certify the worked example of the paper: the four-player game of Solan-Vieille (2002).

Payoff table transcribed from SV02, Fig. 2, journal p. 370; non-absorbing payoff 0.
Checks (exact arithmetic unless stated):
  1. normalized payoffs (subtract r_i({i}) = 1), B = 4, normalized c = (-1,-1,-1,-1);
  2. mu_i <= -1/4 for every i: if the two players of the other pair quit w.p. 1/2, then Q_i = 3/4, a_i = -2/3 and
     b_i = -1/4 (exact rationals);
  3. the quartic 27z^4-121z^3+179z^2-96z+15 has exactly one root z* in (0,1/2), z* ~ 0.26547 (arb enclosures);
  4. with x* = z*(2-z*)/((1-z*)(3-2z*)), W^o, W^e, p^o, p^e as in the paper:
     Y(W^e,p^o) = W^o and Y(W^o,p^e) = W^e EXACTLY (numerators reduce to 0 modulo the quartic);
     mixing players have gain identically 0; non-mixing players have gain < 0 (arb), and they get -x*z* and 0 by
     quitting (exact);
  5. W^o, W^e lie in K = prod [mu_i, B]; hazard per stage q = 1-(1-x*)(1-z*) ~ 0.452;
  6. the period-2 equilibrium of Solan-Vieille (2001), Section 3: g = 1/(1-z*) and h = 1/(1-x*) satisfy
     g = 3/(4-h^2) and 3h^4+h^3-26h^2-7h+44 = 0 EXACTLY, h ~ 1.3403. With x = 1/h and z = 1/g there,
     gamma_c^1 = xz+4(1-x)z+(1-x)(1-z) = g and gamma_c^3 = xz+4x(1-z) = h are the relations
     g^2 h = 1+4(h-1)+(g-1)(h-1) and g h^2 = 1+4(g-1); eliminating g = 3/(4-h^2) from the first gives
     (h-1)(3h^4+h^3-26h^2-7h+44) = 0, while the first relation as printed there, with 4(g-1), gives
     (h-1)(h^4+3h^3-2h^2-9h+4) = 0, the quartic printed on p. 284, whose only root in (1,2) is ~ 1.4304.
Run: python sv_example_check.py   (needs sympy and python-flint)
"""
import itertools
import sympy as sp
import flint

# ---- 1. payoff table (players 1..4) ----
T = {(2,): (4, 1, 0, 0), (1,): (1, 4, 0, 0), (1, 2): (1, 1, 1, 1),
     (4,): (0, 0, 4, 1), (2, 4): (1, 1, 0, 1), (1, 4): (1, 0, 1, 1), (1, 2, 4): (0, 1, 0, 0),
     (3,): (0, 0, 1, 4), (2, 3): (0, 1, 1, 1), (1, 3): (1, 1, 1, 0), (1, 2, 3): (1, 0, 0, 0),
     (3, 4): (1, 1, 1, 1), (2, 3, 4): (0, 0, 1, 0), (1, 3, 4): (0, 0, 0, 1), (1, 2, 3, 4): (-1, -1, -1, -1)}
r = {frozenset(k): tuple(sp.Integer(a) for a in v) for k, v in T.items()}
assert len(r) == 15
solo = [r[frozenset([i])][i - 1] for i in range(1, 5)]
rn = {S: tuple(v[i] - solo[i] for i in range(4)) for S, v in r.items()}
c = tuple(-solo[i] for i in range(4))
B = 1 + max([abs(a) for v in rn.values() for a in v] + [abs(a) for a in c])
print('solo payoffs r_i({i}) =', solo)
print('normalized r({1..4}) =', [rn[frozenset([i])] for i in range(1, 5)], ' c =', c, ' B =', B)
assert B == 4

players = [1, 2, 3, 4]

def rival_terms(p, i):
    """yield (T, pi^i_T) over T subset of rivals of i (p indexed by player 1..4)."""
    others = [j for j in players if j != i]
    for k in range(len(others) + 1):
        for Tt in itertools.combinations(others, k):
            pr = sp.Integer(1)
            for j in others:
                pr *= p[j] if j in Tt else (1 - p[j])
            yield frozenset(Tt), pr

def A_Q_b(p, i):
    A = Q = b = sp.Integer(0)
    for Tt, pr in rival_terms(p, i):
        b += pr * rn[Tt | {i}][i - 1]
        if Tt:
            A += pr * rn[Tt][i - 1]
            Q += pr
    return A, Q, b

# ---- 2. mu_i <= -1/4 ----
half = sp.Rational(1, 2)
pairs = {1: (3, 4), 2: (3, 4), 3: (1, 2), 4: (1, 2)}
for i in players:
    p = {j: (half if j in pairs[i] else sp.Integer(0)) for j in players}
    A, Q, b = A_Q_b(p, i)
    a = A / Q
    print(f'player {i}: rivals {pairs[i]} quit w.p. 1/2: Q={Q}, a={a}, b={b}, max={max(a, b)}')
    assert Q > 0 and max(a, b) <= sp.Rational(-1, 4)
    assert (Q, a, b) == (sp.Rational(3, 4), sp.Rational(-2, 3), sp.Rational(-1, 4))
print('=> mu_i <= -1/4 for all i (case (i) of Theorem 5.5)')

# ---- 3. the quartic ----
z, x = sp.symbols('z x')
quart = 27*z**4 - 121*z**3 + 179*z**2 - 96*z + 15
fz = flint.fmpz_poly([15, -96, 179, -121, 27])
flint.ctx.prec = 300
roots_in = []
for rt, m in fz.complex_roots():
    if rt.imag.contains(0) or abs(rt.imag) < flint.arb('1e-80'):
        re = rt.real
        print('real root enclosure:', re.str(25))
        if re > 0 and re < half:
            roots_in.append(re)
        else:
            assert re < 0 or re > half, 'root not separated from 0 or 1/2'
assert len(roots_in) == 1
zs = roots_in[0]
assert abs(zs - flint.arb('0.26547')) < flint.arb('0.000005')
xs = zs * (2 - zs) / ((1 - zs) * (3 - 2 * zs))
print('z* =', zs.str(20), ' x* =', xs.str(20))
assert xs > 0 and xs < 1

# ---- 4. exact cycle identities ----
xz = z * (2 - z) / ((1 - z) * (3 - 2 * z))
Wo = {1: sp.Integer(0), 2: z / (1 - z), 3: sp.Integer(0), 4: x / (1 - x)}
We = {1: z / (1 - z), 2: sp.Integer(0), 3: x / (1 - x), 4: sp.Integer(0)}
po = {1: x, 2: sp.Integer(0), 3: z, 4: sp.Integer(0)}
pe = {1: sp.Integer(0), 2: x, 3: sp.Integer(0), 4: z}

def Y(w, p):
    out = {}
    for i in players:
        A, Q, b = A_Q_b(p, i)
        # Y_i = p_i b_i + (1-p_i)(A_i + (1-Q_i) w_i)
        out[i] = p[i] * b + (1 - p[i]) * (A + (1 - Q) * w[i])
    return out

def gain(w, p, i):
    A, Q, b = A_Q_b(p, i)
    return b - A - (1 - Q) * w[i]

def zero_mod_quartic(expr):
    e = sp.together(sp.simplify(expr.subs(x, xz)))
    num = sp.Poly(sp.numer(e), z)
    rem = num.rem(sp.Poly(quart, z))
    return rem.is_zero

def arb_eval(expr):
    f = sp.lambdify((x, z), expr, modules=[{'exp': lambda t: t.exp()}])
    return f(xs, zs)

quit_pay = {'odd': {2: -x * z, 4: sp.Integer(0)}, 'even': {1: -x * z, 3: sp.Integer(0)}}
for name, w, p, w_next, mixers in [('odd', We, po, Wo, (1, 3)), ('even', Wo, pe, We, (2, 4))]:
    y = Y(w, p)
    for i in players:
        assert zero_mod_quartic(y[i] - w_next[i]), (name, i)
    for i in players:
        g = sp.simplify(gain(w, p, i))
        if i in mixers:
            assert sp.simplify(g) == 0, (name, i, g)
            print(f'{name} stage: player {i} mixes, gain identically 0')
        else:
            val = arb_eval(g)
            b_quit = A_Q_b(p, i)[2]
            print(f'{name} stage: player {i} continues, gain = {val.str(15)}, payoff by quitting = {b_quit}')
            assert val < 0
            assert sp.simplify(b_quit - quit_pay[name][i]) == 0, (name, i, b_quit)
    print(f'{name} stage: Y(w,p) = next continuation payoff holds exactly (mod quartic)')

# ---- 5. K membership and hazard ----
for nm, W in [('W^o', Wo), ('W^e', We)]:
    vals = [arb_eval(sp.sympify(W[i])) if W[i] != 0 else flint.arb(0) for i in players]
    print(nm, '=', [v.str(12) for v in vals])
    assert all(v >= 0 and v <= B for v in vals)
q = 1 - (1 - xs) * (1 - zs)
print('hazard per stage q =', q.str(15))
assert abs(q - flint.arb('0.452')) < flint.arb('0.0005')

# ---- 6. the period-2 equilibrium of Solan-Vieille (2001), Section 3 ----
gs, hs = sp.symbols('g h')
xc, zc = 1 / hs, 1 / gs                                          # there: continuation probabilities of players 1, 3
gam1 = xc * zc + 4 * (1 - xc) * zc + (1 - xc) * (1 - zc)         # gamma_c^1 from matrix (29); equals g
gam3 = xc * zc + 4 * xc * (1 - zc)                                # gamma_c^3 as it should read; equals h
rel1 = gs**2 * hs - (1 + 4 * (hs - 1) + (gs - 1) * (hs - 1))      # first relation, with 4(h-1)
rel1_printed = gs**2 * hs - (1 + 4 * (gs - 1) + (gs - 1) * (hs - 1))   # as printed there, with 4(g-1)
rel2 = gs * hs**2 - (1 + 4 * (gs - 1))                             # second relation
assert sp.cancel((gam1 - gs) * gs * hs + rel1) == 0               # gamma_c^1 = g  <=>  rel1 = 0
assert sp.cancel((gam3 - hs) * gs * hs + rel2) == 0               # gamma_c^3 = h  <=>  rel2 = 0
gsol = 3 / (4 - hs**2)
assert sp.cancel(rel2.subs(gs, gsol)) == 0                        # rel2  <=>  g = 3/(4-h^2)
Hc = 3 * hs**4 + hs**3 - 26 * hs**2 - 7 * hs + 44
Hp = hs**4 + 3 * hs**3 - 2 * hs**2 - 9 * hs + 4                    # the quartic printed on p. 284
for rel, target, label in [(rel1, (hs - 1) * Hc, 'with 4(h-1)'), (rel1_printed, (hs - 1) * Hp, 'with 4(g-1)')]:
    num = sp.numer(sp.cancel(rel.subs(gs, gsol)))
    ratio = sp.cancel(num / target)
    assert ratio.is_number and ratio != 0, (label, ratio)
    print(f'eliminating g = 3/(4-h^2) from the first relation {label}: {sp.factor(num)} = 0')
gz, hx = 1 / (1 - z), 1 / (1 - x)        # g and h of the cycle (x is replaced by x* in zero_mod_quartic)
assert zero_mod_quartic(gz * (4 - hx**2) - 3)
assert zero_mod_quartic(Hc.subs(hs, hx))
gv, hv = 1 / (1 - zs), 1 / (1 - xs)
print('g = 1/(1-z*) =', gv.str(12), ' h = 1/(1-x*) =', hv.str(12),
      ': g = 3/(4-h^2) and 3h^4+h^3-26h^2-7h+44 = 0 hold exactly')
assert abs(hv - flint.arb('1.3403')) < flint.arb('0.00005')
Pp = sp.Poly(Hp, hs)
assert Pp.count_roots(1, 2) == 1
rp = [rt for rt in sp.real_roots(Pp) if 1 < rt < 2]
assert len(rp) == 1 and abs(sp.N(rp[0], 30) - sp.Rational(14304, 10000)) < sp.Rational(5, 100000)
print('the quartic printed on p. 284 has one root in (1,2):', sp.N(rp[0], 10))
print('ALL CHECKS PASSED')
