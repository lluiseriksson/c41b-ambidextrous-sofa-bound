#!/usr/bin/env python3
"""
AST-pure (0,0,0) zero-float exact rational verifier for C_41b <= 431/250 = 1.724.

Verifies in exact rational arithmetic (flint.fmpq by default, or Python stdlib
fractions.Fraction via --stdlib) with ZERO floating-point literals, ZERO float()
casts, and ZERO floating-point library imports:
  1. All 5 corridor angles satisfy c^2 + s^2 = 1 and c > 0, s > 0 in Q.
  2. Strip-crossing and split-case bounds: 1/c_+ < T, 1/s_+ < T, (1/c_+)^2 > 2.
  3. Analytic root-box containment (Lemmas 2-3) in Q.
  4. Exact structural completeness of the preorder tree stream (zero truncation
     or trailing bytes).
  5. Every 0x0F symmetry prune satisfies lo[0] + lo[2] > 1 strictly in Q.
  6. Every 0x10 / 0x11 promote node's dyadic box strictly encloses the exact
     rational surviving hull F_fat(P) for the promoted corridor(s).
  7. Every 0x00 leaf strictly satisfies min(U_fat(P), U_tan(P)) < T in Q.
"""

import argparse
import gzip
import hashlib
import json
import multiprocessing as mp
import struct
import sys
import time
from fractions import Fraction

try:
    from flint import fmpq as _FMPQ
except ImportError:
    _FMPQ = None

CLAMP_SCALE = 64
HALF = None
ZERO = None
ONE = None
TWO = None
FOUR = None
NEG_ONE = None
Q_CTOR = None


def init_q_backend(use_stdlib):
    global Q_CTOR, ZERO, ONE, TWO, FOUR, NEG_ONE, HALF
    if use_stdlib or _FMPQ is None:
        Q_CTOR = Fraction
    else:
        Q_CTOR = _FMPQ
    ZERO = Q_CTOR(0, 1)
    ONE = Q_CTOR(1, 1)
    TWO = Q_CTOR(2, 1)
    FOUR = Q_CTOR(4, 1)
    NEG_ONE = Q_CTOR(-1, 1)
    HALF = Q_CTOR(1, 2)


def make_strip():
    return [
        (Q_CTOR(-20, 1), ZERO),
        (Q_CTOR(20, 1), ZERO),
        (Q_CTOR(20, 1), ONE),
        (Q_CTOR(-20, 1), ONE),
    ]


def clip_poly(poly, a, b, c):
    n = len(poly)
    if n < 3:
        return []
    out = []
    px, py = poly[n - 1]
    dA = a * px + b * py - c
    inA = dA <= ZERO
    for i in range(n):
        cx, cy = poly[i]
        dB = a * cx + b * cy - c
        inB = dB <= ZERO
        if inA != inB:
            t = dA / (dA - dB)
            out.append((px + t * (cx - px), py + t * (cy - py)))
        if inB:
            out.append((cx, cy))
        px, py, dA, inA = cx, cy, dB, inB
    return out


def poly_area(poly):
    n = len(poly)
    if n < 3:
        return ZERO
    acc = ZERO
    jx, jy = poly[n - 1]
    for i in range(n):
        ix, iy = poly[i]
        acc += jx * iy - ix * jy
        jx, jy = ix, iy
    if acc < ZERO:
        acc = -acc
    return acc * HALF


def make_hp(nx, ny, base_q, i0, g0, i1, g1, mid, rad):
    rhs_mid = base_q
    dr = ZERO
    if i0 >= 0:
        rhs_mid = rhs_mid + g0 * mid[i0]
        dr = dr + (g0 if g0 >= ZERO else -g0) * rad[i0]
    if i1 >= 0:
        rhs_mid = rhs_mid + g1 * mid[i1]
        dr = dr + (g1 if g1 >= ZERO else -g1) * rad[i1]
    return (nx, ny, rhs_mid, rhs_mid + dr, i0, g0, i1, g1, dr)


def build_corridors(c0_num, c0_den, flip_c2):
    c0 = Q_CTOR(c0_num, c0_den)
    s0 = Q_CTOR(703, 865)
    c1 = Q_CTOR(504, 865)
    s1 = Q_CTOR(703, 865)
    c2 = Q_CTOR(91, 109)
    s2 = Q_CTOR(60, 109)
    c3 = Q_CTOR(21, 29)
    s3 = Q_CTOR(20, 29)
    return [
        (c0, s0, 0, 0, 0, -1),
        (c1, s1, 1, 1, 1, 2),
        (c2, s2, 1 if flip_c2 else 0, 2, 3, 4),
        (c2, s2, 1, 2, 5, 6),
        (c3, s3, 0, 2, 7, 8),
    ]


def check_side_conditions(C, T, root_lo, root_hi):
    for k, (c, s, _typ, _pm, _d0, _d1) in enumerate(C):
        if c * c + s * s != ONE:
            return False, f"non-unit angle at k={k}"
        if c <= ZERO or s <= ZERO:
            return False, f"angle not in first quadrant at k={k}"
    c0, s0 = C[0][0], C[0][1]
    inv_c = ONE / c0
    inv_s = ONE / s0
    if inv_c >= T or inv_s >= T:
        return False, "strip or split bound >= T"
    if inv_c * inv_c <= TWO:
        return False, "1/cos <= sqrt(2)"
    sc = s0 + c0
    if root_lo[0] > -sc or root_hi[0] < ONE:
        return False, "h0 root box fails Lemma 2"
    sum1 = ONE + sc
    if root_lo[2] > ZERO or root_hi[2] < sum1:
        return False, "h1 root box fails Lemma 2"
    e_big = sum1 * s0 / c0
    e_sml = sum1 * c0 / s0
    if TWO * e_big - root_hi[1] >= inv_c:
        return False, "x1 upper cutoff fails Lemma 3"
    if TWO * e_sml + root_lo[1] >= inv_c:
        return False, "x1 lower cutoff fails Lemma 3"
    return True, "OK"


def area_minus_quads(poly, quads, idx, surv_target):
    if len(poly) < 3:
        return ZERO
    if idx == len(quads):
        a = poly_area(poly)
        if surv_target is not None and a > ZERO:
            sc, ss, ext = surv_target
            for vx, vy in poly:
                u = sc * vx - ss * vy
                w = ss * vx + sc * vy
                if ext[0] is None:
                    ext[0] = ext[1] = u
                    ext[2] = ext[3] = w
                else:
                    if u < ext[0]:
                        ext[0] = u
                    if u > ext[1]:
                        ext[1] = u
                    if w < ext[2]:
                        ext[2] = w
                    if w > ext[3]:
                        ext[3] = w
        return a
    a1, b1, c1, a2, b2, c2 = quads[idx]
    n1 = False
    n2 = False
    for vx, vy in poly:
        if a1 * vx + b1 * vy - c1 < ZERO:
            n1 = True
        if a2 * vx + b2 * vy - c2 < ZERO:
            n2 = True
    if not n1 or not n2:
        return area_minus_quads(poly, quads, idx + 1, surv_target)
    p1 = clip_poly(poly, -a1, -b1, -c1)
    p2 = clip_poly(poly, a1, b1, c1)
    if len(p2) >= 3:
        p2 = clip_poly(p2, -a2, -b2, -c2)
    return area_minus_quads(p1, quads, idx + 1, surv_target) + area_minus_quads(
        p2, quads, idx + 1, surv_target
    )


def compute_U_fat(C, K, mid, rad, surv_target=None):
    poly = make_strip()
    for k in range(K):
        c, s, typ, pm, d0, d1 = C[k]
        if typ == 0:
            if pm == 0:
                h1 = make_hp(c, -s, ZERO, d0, -s, -1, ZERO, mid, rad)
                h2 = make_hp(-s, -c, ZERO, d0, -c, -1, ZERO, mid, rad)
            elif pm == 1:
                h1 = make_hp(c, -s, ZERO, d0, c, d1, -s, mid, rad)
                h2 = make_hp(-s, -c, ZERO, d0, -s, d1, -c, mid, rad)
            else:
                h1 = make_hp(c, -s, ONE, d0, ONE, -1, ZERO, mid, rad)
                h2 = make_hp(-s, -c, ZERO, d1, NEG_ONE, -1, ZERO, mid, rad)
        else:
            if pm == 1:
                h1 = make_hp(-c, s, ZERO, d0, -c, d1, s, mid, rad)
                h2 = make_hp(s, c, ZERO, d0, s, d1, c, mid, rad)
            else:
                h1 = make_hp(-c, s, ZERO, d0, NEG_ONE, -1, ZERO, mid, rad)
                h2 = make_hp(s, c, ZERO, d1, ONE, -1, ZERO, mid, rad)
        poly = clip_poly(poly, h1[0], h1[1], h1[3])
        if len(poly) < 3:
            return ZERO
        poly = clip_poly(poly, h2[0], h2[1], h2[3])
        if len(poly) < 3:
            return ZERO

    quads = []
    for k in range(K):
        c, s, typ, pm, d0, d1 = C[k]
        if typ == 0:
            if pm == 0:
                Amid = -s * mid[d0] - ONE
                Ar = s * rad[d0]
                Bmid = c * mid[d0]
                Br = c * rad[d0]
            elif pm == 1:
                Amid = c * mid[d0] - s * mid[d1] - ONE
                Ar = c * rad[d0] + s * rad[d1]
                Bmid = s * mid[d0] + c * mid[d1]
                Br = s * rad[d0] + c * rad[d1]
            else:
                Amid, Ar = mid[d0], rad[d0]
                Bmid, Br = mid[d1], rad[d1]
            quads.append((c, -s, Amid - Ar, -s, -c, -(Bmid + Br + ONE)))
        else:
            if pm == 1:
                Amid = c * mid[d0] - s * mid[d1]
                Ar = c * rad[d0] + s * rad[d1]
                Bmid = s * mid[d0] + c * mid[d1]
                Br = s * rad[d0] + c * rad[d1]
            else:
                Amid, Ar = mid[d0], rad[d0]
                Bmid, Br = mid[d1], rad[d1]
            quads.append((-c, s, -(Amid + Ar + ONE), s, c, Bmid - Br - ONE))
    return area_minus_quads(poly, quads, 0, surv_target)


def compute_U_tan(C, K, D, mid, rad, T):
    arm_hp = []
    for k in range(K):
        c, s, typ, pm, d0, d1 = C[k]
        if typ == 0:
            if pm == 0:
                a0 = (
                    make_hp(c, -s, NEG_ONE, d0, -s, -1, ZERO, mid, rad),
                    make_hp(-s, -c, ZERO, d0, -c, -1, ZERO, mid, rad),
                    make_hp(s, c, ONE, d0, c, -1, ZERO, mid, rad),
                )
                a1 = (
                    make_hp(-c, s, ONE, d0, s, -1, ZERO, mid, rad),
                    make_hp(c, -s, ZERO, d0, -s, -1, ZERO, mid, rad),
                    make_hp(-s, -c, ZERO, d0, -c, -1, ZERO, mid, rad),
                )
            elif pm == 1:
                a0 = (
                    make_hp(c, -s, NEG_ONE, d0, c, d1, -s, mid, rad),
                    make_hp(-s, -c, ZERO, d0, -s, d1, -c, mid, rad),
                    make_hp(s, c, ONE, d0, s, d1, c, mid, rad),
                )
                a1 = (
                    make_hp(-c, s, ONE, d0, -c, d1, s, mid, rad),
                    make_hp(c, -s, ZERO, d0, c, d1, -s, mid, rad),
                    make_hp(-s, -c, ZERO, d0, -s, d1, -c, mid, rad),
                )
            else:
                a0 = (
                    make_hp(c, -s, ZERO, d0, ONE, -1, ZERO, mid, rad),
                    make_hp(-s, -c, ZERO, d1, NEG_ONE, -1, ZERO, mid, rad),
                    make_hp(s, c, ONE, d1, ONE, -1, ZERO, mid, rad),
                )
                a1 = (
                    make_hp(-c, s, ZERO, d0, NEG_ONE, -1, ZERO, mid, rad),
                    make_hp(c, -s, ONE, d0, ONE, -1, ZERO, mid, rad),
                    make_hp(-s, -c, ZERO, d1, NEG_ONE, -1, ZERO, mid, rad),
                )
        else:
            if pm == 1:
                a0 = (
                    make_hp(-c, s, NEG_ONE, d0, -c, d1, s, mid, rad),
                    make_hp(-s, -c, ONE, d0, -s, d1, -c, mid, rad),
                    make_hp(s, c, ZERO, d0, s, d1, c, mid, rad),
                )
                a1 = (
                    make_hp(-c, s, ZERO, d0, -c, d1, s, mid, rad),
                    make_hp(c, -s, ONE, d0, c, d1, -s, mid, rad),
                    make_hp(s, c, ZERO, d0, s, d1, c, mid, rad),
                )
            else:
                a0 = (
                    make_hp(-c, s, NEG_ONE, d0, NEG_ONE, -1, ZERO, mid, rad),
                    make_hp(-s, -c, ONE, d1, NEG_ONE, -1, ZERO, mid, rad),
                    make_hp(s, c, ZERO, d1, ONE, -1, ZERO, mid, rad),
                )
                a1 = (
                    make_hp(-c, s, ZERO, d0, NEG_ONE, -1, ZERO, mid, rad),
                    make_hp(c, -s, ONE, d0, ONE, -1, ZERO, mid, rad),
                    make_hp(s, c, ZERO, d1, ONE, -1, ZERO, mid, rad),
                )
        arm_hp.append((a0, a1))

    sum_fat_only = [ZERO]
    cands = []
    chosen = [0] * K

    def rec(k, pf, pm):
        if len(pf) < 3:
            return
        if k == K:
            fat = poly_area(pf)
            if fat == ZERO:
                return
            a0 = poly_area(pm)
            if a0 == ZERO:
                sum_fat_only[0] += fat
                return
            gam = [ZERO] * D
            n = len(pm)
            for e in range(n):
                ax, ay = pm[e]
                bx, by = pm[0 if e + 1 == n else e + 1]
                dx = bx - ax
                dy = by - ay
                if dx == ZERO and dy == ZERO:
                    continue
                if (ay == ZERO and by == ZERO) or (ay == ONE and by == ONE):
                    continue
                best_h = None
                for j in range(K):
                    for h in arm_hp[j][chosen[j]]:
                        if h[0] * ax + h[1] * ay == h[2] and h[0] * bx + h[1] * by == h[2]:
                            if h[0] * dy - h[1] * dx > ZERO:
                                if best_h is None or h[8] < best_h[8]:
                                    best_h = h
                if best_h is not None:
                    elen = best_h[0] * dy - best_h[1] * dx
                    if elen < ZERO:
                        elen = -elen
                    if best_h[4] >= 0:
                        gam[best_h[4]] += elen * best_h[5]
                    if best_h[6] >= 0:
                        gam[best_h[6]] += elen * best_h[7]
            m = ZERO
            for d in range(D):
                gd = gam[d]
                m += (gd if gd >= ZERO else -gd) * rad[d]
            quad = (m * m) / (FOUR * a0)
            ca = a0 + quad
            if ca <= fat + m:
                cands.append((ca, fat, gam))
            else:
                sum_fat_only[0] += fat
            return

        for b in (0, 1):
            chosen[k] = b
            pf2 = pf
            for h in arm_hp[k][b]:
                pf2 = clip_poly(pf2, h[0], h[1], h[3])
                if len(pf2) < 3:
                    break
            if len(pf2) < 3:
                continue
            pm2 = pm
            if len(pm2) >= 3:
                for h in arm_hp[k][b]:
                    pm2 = clip_poly(pm2, h[0], h[1], h[2])
                    if len(pm2) < 3:
                        break
            rec(k + 1, pf2, pm2)

    base = make_strip()
    rec(0, base, base)

    nc = len(cands)
    if nc == 0:
        return sum_fat_only[0]

    def lin_term(G):
        s = ZERO
        for d in range(D):
            gd = G[d]
            s += (gd if gd >= ZERO else -gd) * rad[d]
        return s

    in_S = [1] * nc
    base_sum = sum_fat_only[0]
    Gs = [ZERO] * D
    for ca, _cf, cg in cands:
        base_sum += ca
        for d in range(D):
            Gs[d] += cg[d]
    best = base_sum + lin_term(Gs)
    if best < T:
        return best

    imp = True
    while imp:
        imp = False
        for i in range(nc):
            ca, cf, cg = cands[i]
            if in_S[i]:
                nb = base_sum - ca + cf
                G2 = [Gs[d] - cg[d] for d in range(D)]
            else:
                nb = base_sum - cf + ca
                G2 = [Gs[d] + cg[d] for d in range(D)]
            cand = nb + lin_term(G2)
            if cand < best:
                in_S[i] ^= 1
                base_sum = nb
                Gs = G2
                best = cand
                imp = True
                if best < T:
                    return best

    if best >= T and nc <= 10:
        for S in range(1 << nc):
            t = sum_fat_only[0]
            G2 = [ZERO] * D
            for i in range(nc):
                ca, cf, cg = cands[i]
                if (S >> i) & 1:
                    t += ca
                    for d in range(D):
                        G2[d] += cg[d]
                else:
                    t += cf
            t += lin_term(G2)
            if t < best:
                best = t
                if best < T:
                    return best
    return best


def skip_subtree(buf, pos, K):
    if pos >= len(buf):
        return -1
    tag = buf[pos]
    pos += 1
    if tag == 0x00 or tag == 0x0F:
        return pos
    if tag == 0x10:
        if K != 2 or pos + 16 > len(buf):
            return -1
        return skip_subtree(buf, pos + 16, 4)
    if tag == 0x11:
        if K != 4 or pos + 8 > len(buf):
            return -1
        return skip_subtree(buf, pos + 8, 5)
    D = 2 * K - 1
    if 1 <= tag <= D:
        pos = skip_subtree(buf, pos, K)
        if pos < 0:
            return -1
        return skip_subtree(buf, pos, K)
    return -1


def collect_tasks(buf, pos, lo, hi, K, depth, target_d, tasks):
    if depth == target_d or (pos < len(buf) and buf[pos] in (0x00, 0x0F, 0x10, 0x11)):
        end_pos = skip_subtree(buf, pos, K)
        if end_pos < 0:
            return -1
        tasks.append((list(lo), list(hi), K, pos, end_pos))
        return end_pos
    if pos >= len(buf):
        return -1
    tag = buf[pos]
    pos += 1
    D = 2 * K - 1
    if not (1 <= tag <= D):
        return -1
    d = tag - 1
    m = (lo[d] + hi[d]) * HALF
    lo1, hi1 = list(lo), list(hi)
    hi1[d] = m
    lo2, hi2 = list(lo), list(hi)
    lo2[d] = m
    pos = collect_tasks(buf, pos, lo1, hi1, K, depth + 1, target_d, tasks)
    if pos < 0:
        return -1
    return collect_tasks(buf, pos, lo2, hi2, K, depth + 1, target_d, tasks)


_G_BUF = None
_G_C = None
_G_T = None


def _worker_init(buf, use_stdlib, T_num, T_den, c0_num, c0_den, flip_c2):
    global _G_BUF, _G_C, _G_T
    init_q_backend(use_stdlib)
    _G_BUF = buf
    _G_C = build_corridors(c0_num, c0_den, flip_c2)
    _G_T = Q_CTOR(T_num, T_den)


def _verify_task(args):
    lo_tups, hi_tups, K, start_pos, end_pos = args
    lo = [Q_CTOR(a, b) for a, b in lo_tups]
    hi = [Q_CTOR(a, b) for a, b in hi_tups]
    buf = _G_BUF
    C = _G_C
    T = _G_T

    st = [0, 0, 0, 0, 0, 0, 0]  # fat, tan, sym, p2, p4, fails, code

    def rec(pos, lo_b, hi_b, curK):
        if pos >= end_pos:
            st[5] += 1
            st[6] = st[6] or 1
            return -1
        tag = buf[pos]
        pos += 1
        curD = 2 * curK - 1

        if tag == 0x0F:
            if lo_b[0] + lo_b[2] <= ONE:
                st[5] += 1
                st[6] = st[6] or 2
                return -1
            st[2] += 1
            return pos

        if tag == 0x00:
            mid = [(lo_b[d] + hi_b[d]) * HALF for d in range(curD)]
            rad = [(hi_b[d] - lo_b[d]) * HALF for d in range(curD)]
            uf = compute_U_fat(C, curK, mid, rad)
            if uf < T:
                st[0] += 1
                return pos
            ut = compute_U_tan(C, curK, curD, mid, rad, T)
            if ut < T:
                st[1] += 1
                return pos
            st[5] += 1
            st[6] = st[6] or 3
            return -1

        if tag == 0x10 or tag == 0x11:
            expK = 2 if tag == 0x10 else 4
            nextK = 4 if tag == 0x10 else 5
            if curK != expK:
                st[5] += 1
                st[6] = st[6] or 4
                return -1
            nnew = nextK - curK
            if pos + 8 * nnew > end_pos:
                st[5] += 1
                st[6] = st[6] or 1
                return -1
            mid = [(lo_b[d] + hi_b[d]) * HALF for d in range(curD)]
            rad = [(hi_b[d] - lo_b[d]) * HALF for d in range(curD)]
            lo_p = list(lo_b)
            hi_p = list(hi_b)
            for nk in range(curK, nextK):
                i_loA, i_hiA, i_loB, i_hiB = struct.unpack_from("<hhhh", buf, pos)
                pos += 8
                q_loA = Q_CTOR(i_loA, CLAMP_SCALE)
                q_hiA = Q_CTOR(i_hiA, CLAMP_SCALE)
                q_loB = Q_CTOR(i_loB, CLAMP_SCALE)
                q_hiB = Q_CTOR(i_hiB, CLAMP_SCALE)
                ext = [None, None, None, None]
                compute_U_fat(C, curK, mid, rad, (C[nk][0], C[nk][1], ext))
                if ext[0] is not None:
                    req_loA = ext[0] - ONE
                    req_hiA = ext[1]
                    if q_loA > req_loA or q_hiA < req_hiA:
                        st[5] += 1
                        st[6] = st[6] or 5
                        return -1
                    if C[nk][2] == 0:
                        req_loB = ext[2] - ONE
                        req_hiB = ext[3]
                    else:
                        req_loB = ext[2]
                        req_hiB = ext[3] + ONE
                    if q_loB > req_loB or q_hiB < req_hiB:
                        st[5] += 1
                        st[6] = st[6] or 5
                        return -1
                lo_p.append(q_loA)
                hi_p.append(q_hiA)
                lo_p.append(q_loB)
                hi_p.append(q_hiB)
            if tag == 0x10:
                st[3] += 1
            else:
                st[4] += 1
            return rec(pos, lo_p, hi_p, nextK)

        if 1 <= tag <= curD:
            d = tag - 1
            m = (lo_b[d] + hi_b[d]) * HALF
            hi1 = list(hi_b)
            hi1[d] = m
            pos = rec(pos, lo_b, hi1, curK)
            if pos < 0:
                return -1
            lo2 = list(lo_b)
            lo2[d] = m
            return rec(pos, lo2, hi_b, curK)

        st[5] += 1
        st[6] = st[6] or 6
        return -1

    final_pos = rec(start_pos, lo, hi, K)
    if final_pos != end_pos:
        st[5] += 1
        st[6] = st[6] or 7
    return st


def q_to_pair(q):
    if isinstance(q, Fraction):
        return (q.numerator, q.denominator)
    return (int(q.p), int(q.q))


def load_tree_bytes(path):
    with open(path, "rb") as fh:
        raw = fh.read()
    if path.endswith(".gz") or (len(raw) >= 2 and raw[0] == 0x1F and raw[1] == 0x8B):
        return gzip.decompress(raw), hashlib.sha256(raw).hexdigest()
    return raw, hashlib.sha256(raw).hexdigest()


def verify_certificate(
    tree_path,
    T_num=431,
    T_den=250,
    c0_num=504,
    c0_den=865,
    flip_c2=False,
    use_stdlib=False,
    jobs=8,
    max_tasks=None,
):
    t0_ns = time.monotonic_ns()
    init_q_backend(use_stdlib)
    buf, file_sha = load_tree_bytes(tree_path)
    C = build_corridors(c0_num, c0_den, flip_c2)
    T = Q_CTOR(T_num, T_den)
    root_lo = [Q_CTOR(-7, 5), Q_CTOR(-9, 5), ZERO]
    root_hi = [ONE, Q_CTOR(5, 1), Q_CTOR(12, 5)]

    ok_side, msg = check_side_conditions(C, T, root_lo, root_hi)
    if not ok_side:
        return {"pass": False, "error": msg, "file_sha256": file_sha}

    tasks = []
    end_pos = collect_tasks(buf, 0, root_lo, root_hi, 2, 0, 8, tasks)
    if end_pos < 0:
        return {"pass": False, "error": "malformed or truncated tree", "file_sha256": file_sha}
    if end_pos != len(buf):
        return {
            "pass": False,
            "error": f"trailing bytes ({end_pos} vs {len(buf)})",
            "file_sha256": file_sha,
        }

    work = [
        ([q_to_pair(x) for x in lo], [q_to_pair(x) for x in hi], K, sp, ep)
        for (lo, hi, K, sp, ep) in tasks
    ]
    if max_tasks is not None:
        work = work[:max_tasks]

    tot = [0, 0, 0, 0, 0, 0, 0]
    if jobs <= 1 or len(work) <= 1:
        _worker_init(buf, use_stdlib, T_num, T_den, c0_num, c0_den, flip_c2)
        for item in work:
            st = _verify_task(item)
            for i in range(6):
                tot[i] += st[i]
            if st[6] and not tot[6]:
                tot[6] = st[6]
    else:
        with mp.Pool(
            processes=jobs,
            initializer=_worker_init,
            initargs=(buf, use_stdlib, T_num, T_den, c0_num, c0_den, flip_c2),
        ) as pool:
            for st in pool.imap_unordered(_verify_task, work, chunksize=1):
                for i in range(6):
                    tot[i] += st[i]
                if st[6] and not tot[6]:
                    tot[6] = st[6]

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    return {
        "pass": tot[5] == 0,
        "backend": "fractions.Fraction" if (use_stdlib or _FMPQ is None) else "flint.fmpq",
        "T": f"{T_num}/{T_den}",
        "tasks_checked": len(work),
        "tasks_total": len(tasks),
        "leaves_fat": tot[0],
        "leaves_tan": tot[1],
        "total_leaves": tot[0] + tot[1],
        "sym_prunes": tot[2],
        "promotes_2_to_4": tot[3],
        "promotes_4_to_5": tot[4],
        "fails": tot[5],
        "first_fail_code": tot[6],
        "elapsed_ms": elapsed_ms,
        "file_sha256": file_sha,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tree", help="Path to cert/tree.bin or cert/tree.bin.gz")
    ap.add_argument("--T-num", type=int, default=431)
    ap.add_argument("--T-den", type=int, default=250)
    ap.add_argument("--c0-num", type=int, default=504)
    ap.add_argument("--c0-den", type=int, default=865)
    ap.add_argument("--flip-c2", action="store_true")
    ap.add_argument("--stdlib", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--max-tasks", type=int, default=None)
    args = ap.parse_args()

    res = verify_certificate(
        args.tree,
        T_num=args.T_num,
        T_den=args.T_den,
        c0_num=args.c0_num,
        c0_den=args.c0_den,
        flip_c2=args.flip_c2,
        use_stdlib=args.stdlib,
        jobs=args.jobs,
        max_tasks=args.max_tasks,
    )
    print(json.dumps(res, indent=2))
    sys.exit(0 if res["pass"] else 1)


if __name__ == "__main__":
    main()
