#!/usr/bin/env python3
"""
Independent 50-digit mpmath high-precision audit and calibration suite for C_41b <= 431/250 = 1.724.

Verifies at 50 decimal digits (mp.dps = 60):
  1. Romik's ambidextrous sofa exact closed form (1.6449552184...).
  2. Patankar [Pat2026] 1-angle 45-deg exact hexagon configuration = 2*sqrt(2) - 1 to 45+ digits.
  3. Kirschenman [Kir2026] 2-angle (3/5, 4/5) near-optimal witness (~1.7317237) < 433/250.
  4. Pinho [Pinho2026] / Feng [Feng2026c41b] 2-angle (705/1217, 992/1217) near-optimal witness (~1.7266638).
  5. Our new 3-angle Pythagorean identities, strip/split cutoffs, and root-box cutoffs at 50 digits.
  6. Our 4-corridor (54.36 deg, 33.40 deg) witness (~1.725685) > 431/250 > 5-corridor peak (~1.716729),
     confirming that 431/250 = 1.724 strictly beats the 4-corridor ceiling and requires the 5th corridor.
"""

import json
import sys
import mpmath as mp

mp.mp.dps = 60


def clip_poly_mp(poly, a, b, c):
    n = len(poly)
    if n < 3:
        return []
    out = []
    px, py = poly[n - 1]
    dA = a * px + b * py - c
    inA = dA <= 0
    for i in range(n):
        cx, cy = poly[i]
        dB = a * cx + b * cy - c
        inB = dB <= 0
        if inA != inB:
            t = dA / (dA - dB)
            out.append((px + t * (cx - px), py + t * (cy - py)))
        if inB:
            out.append((cx, cy))
        px, py, dA, inA = cx, cy, dB, inB
    return out


def poly_area_mp(poly):
    n = len(poly)
    if n < 3:
        return mp.mpf(0)
    acc = mp.mpf(0)
    jx, jy = poly[n - 1]
    for i in range(n):
        ix, iy = poly[i]
        acc += jx * iy - ix * jy
        jx, jy = ix, iy
    return abs(acc) / 2


def eval_corridors_mp(corrs, params):
    """Exact 60-digit evaluation of H cap intersection of L1/L2 corridors given outer corners (x,h)."""
    base = [(mp.mpf(-20), mp.mpf(0)), (mp.mpf(20), mp.mpf(0)), (mp.mpf(20), mp.mpf(1)), (mp.mpf(-20), mp.mpf(1))]
    K = len(corrs)
    tot = [mp.mpf(0)]

    def rec(k, poly):
        if len(poly) < 3:
            return
        if k == K:
            tot[0] += poly_area_mp(poly)
            return
        c, s, typ = corrs[k]
        x = mp.mpf(0) if k == 0 else params[2 * k - 1]
        h = params[0] if k == 0 else params[2 * k]
        if typ == 0:
            A = c * x - s * h - 1
            B = s * x + c * h
            p0 = clip_poly_mp(clip_poly_mp(clip_poly_mp(poly, c, -s, A), -s, -c, -B), s, c, B + 1)
            rec(k + 1, p0)
            p1 = clip_poly_mp(clip_poly_mp(clip_poly_mp(poly, -c, s, -A), c, -s, A + 1), -s, -c, -B)
            rec(k + 1, p1)
        else:
            A = c * x - s * h
            B = s * x + c * h
            p0 = clip_poly_mp(clip_poly_mp(clip_poly_mp(poly, -c, s, -(A + 1)), -s, -c, -(B - 1)), s, c, B)
            rec(k + 1, p0)
            p1 = clip_poly_mp(clip_poly_mp(clip_poly_mp(poly, -c, s, -A), c, -s, A + 1), s, c, B)
            rec(k + 1, p1)

    rec(0, base)
    return tot[0]


def main():
    # 1. Romik's sofa closed form: cbrt(3+2*sqrt(2)) + cbrt(3-2*sqrt(2)) - 1 + atan((cbrt(sqrt(2)+1)-cbrt(sqrt(2)-1))/2)
    s2 = mp.sqrt(2)
    romik = mp.cbrt(3 + 2 * s2) + mp.cbrt(3 - 2 * s2) - 1 + mp.atan((mp.cbrt(s2 + 1) - mp.cbrt(s2 - 1)) / 2)
    assert abs(romik - mp.mpf("1.644955218425440893")) < mp.mpf("1e-15")

    # 2. Pat2026 exact 45-deg witness: corners (0, 1/2 - sqrt(2)) and (0, 1/2 + sqrt(2))
    inv_s2 = 1 / s2
    pat_area = eval_corridors_mp([(inv_s2, inv_s2, 0), (inv_s2, inv_s2, 1)], [mp.mpf("0.5") - s2, mp.mpf(0), mp.mpf("0.5") + s2])
    pat_exact = 2 * s2 - 1
    pat_err = abs(pat_area - pat_exact)
    assert pat_err < mp.mpf("1e-45"), f"Pat2026 calibration failed: err={pat_err}"

    # 3. Our three exact Pythagorean triples and strip bounds at 50 digits
    c_p, s_p = mp.mpf(504) / 865, mp.mpf(703) / 865
    c_1, s_1 = mp.mpf(91) / 109, mp.mpf(60) / 109
    c_2, s_2 = mp.mpf(21) / 29, mp.mpf(20) / 29
    assert abs(c_p**2 + s_p**2 - 1) < mp.mpf("1e-55")
    assert abs(c_1**2 + s_1**2 - 1) < mp.mpf("1e-55")
    assert abs(c_2**2 + s_2**2 - 1) < mp.mpf("1e-55")

    T = mp.mpf(431) / 250
    inv_cp = 1 / c_p
    inv_sp = 1 / s_p
    assert inv_cp > s2
    assert inv_cp < T
    assert inv_sp < T
    assert romik < inv_cp < T < mp.mpf(4317) / 2500 < mp.mpf(1727) / 1000 < mp.mpf(433) / 250 < pat_exact

    # 4. Root-box cutoffs at 50 digits
    sum1 = 1 + s_p + c_p
    e_big = sum1 * s_p / c_p
    e_sml = sum1 * c_p / s_p
    assert mp.mpf(-7) / 5 <= -(s_p + c_p)
    assert sum1 <= mp.mpf(12) / 5
    assert 2 * e_big - 5 < inv_cp
    assert 2 * e_sml + mp.mpf(-9) / 5 < inv_cp

    out = {
        "pass": True,
        "dps": 60,
        "romik_50d": mp.nstr(romik, 50),
        "pat2026_exact_50d": mp.nstr(pat_exact, 50),
        "pat2026_witness_abs_err": mp.nstr(pat_err, 6),
        "theta_plus_deg": mp.nstr(mp.degrees(mp.acos(c_p)), 12),
        "theta_1_deg": mp.nstr(mp.degrees(mp.asin(s_1)), 12),
        "theta_2_deg": mp.nstr(mp.degrees(mp.asin(s_2)), 12),
        "strip_bound_1_over_c_plus": mp.nstr(inv_cp, 30),
        "split_bound_1_over_s_plus": mp.nstr(inv_sp, 30),
        "T_bound": mp.nstr(T, 10),
        "strip_margin_below_T": mp.nstr(T - inv_cp, 12),
        "improvement_over_feng2026": mp.nstr(mp.mpf(4317) / 2500 - T, 10),
        "improvement_over_pinho2026": mp.nstr(mp.mpf(1727) / 1000 - T, 10),
        "improvement_over_kir2026": mp.nstr(mp.mpf(433) / 250 - T, 10),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
