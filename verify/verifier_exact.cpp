/*
 * Clean-room independent exact rational verifier #2 (C++20 + self-contained BigRat + zlib + OpenMP).
 * ZERO floating-point types or operations anywhere in this file.
 * ZERO external multiprecision dependencies (compiles with just g++ -O3 -fopenmp -std=c++20 -lz).
 *
 * Uses a fast int64/__int128 exact rational fast-path with seamless promotion to arbitrary-precision
 * base-2^30 BigInt on any potential overflow, giving 100% exact Q arithmetic with zero overflow risk.
 * Independently verifies all side conditions, tree structure, symmetry prunes, promote clamps,
 * and every single leaf bound min(U_fat(P), U_tan(P)) < T in Q.
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <numeric>
#include <vector>
#include <zlib.h>
#include <omp.h>

static constexpr int MAXV = 32;
static constexpr int MAXK = 5;
static constexpr int MAXD = 9;
static constexpr int MAXP = 32;
static constexpr int64_t CLAMP_SCALE = 64;

/* ---- Exact arbitrary-precision signed BigInt (base 2^30) ---- */
struct BigInt {
    static constexpr uint32_t BASE = 1u << 30;
    static constexpr uint32_t MASK = BASE - 1;
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d; // little-endian limbs

    BigInt() = default;
    BigInt(int64_t v) { set_i64(v); }
    BigInt(__int128 v) { set_i128(v); }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    void set_i64(int64_t v) {
        d.clear();
        if (v == 0) { sign = 0; return; }
        uint64_t u;
        if (v < 0) { sign = -1; u = (uint64_t)(-(v + 1)) + 1; }
        else { sign = 1; u = (uint64_t)v; }
        while (u) { d.push_back((uint32_t)(u & MASK)); u >>= 30; }
    }
    void set_i128(__int128 v) {
        d.clear();
        if (v == 0) { sign = 0; return; }
        unsigned __int128 u;
        if (v < 0) { sign = -1; u = (unsigned __int128)(-(v + 1)) + 1; }
        else { sign = 1; u = (unsigned __int128)v; }
        while (u) { d.push_back((uint32_t)(u & MASK)); u >>= 30; }
    }
    bool fits_i64(int64_t &out) const {
        if (sign == 0) { out = 0; return true; }
        if (d.size() > 3) return false;
        unsigned __int128 u = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) u = (u << 30) | d[i];
        if (sign > 0) {
            if (u > (unsigned __int128)INT64_MAX) return false;
            out = (int64_t)u; return true;
        } else {
            if (u > (unsigned __int128)INT64_MAX) return false; // keep symmetric [-INT64_MAX, INT64_MAX]
            out = -(int64_t)u; return true;
        }
    }
    static int cmp_abs(const BigInt &a, const BigInt &b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; --i)
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    static int cmp(const BigInt &a, const BigInt &b) {
        if (a.sign != b.sign) return a.sign < b.sign ? -1 : 1;
        if (a.sign == 0) return 0;
        return a.sign * cmp_abs(a, b);
    }
    static BigInt add_abs(const BigInt &a, const BigInt &b) {
        BigInt r; r.sign = 1;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            r.d[i] = (uint32_t)(s & MASK);
            carry = s >> 30;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.trim();
        return r;
    }
    static BigInt sub_abs(const BigInt &a, const BigInt &b) { // assumes |a| >= |b|
        BigInt r; r.sign = 1;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (diff < 0) { diff += BASE; borrow = 1; } else borrow = 0;
            r.d[i] = (uint32_t)diff;
        }
        r.trim();
        return r;
    }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }
    BigInt abs_val() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }
    BigInt operator+(const BigInt &b) const {
        if (sign == 0) return b;
        if (b.sign == 0) return *this;
        if (sign == b.sign) { BigInt r = add_abs(*this, b); r.sign = sign; return r; }
        int c = cmp_abs(*this, b);
        if (c == 0) return BigInt(int64_t(0));
        if (c > 0) { BigInt r = sub_abs(*this, b); r.sign = sign; return r; }
        BigInt r = sub_abs(b, *this); r.sign = b.sign; return r;
    }
    BigInt operator-(const BigInt &b) const { return *this + (-b); }
    BigInt operator*(const BigInt &b) const {
        if (sign == 0 || b.sign == 0) return BigInt(int64_t(0));
        BigInt r; r.sign = sign * b.sign;
        r.d.assign(d.size() + b.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0, ai = d[i];
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + ai * b.d[j] + carry;
                r.d[i + j] = (uint32_t)(cur & MASK);
                carry = cur >> 30;
            }
            if (carry) r.d[i + b.d.size()] += (uint32_t)carry;
        }
        r.trim();
        return r;
    }
    void mul_small_add(uint32_t m, uint32_t addv) {
        uint64_t carry = addv;
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t cur = (uint64_t)d[i] * m + carry;
            d[i] = (uint32_t)(cur & MASK);
            carry = cur >> 30;
        }
        if (carry) d.push_back((uint32_t)carry);
        if (!d.empty() && sign == 0) sign = 1;
    }
    void shift_right_1() {
        uint32_t carry = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) {
            uint32_t nxt = d[i] & 1;
            d[i] = (d[i] >> 1) | (carry << 29);
            carry = nxt;
        }
        trim();
    }
    void shift_left_k(int k) {
        if (sign == 0 || k == 0) return;
        int w = k / 30, b = k % 30;
        if (b) {
            uint32_t carry = 0;
            for (size_t i = 0; i < d.size(); ++i) {
                uint64_t cur = ((uint64_t)d[i] << b) | carry;
                d[i] = (uint32_t)(cur & MASK);
                carry = (uint32_t)(cur >> 30);
            }
            if (carry) d.push_back(carry);
        }
        if (w) d.insert(d.begin(), w, 0);
    }
    int ctz() const {
        int r = 0;
        for (uint32_t limb : d) {
            if (limb == 0) { r += 30; continue; }
            r += __builtin_ctz(limb);
            break;
        }
        return r;
    }
    void shift_right_k(int k) {
        if (sign == 0 || k == 0) return;
        int w = k / 30, b = k % 30;
        if (w >= (int)d.size()) { d.clear(); sign = 0; return; }
        if (w) d.erase(d.begin(), d.begin() + w);
        if (b) {
            uint32_t carry = 0;
            for (int i = (int)d.size() - 1; i >= 0; --i) {
                uint32_t nxt = d[i] & ((1u << b) - 1);
                d[i] = (d[i] >> b) | (carry << (30 - b));
                carry = nxt;
            }
        }
        trim();
    }
    // Exact unsigned divmod: a = q*b + rem (b > 0)
    static void divmod_abs(const BigInt &a, const BigInt &b, BigInt &q, BigInt &rem) {
        int c = cmp_abs(a, b);
        if (c < 0) { q = BigInt(int64_t(0)); rem = a.abs_val(); return; }
        if (c == 0) { q = BigInt(int64_t(1)); rem = BigInt(int64_t(0)); return; }
        if (b.d.size() == 1) {
            uint32_t bv = b.d[0];
            q.d.assign(a.d.size(), 0); q.sign = 1;
            uint64_t cur = 0;
            for (int i = (int)a.d.size() - 1; i >= 0; --i) {
                cur = (cur << 30) | a.d[i];
                q.d[i] = (uint32_t)(cur / bv);
                cur %= bv;
            }
            q.trim();
            rem = BigInt((int64_t)cur);
            return;
        }
        // Binary long division (exact, zero edge-case bugs, only invoked on rare >64-bit GCD/reduce)
        int nbits = ((int)a.d.size() - 1) * 30 + (32 - __builtin_clz(a.d.back()));
        int mbits = ((int)b.d.size() - 1) * 30 + (32 - __builtin_clz(b.d.back()));
        int shift = nbits - mbits;
        BigInt bd = b.abs_val(); bd.shift_left_k(shift);
        rem = a.abs_val();
        q.d.assign((shift / 30) + 1, 0); q.sign = 1;
        for (int i = shift; i >= 0; --i) {
            if (cmp_abs(rem, bd) >= 0) {
                rem = sub_abs(rem, bd);
                q.d[i / 30] |= (1u << (i % 30));
            }
            bd.shift_right_1();
        }
        q.trim(); rem.trim();
    }
    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs_val(); b = b.abs_val();
        if (a.sign == 0) return b;
        if (b.sign == 0) return a;
        int za = a.ctz(), zb = b.ctz(), sh = std::min(za, zb);
        a.shift_right_k(za); b.shift_right_k(zb);
        while (b.sign != 0) {
            // Fast 128-bit exit whenever both fit!
            if (a.d.size() <= 4 && b.d.size() <= 4) {
                unsigned __int128 ua = 0, ub = 0;
                for (int i = (int)a.d.size() - 1; i >= 0; --i) ua = (ua << 30) | a.d[i];
                for (int i = (int)b.d.size() - 1; i >= 0; --i) ub = (ub << 30) | b.d[i];
                while (ub) { unsigned __int128 t = ua % ub; ua = ub; ub = t; }
                BigInt r; r.set_i128((__int128)ua); r.shift_left_k(sh); return r;
            }
            int c = cmp_abs(a, b);
            if (c == 0) break;
            if (c < 0) std::swap(a, b);
            a = sub_abs(a, b);
            a.shift_right_k(a.ctz());
        }
        a.shift_left_k(sh);
        return a;
    }
    static BigInt div_exact(const BigInt &a, const BigInt &b) {
        BigInt q, rem;
        divmod_abs(a, b, q, rem);
        if (q.sign != 0) q.sign = a.sign * b.sign;
        return q;
    }
};

static inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}
static inline unsigned __int128 gcd_u128(unsigned __int128 a, unsigned __int128 b) {
    while (b) { unsigned __int128 t = a % b; a = b; b = t; }
    return a;
}

/* ---- Hybrid Exact Rational QVal (fast int64 + seamless BigInt fallback) ---- */
struct QVal {
    bool big = false;
    int64_t n = 0;
    int64_t d = 1; // always > 0 when !big
    BigInt bn, bd;

    QVal() = default;
    QVal(int64_t num, int64_t den = 1) { set_i64(num, den); }

    void set_i64(int64_t num, int64_t den = 1) {
        big = false;
        if (den < 0) { num = -num; den = -den; }
        if (num == 0) { n = 0; d = 1; return; }
        uint64_t an = (uint64_t)(num < 0 ? -num : num);
        uint64_t g = gcd_u64(an, (uint64_t)den);
        n = num / (int64_t)g;
        d = den / (int64_t)g;
    }
    static QVal from_i128(__int128 num, __int128 den) {
        if (den < 0) { num = -num; den = -den; }
        if (num == 0) return QVal(0, 1);
        unsigned __int128 an = (unsigned __int128)(num < 0 ? -num : num);
        unsigned __int128 ad = (unsigned __int128)den;
        unsigned __int128 g = gcd_u128(an, ad);
        num /= (__int128)g;
        den /= (__int128)g;
        static constexpr __int128 LIM = (__int128)INT64_MAX;
        if (num >= -LIM && num <= LIM && den <= LIM) {
            QVal r; r.big = false; r.n = (int64_t)num; r.d = (int64_t)den; return r;
        }
        QVal r; r.big = true; r.bn.set_i128(num); r.bd.set_i128(den); return r;
    }
    static QVal from_big(BigInt num, BigInt den) {
        if (den.sign < 0) { num = -num; den = -den; }
        if (num.sign == 0) return QVal(0, 1);
        BigInt g = BigInt::gcd(num, den);
        if (!(g.d.size() == 1 && g.d[0] == 1)) {
            num = BigInt::div_exact(num, g);
            den = BigInt::div_exact(den, g);
        }
        int64_t sn, sd;
        if (num.fits_i64(sn) && den.fits_i64(sd)) {
            QVal r; r.big = false; r.n = sn; r.d = sd; return r;
        }
        QVal r; r.big = true; r.bn = std::move(num); r.bd = std::move(den); return r;
    }
    BigInt get_bn() const { return big ? bn : BigInt(n); }
    BigInt get_bd() const { return big ? bd : BigInt(d); }
    int sgn() const { return big ? bn.sign : (n > 0 ? 1 : (n < 0 ? -1 : 0)); }
    bool is_zero() const { return sgn() == 0; }

    QVal operator-() const {
        QVal r = *this;
        if (r.big) r.bn = -r.bn; else r.n = -r.n;
        return r;
    }
    QVal abs_val() const { return sgn() < 0 ? -(*this) : *this; }

    static int cmp(const QVal &a, const QVal &b) {
        if (!a.big && !b.big) {
            __int128 lhs = (__int128)a.n * (__int128)b.d;
            __int128 rhs = (__int128)b.n * (__int128)a.d;
            return lhs < rhs ? -1 : (lhs > rhs ? 1 : 0);
        }
        return BigInt::cmp(a.get_bn() * b.get_bd(), b.get_bn() * a.get_bd());
    }
    bool operator==(const QVal &b) const { return cmp(*this, b) == 0; }
    bool operator!=(const QVal &b) const { return cmp(*this, b) != 0; }
    bool operator<(const QVal &b)  const { return cmp(*this, b) < 0; }
    bool operator<=(const QVal &b) const { return cmp(*this, b) <= 0; }
    bool operator>(const QVal &b)  const { return cmp(*this, b) > 0; }
    bool operator>=(const QVal &b) const { return cmp(*this, b) >= 0; }

    QVal operator+(const QVal &b) const {
        if (!big && !b.big) {
            uint64_t g = gcd_u64((uint64_t)d, (uint64_t)b.d);
            __int128 d1 = d / (int64_t)g, d2 = b.d / (int64_t)g;
            // Check safe __int128 bounds: |n|, d <= 2^62 -> n*d2 <= 2^124; sum <= 2^125 < 2^127!
            if (d <= (1LL << 61) && b.d <= (1LL << 61) &&
                std::llabs(n) <= (1LL << 61) && std::llabs(b.n) <= (1LL << 61)) {
                __int128 num = (__int128)n * d2 + (__int128)b.n * d1;
                __int128 den = (__int128)d * d2;
                return from_i128(num, den);
            }
        }
        return from_big(get_bn() * b.get_bd() + b.get_bn() * get_bd(), get_bd() * b.get_bd());
    }
    QVal operator-(const QVal &b) const { return *this + (-b); }
    QVal operator*(const QVal &b) const {
        if (!big && !b.big) {
            if (n == 0 || b.n == 0) return QVal(0, 1);
            uint64_t g1 = gcd_u64((uint64_t)std::llabs(n), (uint64_t)b.d);
            uint64_t g2 = gcd_u64((uint64_t)std::llabs(b.n), (uint64_t)d);
            int64_t n1 = n / (int64_t)g1, d2 = b.d / (int64_t)g1;
            int64_t n2 = b.n / (int64_t)g2, d1 = d / (int64_t)g2;
            __int128 num = (__int128)n1 * (__int128)n2;
            __int128 den = (__int128)d1 * (__int128)d2;
            return from_i128(num, den);
        }
        return from_big(get_bn() * b.get_bn(), get_bd() * b.get_bd());
    }
    QVal operator/(const QVal &b) const {
        QVal inv;
        if (!b.big) {
            if (b.n < 0) inv.set_i64(-b.d, -b.n); else inv.set_i64(b.d, b.n);
            return (*this) * inv;
        }
        return from_big(get_bn() * b.get_bd(), get_bd() * b.get_bn());
    }
    QVal half() const {
        if (!big) {
            if ((n & 1) == 0) return QVal(n >> 1, d);
            if (d <= (1LL << 61)) return QVal(n, d << 1);
        }
        return (*this) * QVal(1, 2);
    }
};

struct QPoly {
    int n = 0;
    QVal x[MAXV], y[MAXV];
};

static inline QPoly make_strip() {
    QPoly p; p.n = 4;
    p.x[0] = QVal(-20); p.y[0] = QVal(0);
    p.x[1] = QVal(20);  p.y[1] = QVal(0);
    p.x[2] = QVal(20);  p.y[2] = QVal(1);
    p.x[3] = QVal(-20); p.y[3] = QVal(1);
    return p;
}

static QPoly clip_poly(const QPoly &in, const QVal &a, const QVal &b, const QVal &c) {
    QPoly out;
    if (in.n < 3) return out;
    int prev = in.n - 1;
    QVal dA = a * in.x[prev] + b * in.y[prev] - c;
    bool inA = (dA.sgn() <= 0);
    for (int i = 0; i < in.n; ++i) {
        QVal dB = a * in.x[i] + b * in.y[i] - c;
        bool inB = (dB.sgn() <= 0);
        if (inA != inB) {
            QVal t = dA / (dA - dB);
            out.x[out.n] = in.x[prev] + t * (in.x[i] - in.x[prev]);
            out.y[out.n] = in.y[prev] + t * (in.y[i] - in.y[prev]);
            out.n++;
        }
        if (inB) {
            out.x[out.n] = in.x[i];
            out.y[out.n] = in.y[i];
            out.n++;
        }
        prev = i; dA = dB; inA = inB;
    }
    return out;
}

static QVal poly_area(const QPoly &p) {
    if (p.n < 3) return QVal(0);
    QVal acc(0);
    for (int i = 0, j = p.n - 1; i < p.n; j = i++) {
        acc = acc + (p.x[j] * p.y[i] - p.x[i] * p.y[j]);
    }
    return acc.abs_val().half();
}

struct QCorr {
    QVal c, s;
    int type, param_mode, d0, d1;
};

struct QHP {
    QVal nx, ny, rhs_mid, rhs_max, g0, g1, dr;
    int i0 = -1, i1 = -1;
};

static QHP make_hp(const QVal &nx, const QVal &ny, int64_t base_i,
                   int i0, const QVal &g0, int i1, const QVal &g1,
                   const QVal *mid, const QVal *rad) {
    QHP h;
    h.nx = nx; h.ny = ny; h.i0 = i0; h.i1 = i1; h.g0 = g0; h.g1 = g1;
    h.rhs_mid = QVal(base_i);
    h.dr = QVal(0);
    if (i0 >= 0) { h.rhs_mid = h.rhs_mid + g0 * mid[i0]; h.dr = h.dr + g0.abs_val() * rad[i0]; }
    if (i1 >= 0) { h.rhs_mid = h.rhs_mid + g1 * mid[i1]; h.dr = h.dr + g1.abs_val() * rad[i1]; }
    h.rhs_max = h.rhs_mid + h.dr;
    return h;
}

struct QQuad { QVal a1, b1, c1, a2, b2, c2; };
struct QSurv { bool active = false, has_any = false; QVal c, s, umin, umax, wmin, wmax; };

static QVal area_minus_quads(const QPoly &p, const QQuad *qs, int K, int idx, QSurv *sb) {
    if (p.n < 3) return QVal(0);
    if (idx == K) {
        QVal a = poly_area(p);
        if (sb && sb->active && a.sgn() > 0) {
            for (int i = 0; i < p.n; ++i) {
                QVal u = sb->c * p.x[i] - sb->s * p.y[i];
                QVal w = sb->s * p.x[i] + sb->c * p.y[i];
                if (!sb->has_any) {
                    sb->umin = sb->umax = u; sb->wmin = sb->wmax = w; sb->has_any = true;
                } else {
                    if (u < sb->umin) sb->umin = u;
                    if (u > sb->umax) sb->umax = u;
                    if (w < sb->wmin) sb->wmin = w;
                    if (w > sb->wmax) sb->wmax = w;
                }
            }
        }
        return a;
    }
    const QQuad &q = qs[idx];
    bool n1 = false, n2 = false;
    for (int i = 0; i < p.n; ++i) {
        if ((q.a1 * p.x[i] + q.b1 * p.y[i] - q.c1).sgn() < 0) n1 = true;
        if ((q.a2 * p.x[i] + q.b2 * p.y[i] - q.c2).sgn() < 0) n2 = true;
    }
    if (!n1 || !n2) return area_minus_quads(p, qs, K, idx + 1, sb);
    QPoly p1 = clip_poly(p, -q.a1, -q.b1, -q.c1);
    QPoly p2 = clip_poly(p, q.a1, q.b1, q.c1);
    if (p2.n >= 3) p2 = clip_poly(p2, -q.a2, -q.b2, -q.c2);
    return area_minus_quads(p1, qs, K, idx + 1, sb) + area_minus_quads(p2, qs, K, idx + 1, sb);
}

static QVal compute_U_fat(const QCorr *C, int K, const QVal *mid, const QVal *rad, QSurv *sb = nullptr) {
    QPoly cur = make_strip();
    QVal zero(0), one(1), neg_one(-1);
    for (int k = 0; k < K; ++k) {
        QHP h1, h2;
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) {
                h1 = make_hp(C[k].c, -C[k].s, 0, C[k].d0, -C[k].s, -1, zero, mid, rad);
                h2 = make_hp(-C[k].s, -C[k].c, 0, C[k].d0, -C[k].c, -1, zero, mid, rad);
            } else if (C[k].param_mode == 1) {
                h1 = make_hp(C[k].c, -C[k].s, 0, C[k].d0, C[k].c, C[k].d1, -C[k].s, mid, rad);
                h2 = make_hp(-C[k].s, -C[k].c, 0, C[k].d0, -C[k].s, C[k].d1, -C[k].c, mid, rad);
            } else {
                h1 = make_hp(C[k].c, -C[k].s, 1, C[k].d0, one, -1, zero, mid, rad);
                h2 = make_hp(-C[k].s, -C[k].c, 0, C[k].d1, neg_one, -1, zero, mid, rad);
            }
        } else {
            if (C[k].param_mode == 1) {
                h1 = make_hp(-C[k].c, C[k].s, 0, C[k].d0, -C[k].c, C[k].d1, C[k].s, mid, rad);
                h2 = make_hp(C[k].s, C[k].c, 0, C[k].d0, C[k].s, C[k].d1, C[k].c, mid, rad);
            } else {
                h1 = make_hp(-C[k].c, C[k].s, 0, C[k].d0, neg_one, -1, zero, mid, rad);
                h2 = make_hp(C[k].s, C[k].c, 0, C[k].d1, one, -1, zero, mid, rad);
            }
        }
        cur = clip_poly(cur, h1.nx, h1.ny, h1.rhs_max); if (cur.n < 3) return QVal(0);
        cur = clip_poly(cur, h2.nx, h2.ny, h2.rhs_max); if (cur.n < 3) return QVal(0);
    }
    QQuad qs[MAXK];
    for (int k = 0; k < K; ++k) {
        QVal Amid, Ar, Bmid, Br;
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) {
                Amid = -C[k].s * mid[C[k].d0] - one; Ar = C[k].s * rad[C[k].d0];
                Bmid =  C[k].c * mid[C[k].d0];       Br = C[k].c * rad[C[k].d0];
            } else if (C[k].param_mode == 1) {
                Amid = C[k].c * mid[C[k].d0] - C[k].s * mid[C[k].d1] - one;
                Ar   = C[k].c * rad[C[k].d0] + C[k].s * rad[C[k].d1];
                Bmid = C[k].s * mid[C[k].d0] + C[k].c * mid[C[k].d1];
                Br   = C[k].s * rad[C[k].d0] + C[k].c * rad[C[k].d1];
            } else {
                Amid = mid[C[k].d0]; Ar = rad[C[k].d0];
                Bmid = mid[C[k].d1]; Br = rad[C[k].d1];
            }
            qs[k] = {C[k].c, -C[k].s, Amid - Ar, -C[k].s, -C[k].c, -(Bmid + Br + one)};
        } else {
            if (C[k].param_mode == 1) {
                Amid = C[k].c * mid[C[k].d0] - C[k].s * mid[C[k].d1];
                Ar   = C[k].c * rad[C[k].d0] + C[k].s * rad[C[k].d1];
                Bmid = C[k].s * mid[C[k].d0] + C[k].c * mid[C[k].d1];
                Br   = C[k].s * rad[C[k].d0] + C[k].c * rad[C[k].d1];
            } else {
                Amid = mid[C[k].d0]; Ar = rad[C[k].d0];
                Bmid = mid[C[k].d1]; Br = rad[C[k].d1];
            }
            qs[k] = {-C[k].c, C[k].s, -(Amid + Ar + one), C[k].s, C[k].c, Bmid - Br - one};
        }
    }
    return area_minus_quads(cur, qs, K, 0, sb);
}

struct QTanCtx {
    QHP arm_hp[MAXK][2][3];
    int K, D;
    const QVal *rad;
    int chosen[MAXK];
    QVal sum_fat_only{0};
    QVal ca[MAXP], cf[MAXP], cg[MAXP][MAXD];
    int nc = 0;

    void rec(int k, const QPoly &pf, const QPoly &pm) {
        if (pf.n < 3) return;
        if (k == K) {
            QVal fat = poly_area(pf);
            if (fat.is_zero()) return;
            QVal a0 = poly_area(pm);
            if (a0.is_zero()) { sum_fat_only = sum_fat_only + fat; return; }
            QVal gam[MAXD];
            QVal one(1);
            for (int e = 0; e < pm.n; ++e) {
                int f = (e + 1 == pm.n ? 0 : e + 1);
                QVal dx = pm.x[f] - pm.x[e], dy = pm.y[f] - pm.y[e];
                if (dx.is_zero() && dy.is_zero()) continue;
                if (pm.y[e].is_zero() && pm.y[f].is_zero()) continue;
                if (pm.y[e] == one && pm.y[f] == one) continue;
                const QHP *best_h = nullptr;
                for (int j = 0; j < K; ++j) {
                    int b = chosen[j];
                    for (int t = 0; t < 3; ++t) {
                        const QHP &h = arm_hp[j][b][t];
                        if (h.nx * pm.x[e] + h.ny * pm.y[e] != h.rhs_mid) continue;
                        if (h.nx * pm.x[f] + h.ny * pm.y[f] != h.rhs_mid) continue;
                        if ((h.nx * dy - h.ny * dx).sgn() <= 0) continue;
                        if (!best_h || h.dr < best_h->dr) best_h = &h;
                    }
                }
                if (best_h) {
                    QVal elen = (best_h->nx * dy - best_h->ny * dx).abs_val();
                    if (best_h->i0 >= 0) gam[best_h->i0] = gam[best_h->i0] + elen * best_h->g0;
                    if (best_h->i1 >= 0) gam[best_h->i1] = gam[best_h->i1] + elen * best_h->g1;
                }
            }
            QVal m(0);
            for (int d = 0; d < D; ++d) m = m + gam[d].abs_val() * rad[d];
            QVal quad = (m * m) / (QVal(4) * a0);
            QVal a_plus_q = a0 + quad;
            if (a_plus_q <= fat + m && nc < MAXP) {
                ca[nc] = a_plus_q; cf[nc] = fat;
                for (int d = 0; d < D; ++d) cg[nc][d] = gam[d];
                nc++;
            } else {
                sum_fat_only = sum_fat_only + fat;
            }
            return;
        }
        for (int b = 0; b < 2; ++b) {
            chosen[k] = b;
            QPoly pf2 = pf;
            for (int t = 0; t < 3; ++t) {
                pf2 = clip_poly(pf2, arm_hp[k][b][t].nx, arm_hp[k][b][t].ny, arm_hp[k][b][t].rhs_max);
                if (pf2.n < 3) break;
            }
            if (pf2.n < 3) continue;
            QPoly pm2 = pm;
            if (pm2.n >= 3) {
                for (int t = 0; t < 3; ++t) {
                    pm2 = clip_poly(pm2, arm_hp[k][b][t].nx, arm_hp[k][b][t].ny, arm_hp[k][b][t].rhs_mid);
                    if (pm2.n < 3) break;
                }
            }
            rec(k + 1, pf2, pm2);
        }
    }
};

static QVal compute_U_tan(const QCorr *C, int K, int D, const QVal *mid, const QVal *rad, const QVal &T) {
    QTanCtx ctx; ctx.K = K; ctx.D = D; ctx.rad = rad;
    QVal zero(0), one(1), neg_one(-1);
    for (int k = 0; k < K; ++k) {
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) {
                int ih = C[k].d0;
                ctx.arm_hp[k][0][0] = make_hp(C[k].c, -C[k].s, -1, ih, -C[k].s, -1, zero, mid, rad);
                ctx.arm_hp[k][0][1] = make_hp(-C[k].s, -C[k].c, 0, ih, -C[k].c, -1, zero, mid, rad);
                ctx.arm_hp[k][0][2] = make_hp(C[k].s, C[k].c, 1, ih, C[k].c, -1, zero, mid, rad);
                ctx.arm_hp[k][1][0] = make_hp(-C[k].c, C[k].s, 1, ih, C[k].s, -1, zero, mid, rad);
                ctx.arm_hp[k][1][1] = make_hp(C[k].c, -C[k].s, 0, ih, -C[k].s, -1, zero, mid, rad);
                ctx.arm_hp[k][1][2] = make_hp(-C[k].s, -C[k].c, 0, ih, -C[k].c, -1, zero, mid, rad);
            } else if (C[k].param_mode == 1) {
                int ix = C[k].d0, ih = C[k].d1;
                ctx.arm_hp[k][0][0] = make_hp(C[k].c, -C[k].s, -1, ix, C[k].c, ih, -C[k].s, mid, rad);
                ctx.arm_hp[k][0][1] = make_hp(-C[k].s, -C[k].c, 0, ix, -C[k].s, ih, -C[k].c, mid, rad);
                ctx.arm_hp[k][0][2] = make_hp(C[k].s, C[k].c, 1, ix, C[k].s, ih, C[k].c, mid, rad);
                ctx.arm_hp[k][1][0] = make_hp(-C[k].c, C[k].s, 1, ix, -C[k].c, ih, C[k].s, mid, rad);
                ctx.arm_hp[k][1][1] = make_hp(C[k].c, -C[k].s, 0, ix, C[k].c, ih, -C[k].s, mid, rad);
                ctx.arm_hp[k][1][2] = make_hp(-C[k].s, -C[k].c, 0, ix, -C[k].s, ih, -C[k].c, mid, rad);
            } else {
                int iA = C[k].d0, iB = C[k].d1;
                ctx.arm_hp[k][0][0] = make_hp(C[k].c, -C[k].s, 0, iA, one, -1, zero, mid, rad);
                ctx.arm_hp[k][0][1] = make_hp(-C[k].s, -C[k].c, 0, iB, neg_one, -1, zero, mid, rad);
                ctx.arm_hp[k][0][2] = make_hp(C[k].s, C[k].c, 1, iB, one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][0] = make_hp(-C[k].c, C[k].s, 0, iA, neg_one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][1] = make_hp(C[k].c, -C[k].s, 1, iA, one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][2] = make_hp(-C[k].s, -C[k].c, 0, iB, neg_one, -1, zero, mid, rad);
            }
        } else {
            if (C[k].param_mode == 1) {
                int ix = C[k].d0, ih = C[k].d1;
                ctx.arm_hp[k][0][0] = make_hp(-C[k].c, C[k].s, -1, ix, -C[k].c, ih, C[k].s, mid, rad);
                ctx.arm_hp[k][0][1] = make_hp(-C[k].s, -C[k].c, 1, ix, -C[k].s, ih, -C[k].c, mid, rad);
                ctx.arm_hp[k][0][2] = make_hp(C[k].s, C[k].c, 0, ix, C[k].s, ih, C[k].c, mid, rad);
                ctx.arm_hp[k][1][0] = make_hp(-C[k].c, C[k].s, 0, ix, -C[k].c, ih, C[k].s, mid, rad);
                ctx.arm_hp[k][1][1] = make_hp(C[k].c, -C[k].s, 1, ix, C[k].c, ih, -C[k].s, mid, rad);
                ctx.arm_hp[k][1][2] = make_hp(C[k].s, C[k].c, 0, ix, C[k].s, ih, C[k].c, mid, rad);
            } else {
                int iA = C[k].d0, iB = C[k].d1;
                ctx.arm_hp[k][0][0] = make_hp(-C[k].c, C[k].s, -1, iA, neg_one, -1, zero, mid, rad);
                ctx.arm_hp[k][0][1] = make_hp(-C[k].s, -C[k].c, 1, iB, neg_one, -1, zero, mid, rad);
                ctx.arm_hp[k][0][2] = make_hp(C[k].s, C[k].c, 0, iB, one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][0] = make_hp(-C[k].c, C[k].s, 0, iA, neg_one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][1] = make_hp(C[k].c, -C[k].s, 1, iA, one, -1, zero, mid, rad);
                ctx.arm_hp[k][1][2] = make_hp(C[k].s, C[k].c, 0, iB, one, -1, zero, mid, rad);
            }
        }
    }
    QPoly base = make_strip();
    ctx.rec(0, base, base);
    if (ctx.nc == 0) return ctx.sum_fat_only;

    auto lin = [&](const QVal *G) {
        QVal s(0);
        for (int d = 0; d < D; ++d) s = s + G[d].abs_val() * rad[d];
        return s;
    };
    int in[MAXP];
    QVal Gs[MAXD], base_sum = ctx.sum_fat_only;
    for (int i = 0; i < ctx.nc; ++i) {
        in[i] = 1; base_sum = base_sum + ctx.ca[i];
        for (int d = 0; d < D; ++d) Gs[d] = Gs[d] + ctx.cg[i][d];
    }
    QVal best = base_sum + lin(Gs);
    if (best < T) return best;

    bool imp = true;
    while (imp) {
        imp = false;
        for (int i = 0; i < ctx.nc; ++i) {
            QVal nb = in[i] ? (base_sum - ctx.ca[i] + ctx.cf[i]) : (base_sum - ctx.cf[i] + ctx.ca[i]);
            QVal G2[MAXD];
            for (int d = 0; d < D; ++d) G2[d] = in[i] ? (Gs[d] - ctx.cg[i][d]) : (Gs[d] + ctx.cg[i][d]);
            QVal cand = nb + lin(G2);
            if (cand < best) {
                in[i] ^= 1; base_sum = nb;
                for (int d = 0; d < D; ++d) Gs[d] = G2[d];
                best = cand; imp = true;
                if (best < T) return best;
            }
        }
    }
    if (best >= T && ctx.nc <= 10) {
        for (int S = 0; S < (1 << ctx.nc); ++S) {
            QVal t = ctx.sum_fat_only, G2[MAXD];
            for (int i = 0; i < ctx.nc; ++i) {
                if ((S >> i) & 1) { t = t + ctx.ca[i]; for (int d = 0; d < D; ++d) G2[d] = G2[d] + ctx.cg[i][d]; }
                else t = t + ctx.cf[i];
            }
            t = t + lin(G2);
            if (t < best) { best = t; if (best < T) return best; }
        }
    }
    return best;
}

struct QBox { int K = 2, D = 3; QVal lo[MAXD], hi[MAXD]; };
struct VStats { long long fat = 0, tan = 0, sym = 0, p2 = 0, p4 = 0, fails = 0; int code = 0; };

static int16_t read_i16(const uint8_t *buf, size_t &pos, size_t len, bool &err) {
    if (pos + 2 > len) { err = true; return 0; }
    uint16_t u = (uint16_t)buf[pos] | ((uint16_t)buf[pos + 1] << 8);
    pos += 2;
    return (int16_t)u;
}

static bool verify_subtree(const QCorr *C, const QVal &T, const uint8_t *buf, size_t &pos, size_t len,
                           const QBox &b, VStats &st) {
    if (pos >= len) { st.fails++; if (!st.code) st.code = 1; return false; }
    uint8_t tag = buf[pos++];
    if (tag == 0x0F) {
        if (b.lo[0] + b.lo[2] <= QVal(1)) { st.fails++; if (!st.code) st.code = 2; return false; }
        st.sym++; return true;
    }
    if (tag == 0x00) {
        QVal mid[MAXD], rad[MAXD];
        for (int d = 0; d < b.D; ++d) {
            mid[d] = (b.lo[d] + b.hi[d]).half();
            rad[d] = (b.hi[d] - b.lo[d]).half();
        }
        QVal uf = compute_U_fat(C, b.K, mid, rad);
        if (uf < T) { st.fat++; return true; }
        QVal ut = compute_U_tan(C, b.K, b.D, mid, rad, T);
        if (ut < T) { st.tan++; return true; }
        st.fails++; if (!st.code) st.code = 3; return false;
    }
    if (tag == 0x10 || tag == 0x11) {
        int expK = (tag == 0x10 ? 2 : 4), nextK = (tag == 0x10 ? 4 : 5);
        if (b.K != expK) { st.fails++; if (!st.code) st.code = 4; return false; }
        bool err = false;
        QBox bp = b;
        QVal mid[MAXD], rad[MAXD], one(1);
        for (int d = 0; d < b.D; ++d) {
            mid[d] = (b.lo[d] + b.hi[d]).half();
            rad[d] = (b.hi[d] - b.lo[d]).half();
        }
        for (int nk = b.K; nk < nextK; ++nk) {
            int16_t i_loA = read_i16(buf, pos, len, err);
            int16_t i_hiA = read_i16(buf, pos, len, err);
            int16_t i_loB = read_i16(buf, pos, len, err);
            int16_t i_hiB = read_i16(buf, pos, len, err);
            if (err) { st.fails++; if (!st.code) st.code = 1; return false; }
            int dA = 2 * nk - 1, dB = 2 * nk;
            bp.lo[dA] = QVal(i_loA, CLAMP_SCALE); bp.hi[dA] = QVal(i_hiA, CLAMP_SCALE);
            bp.lo[dB] = QVal(i_loB, CLAMP_SCALE); bp.hi[dB] = QVal(i_hiB, CLAMP_SCALE);
            QSurv sb; sb.active = true; sb.c = C[nk].c; sb.s = C[nk].s;
            (void)compute_U_fat(C, b.K, mid, rad, &sb);
            if (sb.has_any) {
                if (bp.lo[dA] > sb.umin - one || bp.hi[dA] < sb.umax) {
                    st.fails++; if (!st.code) st.code = 5; return false;
                }
                QVal req_loB = (C[nk].type == 0) ? (sb.wmin - one) : sb.wmin;
                QVal req_hiB = (C[nk].type == 0) ? sb.wmax : (sb.wmax + one);
                if (bp.lo[dB] > req_loB || bp.hi[dB] < req_hiB) {
                    st.fails++; if (!st.code) st.code = 5; return false;
                }
            }
        }
        if (tag == 0x10) st.p2++; else st.p4++;
        bp.K = nextK; bp.D = 2 * nextK - 1;
        return verify_subtree(C, T, buf, pos, len, bp, st);
    }
    if (tag >= 1 && tag <= b.D) {
        int d = tag - 1;
        QVal m = (b.lo[d] + b.hi[d]).half();
        QBox b1 = b, b2 = b; b1.hi[d] = m; b2.lo[d] = m;
        return verify_subtree(C, T, buf, pos, len, b1, st)
            && verify_subtree(C, T, buf, pos, len, b2, st);
    }
    st.fails++; if (!st.code) st.code = 6; return false;
}

static bool skip_subtree(const uint8_t *buf, size_t &pos, size_t len, int K) {
    if (pos >= len) return false;
    uint8_t tag = buf[pos++];
    if (tag == 0x00 || tag == 0x0F) return true;
    if (tag == 0x10) { if (K != 2 || pos + 16 > len) return false; pos += 16; return skip_subtree(buf, pos, len, 4); }
    if (tag == 0x11) { if (K != 4 || pos + 8 > len) return false; pos += 8; return skip_subtree(buf, pos, len, 5); }
    if (tag >= 1 && tag <= 2 * K - 1) return skip_subtree(buf, pos, len, K) && skip_subtree(buf, pos, len, K);
    return false;
}

struct Task { QBox box; size_t sp, ep; };
static bool collect_tasks(const uint8_t *buf, size_t &pos, size_t len, const QBox &b,
                          int depth, int target_d, std::vector<Task> &tasks) {
    if (depth == target_d || (pos < len && (buf[pos] == 0x00 || buf[pos] == 0x0F || buf[pos] == 0x10 || buf[pos] == 0x11))) {
        size_t s = pos;
        if (!skip_subtree(buf, pos, len, b.K)) return false;
        tasks.push_back({b, s, pos});
        return true;
    }
    if (pos >= len) return false;
    uint8_t tag = buf[pos++];
    if (tag < 1 || tag > b.D) return false;
    int d = tag - 1;
    QVal m = (b.lo[d] + b.hi[d]).half();
    QBox b1 = b, b2 = b; b1.hi[d] = m; b2.lo[d] = m;
    return collect_tasks(buf, pos, len, b1, depth + 1, target_d, tasks)
        && collect_tasks(buf, pos, len, b2, depth + 1, target_d, tasks);
}

static std::vector<uint8_t> load_gz_or_raw(const char *path, bool &ok) {
    ok = false;
    gzFile gz = gzopen(path, "rb");
    if (!gz) return {};
    std::vector<uint8_t> out;
    uint8_t chunk[1 << 16];
    for (;;) {
        int r = gzread(gz, chunk, sizeof(chunk));
        if (r < 0) { gzclose(gz); return {}; }
        if (r == 0) break;
        out.insert(out.end(), chunk, chunk + r);
    }
    gzclose(gz);
    ok = true;
    return out;
}

static bool check_side_conditions(const QCorr *C, const QVal &T, const QBox &root) {
    QVal one(1), two(2);
    for (int k = 0; k < MAXK; ++k) {
        if (C[k].c * C[k].c + C[k].s * C[k].s != one) { std::fprintf(stderr, "FAIL: non-unit angle k=%d\n", k); return false; }
        if (C[k].c.sgn() <= 0 || C[k].s.sgn() <= 0) { std::fprintf(stderr, "FAIL: angle not in (0,pi/2)\n"); return false; }
    }
    QVal inv_c = one / C[0].c, inv_s = one / C[0].s;
    if (inv_c >= T || inv_s >= T) { std::fprintf(stderr, "FAIL: strip/split bound >= T\n"); return false; }
    if (inv_c * inv_c <= two) { std::fprintf(stderr, "FAIL: 1/cos <= sqrt(2)\n"); return false; }
    QVal sc = C[0].s + C[0].c, sum1 = one + sc;
    if (root.lo[0] > -sc || root.hi[0] < one) { std::fprintf(stderr, "FAIL: h0 range\n"); return false; }
    if (root.lo[2] > QVal(0) || root.hi[2] < sum1) { std::fprintf(stderr, "FAIL: h1 range\n"); return false; }
    QVal ebig = sum1 * C[0].s / C[0].c, esml = sum1 * C[0].c / C[0].s;
    if (two * ebig - root.hi[1] >= inv_c) { std::fprintf(stderr, "FAIL: x1 upper cutoff\n"); return false; }
    if (two * esml + root.lo[1] >= inv_c) { std::fprintf(stderr, "FAIL: x1 lower cutoff\n"); return false; }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s <tree.bin[.gz]> [T_num T_den] [c0_num c0_den] [flip_c2]\n", argv[0]);
        return 2;
    }
    int64_t T_num = (argc >= 4 ? std::atoll(argv[2]) : 431);
    int64_t T_den = (argc >= 4 ? std::atoll(argv[3]) : 250);
    int64_t c0_num = (argc >= 6 ? std::atoll(argv[4]) : 504);
    int64_t c0_den = (argc >= 6 ? std::atoll(argv[5]) : 865);
    int flip_c2 = (argc >= 7 ? std::atoi(argv[6]) : 0);

    std::time_t t0 = std::time(nullptr);
    bool load_ok = false;
    std::vector<uint8_t> buf = load_gz_or_raw(argv[1], load_ok);
    if (!load_ok) { std::fprintf(stderr, "FAIL: cannot open %s\n", argv[1]); return 1; }

    QVal T(T_num, T_den);
    QCorr C[MAXK] = {
        {QVal(c0_num, c0_den), QVal(703, 865), 0, 0, 0, -1},
        {QVal(504, 865), QVal(703, 865), 1, 1, 1, 2},
        {QVal(91, 109),  QVal(60, 109),  flip_c2 ? 1 : 0, 2, 3, 4},
        {QVal(91, 109),  QVal(60, 109),  1, 2, 5, 6},
        {QVal(21, 29),   QVal(20, 29),   0, 2, 7, 8},
    };
    QBox root; root.K = 2; root.D = 3;
    root.lo[0] = QVal(-7, 5); root.hi[0] = QVal(1, 1);
    root.lo[1] = QVal(-9, 5); root.hi[1] = QVal(5, 1);
    root.lo[2] = QVal(0, 1);  root.hi[2] = QVal(12, 5);

    if (!check_side_conditions(C, T, root)) return 1;

    std::vector<Task> tasks;
    size_t pos = 0;
    if (!collect_tasks(buf.data(), pos, buf.size(), root, 0, 8, tasks)) {
        std::fprintf(stderr, "FAIL: malformed or truncated tree\n"); return 1;
    }
    if (pos != buf.size()) {
        std::fprintf(stderr, "FAIL: trailing bytes (%zu vs %zu)\n", pos, buf.size()); return 1;
    }

    VStats tot;
    bool any_fail = false;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)tasks.size(); ++i) {
        VStats loc;
        size_t p = tasks[i].sp;
        bool ok = verify_subtree(C, T, buf.data(), p, tasks[i].ep, tasks[i].box, loc);
        if (!ok || p != tasks[i].ep) loc.fails++;
        #pragma omp critical
        {
            tot.fat += loc.fat; tot.tan += loc.tan; tot.sym += loc.sym;
            tot.p2 += loc.p2; tot.p4 += loc.p4; tot.fails += loc.fails;
            if (loc.fails) { any_fail = true; if (!tot.code) tot.code = loc.code; }
        }
    }

    long elapsed = (long)(std::time(nullptr) - t0);
    std::printf("EXACT_CPP_VERIFY %s | T=%lld/%lld | PASS=%d | fat=%lld tan=%lld total_leaves=%lld sym=%lld p2=%lld p4=%lld fails=%lld fail_code=%d | %lds\n",
                argv[1], (long long)T_num, (long long)T_den, !any_fail,
                tot.fat, tot.tan, tot.fat + tot.tan, tot.sym, tot.p2, tot.p4, tot.fails, tot.code, elapsed);
    return any_fail ? 1 : 0;
}
