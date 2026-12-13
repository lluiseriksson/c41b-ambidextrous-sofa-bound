#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Official deterministic certificate generator for C_41b <= 431/250 = 1.724
// 5-corridor (9D) staged B&B:
//   C0 = L1(theta_+): cos=504/865, sin=703/865, outer corner (0, h0)
//   C1 = L2(theta_+): cos=504/865, sin=703/865, outer corner (x1, h1)
//   C2 = L1(theta_1): cos=91/109,  sin=60/109,  rotated offsets (A2, B2)
//   C3 = L2(theta_1): cos=91/109,  sin=60/109,  rotated offsets (A3, B3)
//   C4 = L1(theta_2): cos=21/29,   sin=20/29,   rotated offsets (A4, B4)
// Exact rational root box: [-7/5, 1] x [-9/5, 5] x [0, 12/5] with h0 + h1 <= 1.
// Preorder stream tags:
//   0x00       : Leaf (pruned by min(U_fat, U_tan) < T)
//   0x01..0x09 : Bisect coordinate d = tag - 1 at exact midpoint (left then right)
//   0x0F       : Symmetry prune (lo[0] + lo[2] > 1 strictly)
//   0x10       : Promote K=2 -> K=4, followed by 8 int16_t (grid 1/64): loA2,hiA2,loB2,hiB2,loA3,hiA3,loB3,hiB3
//   0x11       : Promote K=4 -> K=5, followed by 4 int16_t (grid 1/64): loA4,hiA4,loB4,hiB4

static constexpr double T_EXACT  = 431.0 / 250.0;       // 1.724
static constexpr double T_SEARCH = T_EXACT - 4e-6;      // 1.723996 conservative search margin
static constexpr int    CLAMP_SCALE = 64;

struct Poly { int n = 0; double x[32], y[32]; };
static inline Poly make_strip() {
    Poly p; p.n = 4;
    p.x[0]=-20; p.y[0]=0; p.x[1]=20; p.y[1]=0; p.x[2]=20; p.y[2]=1; p.x[3]=-20; p.y[3]=1;
    return p;
}
static inline Poly clip_poly(const Poly& p, double a, double b, double c) {
    Poly r; if (p.n < 3) return r;
    int n = p.n; double px=p.x[n-1], py=p.y[n-1], dA=a*px+b*py-c; bool inA=(dA<=1e-12);
    for (int i = 0; i < n; ++i) {
        double cx=p.x[i], cy=p.y[i], dB=a*cx+b*cy-c; bool inB=(dB<=1e-12);
        if (inA != inB) { double t=dA/(dA-dB); r.x[r.n]=px+t*(cx-px); r.y[r.n]=py+t*(cy-py); r.n++; }
        if (inB) { r.x[r.n]=cx; r.y[r.n]=cy; r.n++; }
        px=cx; py=cy; dA=dB; inA=inB;
    }
    return r;
}
static inline double poly_area(const Poly& p) {
    if (p.n < 3) return 0.0;
    double a = 0; for (int i=0, j=p.n-1; i<p.n; j=i++) a += p.x[j]*p.y[i] - p.x[i]*p.y[j];
    return 0.5*fabs(a);
}
struct CorrDef { double c, s; int type, param_mode, d0, d1; };
struct HP { double nx, ny, rhs_mid, rhs_max; int i0, i1; double g0, g1, dr; };
static inline HP make_hp(double nx, double ny, double base, int i0, double g0, int i1, double g1, const double* mid, const double* rad) {
    HP h{nx, ny, 0, 0, i0, i1, g0, g1, 0};
    h.rhs_mid = base + (i0>=0?g0*mid[i0]:0.0) + (i1>=0?g1*mid[i1]:0.0);
    h.dr = (i0>=0?fabs(g0)*rad[i0]:0.0) + (i1>=0?fabs(g1)*rad[i1]:0.0);
    h.rhs_max = h.rhs_mid + h.dr;
    return h;
}
static inline Poly get_outer_fat(const CorrDef* C, int K, const double* mid, const double* rad) {
    Poly p = make_strip();
    for (int k = 0; k < K; ++k) {
        double c = C[k].c, s = C[k].s; HP h1, h2;
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) { h1=make_hp(c,-s,0,C[k].d0,-s,-1,0,mid,rad); h2=make_hp(-s,-c,0,C[k].d0,-c,-1,0,mid,rad); }
            else if (C[k].param_mode == 1) { h1=make_hp(c,-s,0,C[k].d0,c,C[k].d1,-s,mid,rad); h2=make_hp(-s,-c,0,C[k].d0,-s,C[k].d1,-c,mid,rad); }
            else { h1=make_hp(c,-s,1,C[k].d0,1,-1,0,mid,rad); h2=make_hp(-s,-c,0,C[k].d1,-1,-1,0,mid,rad); }
        } else {
            if (C[k].param_mode == 1) { h1=make_hp(-c,s,0,C[k].d0,-c,C[k].d1,s,mid,rad); h2=make_hp(s,c,0,C[k].d0,s,C[k].d1,c,mid,rad); }
            else { h1=make_hp(-c,s,0,C[k].d0,-1,-1,0,mid,rad); h2=make_hp(s,c,0,C[k].d1,1,-1,0,mid,rad); }
        }
        p = clip_poly(p, h1.nx, h1.ny, h1.rhs_max); if (p.n < 3) return p;
        p = clip_poly(p, h2.nx, h2.ny, h2.rhs_max); if (p.n < 3) return p;
    }
    return p;
}
struct Quad { double a1, b1, c1, a2, b2, c2; };
struct SurvBounds {
    bool active = false; double c, s;
    double umin = 1e100, umax = -1e100, wmin = 1e100, wmax = -1e100;
};
static double area_minus_quads(const Poly& p, const Quad* qs, int K, int idx, SurvBounds* sb = nullptr) {
    if (p.n < 3) return 0.0;
    if (idx == K) {
        double a = poly_area(p);
        if (sb && sb->active && a > 1e-13) {
            for (int i = 0; i < p.n; ++i) {
                double u = sb->c*p.x[i] - sb->s*p.y[i], w = sb->s*p.x[i] + sb->c*p.y[i];
                if (u < sb->umin) sb->umin = u; if (u > sb->umax) sb->umax = u;
                if (w < sb->wmin) sb->wmin = w; if (w > sb->wmax) sb->wmax = w;
            }
        }
        return a;
    }
    const Quad& q = qs[idx]; bool n1=false, n2=false;
    for (int i = 0; i < p.n; ++i) {
        if (q.a1*p.x[i]+q.b1*p.y[i]-q.c1 < -1e-12) n1 = true;
        if (q.a2*p.x[i]+q.b2*p.y[i]-q.c2 < -1e-12) n2 = true;
    }
    if (!n1 || !n2) return area_minus_quads(p, qs, K, idx+1, sb);
    Poly p1 = clip_poly(p, -q.a1, -q.b1, -q.c1);
    Poly p2 = clip_poly(p, q.a1, q.b1, q.c1);
    if (p2.n >= 3) p2 = clip_poly(p2, -q.a2, -q.b2, -q.c2);
    return area_minus_quads(p1, qs, K, idx+1, sb) + area_minus_quads(p2, qs, K, idx+1, sb);
}
static double compute_U_fat(const CorrDef* C, int K, const double* mid, const double* rad, SurvBounds* sb = nullptr) {
    Poly pout = get_outer_fat(C, K, mid, rad);
    if (pout.n < 3) return 0.0;
    Quad qs[6];
    for (int k = 0; k < K; ++k) {
        double c = C[k].c, s = C[k].s, Amid, Ar, Bmid, Br;
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) { Amid=-s*mid[C[k].d0]-1; Ar=s*rad[C[k].d0]; Bmid=c*mid[C[k].d0]; Br=c*rad[C[k].d0]; }
            else if (C[k].param_mode == 1) { Amid=c*mid[C[k].d0]-s*mid[C[k].d1]-1; Ar=c*rad[C[k].d0]+s*rad[C[k].d1]; Bmid=s*mid[C[k].d0]+c*mid[C[k].d1]; Br=s*rad[C[k].d0]+c*rad[C[k].d1]; }
            else { Amid=mid[C[k].d0]; Ar=rad[C[k].d0]; Bmid=mid[C[k].d1]; Br=rad[C[k].d1]; }
            qs[k] = {c, -s, Amid-Ar, -s, -c, -(Bmid+Br+1)};
        } else {
            if (C[k].param_mode == 1) { Amid=c*mid[C[k].d0]-s*mid[C[k].d1]; Ar=c*rad[C[k].d0]+s*rad[C[k].d1]; Bmid=s*mid[C[k].d0]+c*mid[C[k].d1]; Br=s*rad[C[k].d0]+c*rad[C[k].d1]; }
            else { Amid=mid[C[k].d0]; Ar=rad[C[k].d0]; Bmid=mid[C[k].d1]; Br=rad[C[k].d1]; }
            qs[k] = {-c, s, -(Amid+Ar+1), s, c, Bmid-Br-1};
        }
    }
    return area_minus_quads(pout, qs, K, 0, sb);
}
struct TanCtx {
    HP arm_hp[6][2][3]; int K, D; const double* rad; int chosen[6];
    double sum_fat_only; double ca[64], cf[64], cg[64][12]; int nc;
    void rec(int k, const Poly& pf, const Poly& pm) {
        if (pf.n < 3) return;
        if (k == K) {
            double fat = poly_area(pf); if (fat < 1e-13) return;
            double a0 = poly_area(pm); if (a0 < 1e-12) { sum_fat_only += fat; return; }
            double gam[12] = {}; int n = pm.n;
            for (int e = 0; e < n; ++e) {
                int f = (e+1==n?0:e+1);
                double ax=pm.x[e], ay=pm.y[e], bx=pm.x[f], by=pm.y[f], dx=bx-ax, dy=by-ay, len=hypot(dx,dy);
                if (len < 1e-13) continue;
                if ((fabs(ay)<1e-9 && fabs(by)<1e-9) || (fabs(ay-1)<1e-9 && fabs(by-1)<1e-9)) continue;
                double best_dr = 1e100; const HP* best_h = nullptr;
                for (int j = 0; j < K; ++j) {
                    int b = chosen[j];
                    for (int t = 0; t < 3; ++t) {
                        const HP& h = arm_hp[j][b][t];
                        if (fabs(h.nx*ax+h.ny*ay-h.rhs_mid)<1e-8 && fabs(h.nx*bx+h.ny*by-h.rhs_mid)<1e-8 && h.nx*dy-h.ny*dx>0) {
                            if (h.dr < best_dr) { best_dr = h.dr; best_h = &h; }
                        }
                    }
                }
                if (best_h) {
                    if (best_h->i0 >= 0) gam[best_h->i0] += len * best_h->g0;
                    if (best_h->i1 >= 0) gam[best_h->i1] += len * best_h->g1;
                }
            }
            double m = 0; for (int d = 0; d < D; ++d) m += fabs(gam[d]) * rad[d];
            double quad = (m*m) / (4.0*a0);
            if (a0 + quad <= fat + m + 1e-9 && nc < 64) {
                ca[nc]=a0+quad; cf[nc]=fat; memcpy(cg[nc],gam,sizeof(double)*D); nc++;
            } else sum_fat_only += fat;
            return;
        }
        for (int b = 0; b < 2; ++b) {
            chosen[k] = b;
            Poly pf2 = pf;
            for (int t = 0; t < 3; ++t) { pf2 = clip_poly(pf2, arm_hp[k][b][t].nx, arm_hp[k][b][t].ny, arm_hp[k][b][t].rhs_max); if (pf2.n < 3) break; }
            if (pf2.n < 3) continue;
            Poly pm2 = pm;
            if (pm2.n >= 3) for (int t = 0; t < 3; ++t) { pm2 = clip_poly(pm2, arm_hp[k][b][t].nx, arm_hp[k][b][t].ny, arm_hp[k][b][t].rhs_mid); if (pm2.n < 3) break; }
            rec(k+1, pf2, pm2);
        }
    }
};
static double compute_U_tan(const CorrDef* C, int K, int D, const double* mid, const double* rad) {
    TanCtx ctx; ctx.K=K; ctx.D=D; ctx.rad=rad; ctx.sum_fat_only=0; ctx.nc=0;
    for (int k = 0; k < K; ++k) {
        double c = C[k].c, s = C[k].s;
        if (C[k].type == 0) {
            if (C[k].param_mode == 0) { int ih=C[k].d0;
                ctx.arm_hp[k][0][0]=make_hp(c,-s,-1,ih,-s,-1,0,mid,rad); ctx.arm_hp[k][0][1]=make_hp(-s,-c,0,ih,-c,-1,0,mid,rad); ctx.arm_hp[k][0][2]=make_hp(s,c,1,ih,c,-1,0,mid,rad);
                ctx.arm_hp[k][1][0]=make_hp(-c,s,1,ih,s,-1,0,mid,rad); ctx.arm_hp[k][1][1]=make_hp(c,-s,0,ih,-s,-1,0,mid,rad); ctx.arm_hp[k][1][2]=make_hp(-s,-c,0,ih,-c,-1,0,mid,rad);
            } else if (C[k].param_mode == 1) { int ix=C[k].d0, ih=C[k].d1;
                ctx.arm_hp[k][0][0]=make_hp(c,-s,-1,ix,c,ih,-s,mid,rad); ctx.arm_hp[k][0][1]=make_hp(-s,-c,0,ix,-s,ih,-c,mid,rad); ctx.arm_hp[k][0][2]=make_hp(s,c,1,ix,s,ih,c,mid,rad);
                ctx.arm_hp[k][1][0]=make_hp(-c,s,1,ix,-c,ih,s,mid,rad); ctx.arm_hp[k][1][1]=make_hp(c,-s,0,ix,c,ih,-s,mid,rad); ctx.arm_hp[k][1][2]=make_hp(-s,-c,0,ix,-s,ih,-c,mid,rad);
            } else { int iA=C[k].d0, iB=C[k].d1;
                ctx.arm_hp[k][0][0]=make_hp(c,-s,0,iA,1,-1,0,mid,rad); ctx.arm_hp[k][0][1]=make_hp(-s,-c,0,iB,-1,-1,0,mid,rad); ctx.arm_hp[k][0][2]=make_hp(s,c,1,iB,1,-1,0,mid,rad);
                ctx.arm_hp[k][1][0]=make_hp(-c,s,0,iA,-1,-1,0,mid,rad); ctx.arm_hp[k][1][1]=make_hp(c,-s,1,iA,1,-1,0,mid,rad); ctx.arm_hp[k][1][2]=make_hp(-s,-c,0,iB,-1,-1,0,mid,rad);
            }
        } else {
            if (C[k].param_mode == 1) { int ix=C[k].d0, ih=C[k].d1;
                ctx.arm_hp[k][0][0]=make_hp(-c,s,-1,ix,-c,ih,s,mid,rad); ctx.arm_hp[k][0][1]=make_hp(-s,-c,1,ix,-s,ih,-c,mid,rad); ctx.arm_hp[k][0][2]=make_hp(s,c,0,ix,s,ih,c,mid,rad);
                ctx.arm_hp[k][1][0]=make_hp(-c,s,0,ix,-c,ih,s,mid,rad); ctx.arm_hp[k][1][1]=make_hp(c,-s,1,ix,c,ih,-s,mid,rad); ctx.arm_hp[k][1][2]=make_hp(s,c,0,ix,s,ih,c,mid,rad);
            } else { int iA=C[k].d0, iB=C[k].d1;
                ctx.arm_hp[k][0][0]=make_hp(-c,s,-1,iA,-1,-1,0,mid,rad); ctx.arm_hp[k][0][1]=make_hp(-s,-c,1,iB,-1,-1,0,mid,rad); ctx.arm_hp[k][0][2]=make_hp(s,c,0,iB,1,-1,0,mid,rad);
                ctx.arm_hp[k][1][0]=make_hp(-c,s,0,iA,-1,-1,0,mid,rad); ctx.arm_hp[k][1][1]=make_hp(c,-s,1,iA,1,-1,0,mid,rad); ctx.arm_hp[k][1][2]=make_hp(s,c,0,iB,1,-1,0,mid,rad);
            }
        }
    }
    Poly base = make_strip(); ctx.rec(0, base, base);
    int nc = ctx.nc; if (nc == 0) return ctx.sum_fat_only;
    double best = 1e300;
    if (nc <= 10) {
        for (int S = 0; S < (1 << nc); ++S) {
            double t = 0, Gs[12] = {};
            for (int i = 0; i < nc; ++i) {
                if ((S >> i) & 1) { t += ctx.ca[i]; for (int d = 0; d < D; ++d) Gs[d] += ctx.cg[i][d]; }
                else t += ctx.cf[i];
            }
            for (int d = 0; d < D; ++d) t += fabs(Gs[d]) * rad[d];
            if (t < best) best = t;
        }
    } else {
        int in[64]; for (int i = 0; i < nc; ++i) in[i] = 1;
        double Gs[12] = {}, t0 = 0;
        for (int i = 0; i < nc; ++i) { t0 += ctx.ca[i]; for (int d = 0; d < D; ++d) Gs[d] += ctx.cg[i][d]; }
        auto el = [&](const double* G){ double s=0; for(int d=0;d<D;++d) s+=fabs(G[d])*rad[d]; return s; };
        best = t0 + el(Gs); bool imp = true;
        while (imp) {
            imp = false;
            for (int i = 0; i < nc; ++i) {
                double G2[12], dt = in[i]?(ctx.cf[i]-ctx.ca[i]):(ctx.ca[i]-ctx.cf[i]), sg = in[i]?-1.0:1.0;
                for (int d = 0; d < D; ++d) G2[d] = Gs[d] + sg*ctx.cg[i][d];
                double cand = t0 + dt + el(G2);
                if (cand < best - 1e-13) { in[i]^=1; t0+=dt; memcpy(Gs,G2,sizeof(double)*D); best=cand; imp=true; }
            }
        }
    }
    return ctx.sum_fat_only + best;
}
static inline double bound_box(const CorrDef* C, int K, int D, const double* lo, const double* hi, bool allow_tan = true) {
    double mid[12], rad[12], max_r = 0;
    for (int d = 0; d < D; ++d) { mid[d] = 0.5*(lo[d]+hi[d]); rad[d] = 0.5*(hi[d]-lo[d]); if (rad[d] > max_r) max_r = rad[d]; }
    double uf = compute_U_fat(C, K, mid, rad);
    if (uf < T_SEARCH || !allow_tan || (K >= 5 && max_r > 0.45)) return uf;
    double ut = compute_U_tan(C, K, D, mid, rad);
    return ut < uf ? ut : uf;
}
static int choose_dim(const CorrDef* C, int K, int D, const double* lo, const double* hi, const double* rng0, double b) {
    double mrw = 0; for (int d = 0; d < D; ++d) mrw = max(mrw, (hi[d]-lo[d])/rng0[d]);
    bool cand[12]; int bd = 0;
    for (int d = 0; d < D; ++d) { double r = (hi[d]-lo[d])/rng0[d]; cand[d] = (r >= mrw/4.0); if (r == mrw) bd = d; }
    bool use_tan_in_choose = (K <= 4 || mrw < 0.25);
    double bv = -1e18;
    for (int d = 0; d < D; ++d) {
        if (!cand[d]) continue;
        double l2[12], h2[12]; memcpy(l2,lo,sizeof(double)*D); memcpy(h2,hi,sizeof(double)*D);
        double m = 0.5*(lo[d]+hi[d]); l2[d] = h2[d] = m;
        double t = (b - bound_box(C, K, D, l2, h2, use_tan_in_choose)) + 1e-7*(hi[d]-lo[d])/rng0[d];
        if (t > bv) { bv = t; bd = d; }
    }
    for (int k = 1; k < K; ++k) {
        int d1 = 2*k-1, d2 = 2*k;
        if (!cand[d1] && !cand[d2]) continue;
        double l2[12], h2[12]; memcpy(l2,lo,sizeof(double)*D); memcpy(h2,hi,sizeof(double)*D);
        l2[d1]=h2[d1]=0.5*(lo[d1]+hi[d1]); l2[d2]=h2[d2]=0.5*(lo[d2]+hi[d2]);
        double t = b - bound_box(C, K, D, l2, h2, use_tan_in_choose);
        if (t > 2*bv + 1e-12) { bv = 0.5*t; bd = (!cand[d2] || (cand[d1] && (hi[d1]-lo[d1])/rng0[d1] >= (hi[d2]-lo[d2])/rng0[d2])) ? d1 : d2; }
    }
    return bd;
}

static inline void push_i16(vector<uint8_t>& buf, int16_t v) {
    buf.push_back((uint8_t)(v & 0xFF));
    buf.push_back((uint8_t)((v >> 8) & 0xFF));
}

struct Box { int K, D; double lo[12], hi[12], rng0[12]; };
struct Stats { long long leaves = 0, sym = 0, p2 = 0, p4 = 0, k_cnt[6] = {}, fails = 0; };

static void solve_rec(const CorrDef* C, const Box& b, int depth, vector<uint8_t>& buf, Stats& st) {
    // Strict symmetry prune: lo[0] + lo[2] > 1 strictly!
    if (b.lo[0] + b.lo[2] > 1.0 + 1e-9) {
        buf.push_back(0x0F);
        st.sym++;
        return;
    }
    double ub = bound_box(C, b.K, b.D, b.lo, b.hi, true);
    if (ub < T_SEARCH) {
        buf.push_back(0x00);
        st.leaves++;
        st.k_cnt[b.K]++;
        return;
    }
    if (depth >= 80) {
        st.fails++;
        buf.push_back(0xFF);
        return;
    }
    // Check promotion K=2 -> K=4 or K=4 -> K=5
    if (b.K == 2 || b.K == 4) {
        double mid[12], rad[12], zr[12] = {};
        for (int d = 0; d < b.D; ++d) { mid[d] = 0.5*(b.lo[d]+b.hi[d]); rad[d] = 0.5*(b.hi[d]-b.lo[d]); }
        double amid = compute_U_fat(C, b.K, mid, zr);
        double am_slack = (b.K == 2) ? 0.02 : 0.006;
        double thr = (b.K == 2) ? 0.30 : 0.03;
        if (amid >= T_EXACT - am_slack && (ub - amid) < thr) {
            Box bp = b;
            int nextK = (b.K == 2) ? 4 : 5;
            buf.push_back((b.K == 2) ? 0x10 : 0x11);
            if (b.K == 2) st.p2++; else st.p4++;
            for (int nk = b.K; nk < nextK; ++nk) {
                SurvBounds sb; sb.active = true; sb.c = C[nk].c; sb.s = C[nk].s;
                compute_U_fat(C, b.K, mid, rad, &sb);
                // Conservative exact dyadic rounding (grid 1/64) with 1e-4 safety pad!
                double raw_loA = sb.umin - 1.0 - 1e-4;
                double raw_hiA = sb.umax + 1e-4;
                double raw_loB = (C[nk].type == 0 ? (sb.wmin - 1.0) : sb.wmin) - 1e-4;
                double raw_hiB = (C[nk].type == 0 ? sb.wmax : (sb.wmax + 1.0)) + 1e-4;
                int16_t i_loA = (int16_t)floor(raw_loA * CLAMP_SCALE);
                int16_t i_hiA = (int16_t)ceil(raw_hiA * CLAMP_SCALE);
                int16_t i_loB = (int16_t)floor(raw_loB * CLAMP_SCALE);
                int16_t i_hiB = (int16_t)ceil(raw_hiB * CLAMP_SCALE);
                push_i16(buf, i_loA); push_i16(buf, i_hiA);
                push_i16(buf, i_loB); push_i16(buf, i_hiB);
                int dA = 2*nk-1, dB = 2*nk;
                bp.lo[dA] = (double)i_loA / CLAMP_SCALE; bp.hi[dA] = (double)i_hiA / CLAMP_SCALE;
                bp.lo[dB] = (double)i_loB / CLAMP_SCALE; bp.hi[dB] = (double)i_hiB / CLAMP_SCALE;
                bp.rng0[dA] = max(0.5, bp.hi[dA] - bp.lo[dA]);
                bp.rng0[dB] = max(0.5, bp.hi[dB] - bp.lo[dB]);
            }
            bp.K = nextK; bp.D = 2*nextK - 1;
            solve_rec(C, bp, depth + 1, buf, st);
            return;
        }
    }
    int bd = choose_dim(C, b.K, b.D, b.lo, b.hi, b.rng0, ub);
    buf.push_back((uint8_t)(bd + 1));
    double m = 0.5 * (b.lo[bd] + b.hi[bd]);
    Box b1 = b, b2 = b; b1.hi[bd] = m; b2.lo[bd] = m;
    solve_rec(C, b1, depth + 1, buf, st);
    solve_rec(C, b2, depth + 1, buf, st);
}

// Deterministic top-level binary tree down to depth TOP_D -> 2^TOP_D tasks!
static constexpr int TOP_D = 8;
struct TopNode { int dim; Box box; };
static vector<Box> leaf_tasks;
static vector<int> top_splits; // preorder of top tree: >=0 split dim, -1 task index

static void build_top(const Box& b, int d) {
    if (d == TOP_D) {
        top_splits.push_back(-1 - (int)leaf_tasks.size());
        leaf_tasks.push_back(b);
        return;
    }
    int bd = 0; double bw = -1;
    for (int i = 0; i < b.D; ++i) if (b.hi[i] - b.lo[i] > bw) { bw = b.hi[i] - b.lo[i]; bd = i; }
    top_splits.push_back(bd);
    double m = 0.5 * (b.lo[bd] + b.hi[bd]);
    Box b1 = b, b2 = b; b1.hi[bd] = m; b2.lo[bd] = m;
    build_top(b1, d + 1);
    build_top(b2, d + 1);
}

static void emit_stitched(FILE* fp, const vector<vector<uint8_t>>& bufs, int& pos) {
    int tag = top_splits[pos++];
    if (tag < 0) {
        int ti = -1 - tag;
        if (!bufs[ti].empty()) fwrite(bufs[ti].data(), 1, bufs[ti].size(), fp);
        return;
    }
    uint8_t b = (uint8_t)(tag + 1);
    fwrite(&b, 1, 1, fp);
    emit_stitched(fp, bufs, pos);
    emit_stitched(fp, bufs, pos);
}

int main(int argc, char** argv) {
    string out_path = (argc > 1 ? argv[1] : "cert/tree.bin");
    double t0 = omp_get_wtime();

    double c2 = 504.0/865.0, s2 = 703.0/865.0; // theta_+ = 54.36 deg, 1/cos = 865/504
    double c1 = 91.0/109.0,  s1 = 60.0/109.0;  // theta_1 = 33.40 deg
    double c3 = 21.0/29.0,   s3 = 20.0/29.0;   // theta_2 = 43.60 deg
    vector<CorrDef> C = {
        {c2,s2,0,0,0,-1}, {c2,s2,1,1,1,2},
        {c1,s1,0,2,3,4},  {c1,s1,1,2,5,6},
        {c3,s3,0,2,7,8},
    };

    // Exact clean rational root box: [-7/5, 1] x [-9/5, 5] x [0, 12/5]
    Box root; root.K = 2; root.D = 3;
    root.lo[0] = -7.0/5.0; root.hi[0] = 1.0;
    root.lo[1] = -9.0/5.0; root.hi[1] = 5.0;
    root.lo[2] = 0.0;      root.hi[2] = 12.0/5.0;
    for (int d = 0; d < 3; ++d) root.rng0[d] = root.hi[d] - root.lo[d];

    build_top(root, 0);
    int ntasks = (int)leaf_tasks.size();
    vector<vector<uint8_t>> bufs(ntasks);
    vector<Stats> stats(ntasks);

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ti = 0; ti < ntasks; ++ti) {
        bufs[ti].reserve(1 << 16);
        solve_rec(C.data(), leaf_tasks[ti], TOP_D, bufs[ti], stats[ti]);
    }

    Stats tot;
    size_t tot_bytes = top_splits.size() - ntasks;
    for (int ti = 0; ti < ntasks; ++ti) {
        tot.leaves += stats[ti].leaves;
        tot.sym    += stats[ti].sym;
        tot.p2     += stats[ti].p2;
        tot.p4     += stats[ti].p4;
        tot.fails  += stats[ti].fails;
        for (int k = 0; k < 6; ++k) tot.k_cnt[k] += stats[ti].k_cnt[k];
        tot_bytes += bufs[ti].size();
    }

    FILE* fp = fopen(out_path.c_str(), "wb");
    if (!fp) { perror("fopen"); return 1; }
    int pos = 0;
    emit_stitched(fp, bufs, pos);
    fclose(fp);

    cout << fixed << setprecision(3);
    cout << "GENERATED " << out_path << " | fails=" << tot.fails
         << " | leaves=" << tot.leaves << " (K2=" << tot.k_cnt[2] << ", K4=" << tot.k_cnt[4] << ", K5=" << tot.k_cnt[5] << ")"
         << " | sym=" << tot.sym << " | p2=" << tot.p2 << " | p4=" << tot.p4
         << " | bytes=" << tot_bytes << " | " << (omp_get_wtime()-t0) << "s\n";
    return tot.fails ? 2 : 0;
}
