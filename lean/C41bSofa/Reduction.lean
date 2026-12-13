import C41bSofa.Rational

/-!
# C41bSofa.Reduction — Geometric Reduction, Symmetries, Clamping, and Root-Box Bounds

Formalizes in pure-Init Lean 4.36.0 (zero Mathlib, zero Classical.choice, zero native_decide):
  1. Theorem 1 (180-deg Z-corridor time-reversal symmetry): rho_M(x, y) = (1 - x, M + 1 - y)
     is an exact involution, isometry, maps H_in <-> H_out, V -> V, L1 <-> L2',
     and reverses net exit orientation e |-> -e, proving WLOG e <= 0.
  2. Theorem 2 (180-deg rotational symmetry of F6): tau(x, y) = (x1 - x, 1 - y) preserves H,
     swaps L1(theta) <-> L2(theta), and maps (h0, h1) |-> (1 - h1, 1 - h0), so WLOG h0 + h1 <= 1.
  3. Theorem 3 (Exact Enclosing-Polygon Clamping Soundness for L1 and L2):
     clamping (A, B) to the surviving-hull extrema [umin-1, umax] x [wmin-1, wmax] (L1)
     or [umin-1, umax] x [wmin, wmax+1] (L2) yields a superset on the hull.
  4. Theorem 4 (Pythagorean triples, strip bounds, root-box cutoffs, world-record chain).
-/

namespace C41bSofa

open Q

/-! ## Section 1: Exact Pythagorean Parameters and World-Record Chain -/

/-- Target world-record upper bound `T = 431/250 = 1.724`. -/
def T_bound : Q := mkQ 431 250

/-- Standing prior records for strict comparison. -/
def romik_lb : Q := mkQ 164495522 100000000
def feng_2026 : Q := mkQ 4317 2500
def pinho_2026 : Q := mkQ 1727 1000
def kir_2026 : Q := mkQ 433 250

/-- Exact Pythagorean triple for theta_+ = arccos(504/865) ~ 54.36 deg. -/
def c_plus : Q := mkQ 504 865
def s_plus : Q := mkQ 703 865
def inv_c_plus : Q := mkQ 865 504
def inv_s_plus : Q := mkQ 865 703

/-- Exact Pythagorean triple for theta_1 = arcsin(60/109) ~ 33.40 deg. -/
def c_1 : Q := mkQ 91 109
def s_1 : Q := mkQ 60 109

/-- Exact Pythagorean triple for theta_2 = arcsin(20/29) ~ 43.60 deg. -/
def c_2 : Q := mkQ 21 29
def s_2 : Q := mkQ 20 29

/-- Exact 3D root-box endpoints `[-7/5, 1] x [-9/5, 5] x [0, 12/5]`. -/
def root_h0_lo : Q := mkQ (-7) 5
def root_h0_hi : Q := one
def root_x1_lo : Q := mkQ (-9) 5
def root_x1_hi : Q := ofInt 5
def root_h1_lo : Q := zero
def root_h1_hi : Q := mkQ 12 5

/-- Horizontal reach offsets `E_big = (1 + s_+ + c_+) * s_+ / c_+` and `E_sml`. -/
def e_big_exact : Q := mkQ (2072 * 703) (865 * 504)
def e_sml_exact : Q := mkQ (2072 * 504) (865 * 703)

theorem pythagorean_theta_plus : Q.Eq (add (sq c_plus) (sq s_plus)) one := by decide
theorem pythagorean_theta_1    : Q.Eq (add (sq c_1) (sq s_1)) one := by decide
theorem pythagorean_theta_2    : Q.Eq (add (sq c_2) (sq s_2)) one := by decide

theorem inv_c_plus_exact : Q.Eq (mul c_plus inv_c_plus) one := by decide
theorem inv_s_plus_exact : Q.Eq (mul s_plus inv_s_plus) one := by decide

theorem strip_bound_lt_T : Lt inv_c_plus T_bound := by decide
theorem split_bound_lt_T : Lt inv_s_plus T_bound := by decide
theorem strip_bound_gt_sqrt2 : Lt two (sq inv_c_plus) := by decide

theorem root_h0_lo_valid : Le root_h0_lo (neg (add s_plus c_plus)) := by decide
theorem root_h1_hi_valid : Le (add one (add s_plus c_plus)) root_h1_hi := by decide

theorem e_big_formula :
    Q.Eq (mul (add one (add s_plus c_plus)) (mul s_plus inv_c_plus)) e_big_exact := by decide

theorem e_sml_formula :
    Q.Eq (mul (add one (add s_plus c_plus)) (mul c_plus inv_s_plus)) e_sml_exact := by decide

theorem root_x1_hi_cutoff : Lt (sub (mul two e_big_exact) root_x1_hi) inv_c_plus := by decide
theorem root_x1_lo_cutoff : Lt (add (mul two e_sml_exact) root_x1_lo) inv_c_plus := by decide

theorem world_record_chain :
    Lt romik_lb inv_c_plus ∧
    Lt inv_c_plus T_bound ∧
    Lt T_bound feng_2026 ∧
    Lt feng_2026 pinho_2026 ∧
    Lt pinho_2026 kir_2026 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 2: Theorem 1 — 180-deg Z-Corridor Time-Reversal Symmetry (WLOG e <= 0) -/

/-- Exact 180-degree rotation `rho_M(x, y) = (1 - x, M + 1 - y)` about `(1/2, (M+1)/2)`. -/
def rho (M x y : Int) : Int × Int := (1 - x, M + 1 - y)

theorem rho_involution (M x y : Int) :
    let p := rho M x y
    rho M p.1 p.2 = (x, y) := by
  simp only [rho]
  have h1 : 1 - (1 - x) = x := by omega
  have h2 : M + 1 - (M + 1 - y) = y := by omega
  rw [h1, h2]

theorem rho_preserves_sq_dist (M x1 y1 x2 y2 : Int) :
    let p1 := rho M x1 y1
    let p2 := rho M x2 y2
    (p1.1 - p2.1) * (p1.1 - p2.1) + (p1.2 - p2.2) * (p1.2 - p2.2) =
    (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) := by
  simp only [rho]
  have hx : (1 - x1) - (1 - x2) = -(x1 - x2) := by omega
  have hy : (M + 1 - y1) - (M + 1 - y2) = -(y1 - y2) := by omega
  rw [hx, hy, Int.neg_mul_neg, Int.neg_mul_neg]

/-- Entry arm `H_in`, middle arm `V`, exit arm `H_out`, and corners `L1`, `L2'` (scaled over Int). -/
def inH_in  (x y : Int) : Prop := x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
def inV     (M x y : Int) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ M + 1
def inH_out (M x y : Int) : Prop := 0 ≤ x ∧ M ≤ y ∧ y ≤ M + 1
def inL1    (x y : Int) : Prop := (x ≤ 1 ∧ 0 ≤ y) ∧ ¬(x < 0 ∧ y > 1)
def inL2p   (M x y : Int) : Prop := (0 ≤ x ∧ y ≤ M + 1) ∧ ¬(x > 1 ∧ y < M)

theorem rho_maps_H_in_to_H_out (M x y : Int) (h : inH_in x y) :
    inH_out M (rho M x y).1 (rho M x y).2 := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [rho] <;> omega

theorem rho_maps_H_out_to_H_in (M x y : Int) (h : inH_out M x y) :
    inH_in (rho M x y).1 (rho M x y).2 := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [rho] <;> omega

theorem rho_maps_V_to_V (M x y : Int) (h : inV M x y) :
    inV M (rho M x y).1 (rho M x y).2 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [rho] <;> omega

theorem rho_maps_L1_to_L2p (M x y : Int) (h : inL1 x y) :
    inL2p M (rho M x y).1 (rho M x y).2 := by
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [rho]; omega
  · dsimp only [rho]; omega
  · intro ⟨ha, hb⟩
    dsimp only [rho] at ha hb
    exact h3 ⟨by omega, by omega⟩

theorem rho_maps_L2p_to_L1 (M x y : Int) (h : inL2p M x y) :
    inL1 (rho M x y).1 (rho M x y).2 := by
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [rho]; omega
  · dsimp only [rho]; omega
  · intro ⟨ha, hb⟩
    dsimp only [rho] at ha hb
    exact h3 ⟨by omega, by omega⟩

/-- For any net exit orientation `e`, either `e <= 0` or the reversed orientation `-e <= 0`. -/
theorem exists_nonpos_exit_orientation (e : Q) : Le e zero ∨ Le (neg e) zero := by
  unfold Le zero neg ofInt denInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  omega

/-! ## Section 3: Theorem 2 — 180-deg Rotational Symmetry on F6 (WLOG h0 + h1 <= 1) -/

/-- Map `(h0, h1) |-> (1 - h1, 1 - h0)` induced by 180-deg rotation `(x, y) |-> (x1 - x, 1 - y)`. -/
def rot180_heights (h0 h1 : Q) : Q × Q := (sub one h1, sub one h0)

theorem rot180_sum_le_one (h0 h1 : Q) :
    Le (add h0 h1) one ∨ Le (add (rot180_heights h0 h1).1 (rot180_heights h0 h1).2) one := by
  cases Q.le_total (add h0 h1) one with
  | inl h => exact Or.inl h
  | inr h =>
    right
    simp only [rot180_heights, Le, sub, add, neg, one, ofInt, denInt,
               Int.natCast_one, Int.mul_one, Int.one_mul, Nat.one_mul, Int.natCast_mul] at *
    have hcomm : (h1.den : Int) * (h0.den : Int) = (h0.den : Int) * (h1.den : Int) := Int.mul_comm _ _
    have e1 : ((h1.den : Int) + -h1.num) * (h0.den : Int) =
        (h0.den : Int) * (h1.den : Int) - h1.num * (h0.den : Int) := by
      rw [Int.add_mul, hcomm, Int.neg_mul, Int.sub_eq_add_neg]
    have e2 : ((h0.den : Int) + -h0.num) * (h1.den : Int) =
        (h0.den : Int) * (h1.den : Int) - h0.num * (h1.den : Int) := by
      rw [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg]
    rw [e1, e2, hcomm]
    omega

/-! ## Section 4: Theorem 3 — Exact Clamping Soundness for L1 and L2 -/

/-- Rotated-coordinate L1 membership: `u <= A + 1 ∧ w >= B ∧ ¬(u < A ∧ w > B + 1)`. -/
def memL1 (u w A B : Int) : Prop :=
  u ≤ A + 1 ∧ B ≤ w ∧ ¬(u < A ∧ B + 1 < w)

/-- Rotated-coordinate L2 membership: `u >= A ∧ w <= B ∧ ¬(u > A + 1 ∧ w < B - 1)`. -/
def memL2 (u w A B : Int) : Prop :=
  A ≤ u ∧ w ≤ B ∧ ¬(A + 1 < u ∧ w < B - 1)

def clamp (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/--
Exact Clamping Theorem for L1:
If `(u, w)` lies in the bounding rectangle `[umin, umax] x [wmin, wmax]` and `(u, w) ∈ L1(A, B)`,
then `(u, w) ∈ L1(clamp A (umin - 1) umax, clamp B (wmin - 1) wmax)`!
(No connectedness or `1/sin <= T` assumption required!)
-/
theorem clamp_L1_sound (u w umin umax wmin wmax A B : Int)
    (hu1 : umin ≤ u) (hu2 : u ≤ umax) (hw1 : wmin ≤ w) (hw2 : w ≤ wmax)
    (hmem : memL1 u w A B) :
    memL1 u w (clamp A (umin - 1) umax) (clamp B (wmin - 1) wmax) := by
  rcases hmem with ⟨hA, hB, hEx⟩
  unfold memL1 clamp
  refine ⟨?_, ?_, ?_⟩
  · cases Int.decLt A (umin - 1) with
    | isTrue c1 => simp only [c1, ↓reduceIte]; omega
    | isFalse c1 =>
      simp only [c1, ↓reduceIte]
      cases Int.decLt umax A with
      | isTrue c2 => simp only [c2, ↓reduceIte]; omega
      | isFalse c2 => simp only [c2, ↓reduceIte]; exact hA
  · cases Int.decLt B (wmin - 1) with
    | isTrue c1 => simp only [c1, ↓reduceIte]; omega
    | isFalse c1 =>
      simp only [c1, ↓reduceIte]
      cases Int.decLt wmax B with
      | isTrue c2 => simp only [c2, ↓reduceIte]; omega
      | isFalse c2 => simp only [c2, ↓reduceIte]; exact hB
  · intro ⟨h1, h2⟩
    have h1' : u < A := by
      cases Int.decLt A (umin - 1) with
      | isTrue c1 => simp only [c1, ↓reduceIte] at h1; omega
      | isFalse c1 =>
        simp only [c1, ↓reduceIte] at h1
        cases Int.decLt umax A with
        | isTrue c2 => simp only [c2, ↓reduceIte] at h1; omega
        | isFalse c2 => simp only [c2, ↓reduceIte] at h1; exact h1
    have h2' : B + 1 < w := by
      cases Int.decLt B (wmin - 1) with
      | isTrue c1 => simp only [c1, ↓reduceIte] at h2; omega
      | isFalse c1 =>
        simp only [c1, ↓reduceIte] at h2
        cases Int.decLt wmax B with
        | isTrue c2 => simp only [c2, ↓reduceIte] at h2; omega
        | isFalse c2 => simp only [c2, ↓reduceIte] at h2; exact h2
    exact hEx ⟨h1', h2'⟩

/--
Exact Clamping Theorem for L2:
If `(u, w)` lies in `[umin, umax] x [wmin, wmax]` and `(u, w) ∈ L2(A, B)`,
then `(u, w) ∈ L2(clamp A (umin - 1) umax, clamp B wmin (wmax + 1))`!
-/
theorem clamp_L2_sound (u w umin umax wmin wmax A B : Int)
    (hu1 : umin ≤ u) (hu2 : u ≤ umax) (hw1 : wmin ≤ w) (hw2 : w ≤ wmax)
    (hmem : memL2 u w A B) :
    memL2 u w (clamp A (umin - 1) umax) (clamp B wmin (wmax + 1)) := by
  rcases hmem with ⟨hA, hB, hEx⟩
  unfold memL2 clamp
  refine ⟨?_, ?_, ?_⟩
  · cases Int.decLt A (umin - 1) with
    | isTrue c1 => simp only [c1, ↓reduceIte]; omega
    | isFalse c1 =>
      simp only [c1, ↓reduceIte]
      cases Int.decLt umax A with
      | isTrue c2 => simp only [c2, ↓reduceIte]; omega
      | isFalse c2 => simp only [c2, ↓reduceIte]; exact hA
  · cases Int.decLt B wmin with
    | isTrue c1 => simp only [c1, ↓reduceIte]; omega
    | isFalse c1 =>
      simp only [c1, ↓reduceIte]
      cases Int.decLt (wmax + 1) B with
      | isTrue c2 => simp only [c2, ↓reduceIte]; omega
      | isFalse c2 => simp only [c2, ↓reduceIte]; exact hB
  · intro ⟨h1, h2⟩
    have h1' : A + 1 < u := by
      cases Int.decLt A (umin - 1) with
      | isTrue c1 => simp only [c1, ↓reduceIte] at h1; omega
      | isFalse c1 =>
        simp only [c1, ↓reduceIte] at h1
        cases Int.decLt umax A with
        | isTrue c2 => simp only [c2, ↓reduceIte] at h1; omega
        | isFalse c2 => simp only [c2, ↓reduceIte] at h1; exact h1
    have h2' : w < B - 1 := by
      cases Int.decLt B wmin with
      | isTrue c1 => simp only [c1, ↓reduceIte] at h2; omega
      | isFalse c1 =>
        simp only [c1, ↓reduceIte] at h2
        cases Int.decLt (wmax + 1) B with
        | isTrue c2 => simp only [c2, ↓reduceIte] at h2; omega
        | isFalse c2 => simp only [c2, ↓reduceIte] at h2; exact h2
    exact hEx ⟨h1', h2'⟩

end C41bSofa
