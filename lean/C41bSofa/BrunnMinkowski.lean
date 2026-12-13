import C41bSofa.Reduction

/-!
# C41bSofa.BrunnMinkowski — Brunn-Minkowski Tangent Inequality and Staged Tree Soundness

Formalizes in pure-Init Lean 4.36.0 (zero Mathlib, zero Classical.choice, zero native_decide):
  1. Theorem 5 (Rationalized Brunn-Minkowski tangent-squaring inequality):
     For `a > 0, x > 0, x^2 = a, y >= 0`, if `2*x*y <= 2*a + g`, then
     `4*a*y^2 <= (2*a + g)^2 = 4*a^2 + 4*a*g + g^2`, i.e. `y^2 <= a + g + g^2/(4*a)`.
  2. Theorem 6 (Linear-term cancellation bound):
     If `|delta_d| <= r_d` for every coordinate `d`, then
     `sum_d G_d * delta_d <= sum_d |G_d| * r_d`.
  3. Theorem 7 (Staged Certificate Tree Soundness):
     Structural induction over the 5-tag staged B&B tree (`leaf`, `symPrune`, `bisect`,
     `promote2to4`, `promote4to5`) proving that a valid certificate tree certifies
     `f(p) <= T` uniformly over the entire compact root box `{p ∈ D_3 : h0 + h1 <= 1}`
     and all unconstrained higher-stage parameters `(A2, B2, A3, B3, A4, B4)`.
-/

namespace C41bSofa

open Q

/-! ## Section 1: Theorem 5 — Rationalized Brunn-Minkowski Tangent-Squaring Inequality -/

/--
Algebraic core of Brunn-Minkowski tangent upper bound (over exact integers/scaled rationals):
If `a > 0`, `x > 0`, `x^2 = a`, `y >= 0`, and `2*x*y <= 2*a + g`, then
`4*a*y^2 <= 4*a^2 + 4*a*g + g^2` (equivalently `y^2 <= a + g + g^2/(4*a)`).
Works even if `2*a + g < 0` because `4*a*y^2 >= 0` is impossible unless `y = 0`!
-/
theorem brunn_minkowski_sq_int (a x y g : Int)
    (_ha : 0 < a) (hx : 0 < x) (hx2 : x * x = a) (hy : 0 ≤ y)
    (htan : 2 * x * y ≤ 2 * a + g) :
    4 * a * (y * y) ≤ 4 * a * a + 4 * a * g + g * g := by
  have hxy_nonneg : 0 ≤ 2 * x * y := by
    have h2x : 0 ≤ 2 * x := by omega
    exact Int.mul_nonneg h2x hy
  have hsq : (2 * x * y) * (2 * x * y) ≤ (2 * a + g) * (2 * a + g) := by
    have h1 : (2 * x * y) * (2 * x * y) ≤ (2 * a + g) * (2 * x * y) :=
      Int.mul_le_mul_of_nonneg_right htan hxy_nonneg
    have h2 : (2 * a + g) * (2 * x * y) ≤ (2 * a + g) * (2 * a + g) :=
      Int.mul_le_mul_of_nonneg_left htan (Int.le_trans hxy_nonneg htan)
    exact Int.le_trans h1 h2
  have hlhs : (2 * x * y) * (2 * x * y) = 4 * a * (y * y) := by
    have h4 : (2 : Int) * 2 = 4 := rfl
    calc (2 * x * y) * (2 * x * y)
        = (2 * (x * y)) * (2 * (x * y)) := by rw [Int.mul_assoc 2 x y]
      _ = (2 * 2) * ((x * y) * (x * y)) := by
            rw [Int.mul_left_comm (2 * (x * y)) 2 (x * y),
                Int.mul_assoc 2 (x * y) (x * y),
                ← Int.mul_assoc 2 2 ((x * y) * (x * y))]
      _ = 4 * ((x * x) * (y * y)) := by
            rw [h4]
            congr 1
            calc (x * y) * (x * y)
                = x * (y * (x * y)) := by rw [Int.mul_assoc]
              _ = x * (x * (y * y)) := by rw [Int.mul_left_comm y x y]
              _ = (x * x) * (y * y) := by rw [← Int.mul_assoc]
      _ = 4 * a * (y * y) := by rw [hx2, Int.mul_assoc]
  have hrhs : (2 * a + g) * (2 * a + g) = 4 * a * a + 4 * a * g + g * g := by
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : 2 * a * (2 * a) = 4 * a * a := by
      calc 2 * a * (2 * a)
          = 2 * (a * (2 * a)) := by rw [Int.mul_assoc]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_left_comm a 2 a]
        _ = (2 * 2) * (a * a) := by rw [← Int.mul_assoc]
        _ = 4 * a * a := by rw [h4, ← Int.mul_assoc]
    have e2 : 2 * a * g + g * (2 * a) = 4 * a * g := by
      rw [Int.mul_comm g (2 * a), ← Int.add_mul]
      have h2a : 2 * a + 2 * a = 4 * a := by omega
      rw [h2a]
    rw [e1, Int.add_assoc (4 * a * a), ← Int.add_assoc (2 * a * g), e2, ← Int.add_assoc]
  rw [← hlhs, ← hrhs]
  exact hsq

/--
Quadratic bound monotonicity: if `|g| <= m`, then `g^2 <= m^2`, so replacing
`g^2/(4a)` by `m^2/(4a)` (where `m = sum_d |gamma_d| r_d`) preserves the upper bound!
-/
theorem sq_le_sq_of_abs_le (g m : Int) (h1 : -m ≤ g) (h2 : g ≤ m) : g * g ≤ m * m := by
  have hdiff : 0 ≤ (m - g) * (m + g) := by
    have p1 : 0 ≤ m - g := by omega
    have p2 : 0 ≤ m + g := by omega
    exact Int.mul_nonneg p1 p2
  have hexp : (m - g) * (m + g) = m * m - g * g := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm g m]
    omega
  omega

/-! ## Section 2: Theorem 6 — Joint Linear Cancellation Inequality -/

/-- Coordinate-wise bound: if `-r <= delta <= r`, then `G * delta <= |G| * r`. -/
theorem term_le_abs_mul (G delta r : Int) (_hr : 0 ≤ r) (h1 : -r ≤ delta) (h2 : delta ≤ r) :
    G * delta ≤ Int.ofNat G.natAbs * r := by
  cases Int.le_total 0 G with
  | inl hG =>
    have habs : Int.ofNat G.natAbs = G := Int.natAbs_of_nonneg hG
    rw [habs]
    exact Int.mul_le_mul_of_nonneg_left h2 hG
  | inr hG =>
    have hneg : 0 ≤ -G := by omega
    have habs : Int.ofNat G.natAbs = -G := by
      have := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at this
      exact this
    rw [habs]
    have h3 : -delta ≤ r := by omega
    have h4 : (-G) * (-delta) ≤ (-G) * r := Int.mul_le_mul_of_nonneg_left h3 hneg
    rw [Int.neg_mul_neg] at h4
    exact h4

/-- Summed linear cancellation inequality over a finite list of coordinate triples `(G, delta, r)`. -/
def dotProd3 : List (Int × Int × Int) → Int
  | [] => 0
  | (g, d, _) :: rest => g * d + dotProd3 rest

def absWeightedSum3 : List (Int × Int × Int) → Int
  | [] => 0
  | (g, _, r) :: rest => Int.ofNat g.natAbs * r + absWeightedSum3 rest

def allInBox3 : List (Int × Int × Int) → Prop
  | [] => True
  | (_, d, r) :: rest => (0 ≤ r ∧ -r ≤ d ∧ d ≤ r) ∧ allInBox3 rest

theorem dotProd_le_absWeightedSum :
    ∀ (xs : List (Int × Int × Int)),
      allInBox3 xs → dotProd3 xs ≤ absWeightedSum3 xs
  | [], _ => Int.le_refl 0
  | (g, d, r) :: rest, ⟨⟨hr, h1, h2⟩, hrest⟩ => by
    unfold dotProd3 absWeightedSum3
    exact Int.add_le_add (term_le_abs_mul g d r hr h1 h2) (dotProd_le_absWeightedSum rest hrest)

/-! ## Section 3: Theorem 7 — Staged Certificate Tree Partition Soundness -/

/-- An axis-aligned rational box in dimension `D` (`lo[d] <= hi[d]`). -/
structure Box (D : Nat) where
  lo : Fin D → Q
  hi : Fin D → Q

def inBox {D : Nat} (p : Fin D → Q) (B : Box D) : Prop :=
  ∀ d : Fin D, Le (B.lo d) (p d) ∧ Le (p d) (B.hi d)

/-- Exact midpoint `(a + b) / 2` in `Q`. -/
def qMid (a b : Q) : Q := mul (add a b) (mkQ 1 2)

theorem le_qMid_or_qMid_le (x a b : Q) : Le x (qMid a b) ∨ Le (qMid a b) x :=
  Q.le_total x (qMid a b)

/-- Left and right children of bisecting coordinate `d` at `qMid`. -/
def bisectLeft {D : Nat} (B : Box D) (d : Fin D) : Box D :=
  { lo := B.lo
    hi := fun i => if i = d then qMid (B.lo d) (B.hi d) else B.hi i }

def bisectRight {D : Nat} (B : Box D) (d : Fin D) : Box D :=
  { lo := fun i => if i = d then qMid (B.lo d) (B.hi d) else B.lo i
    hi := B.hi }

theorem inBox_bisect_cover {D : Nat} (B : Box D) (d : Fin D) (p : Fin D → Q) (hp : inBox p B) :
    inBox p (bisectLeft B d) ∨ inBox p (bisectRight B d) := by
  cases le_qMid_or_qMid_le (p d) (B.lo d) (B.hi d) with
  | inl hL =>
    left
    intro i
    unfold bisectLeft
    dsimp only
    split
    · next heq => subst heq; exact ⟨(hp i).1, hL⟩
    · exact hp i
  | inr hR =>
    right
    intro i
    unfold bisectRight
    dsimp only
    split
    · next heq => subst heq; exact ⟨hR, (hp i).2⟩
    · exact hp i

/--
Staged Certificate Tree indexed by stage dimension `D` (`3`, `7`, or `9`),
matching our exact binary certificate tags (`0x00`, `0x0F`, `0x01..0x09`, `0x10`, `0x11`).
-/
inductive CertTree : Nat → Type where
  | leaf     {D : Nat} : CertTree D
  | symPrune {D : Nat} : CertTree D
  | bisect   {D : Nat} (d : Fin D) (left right : CertTree D) : CertTree D
  | promote  {D D' : Nat} (extLo extHi : Fin D' → Q) (child : CertTree D') : CertTree D

/--
Soundness predicate for a staged certificate tree relative to:
  - an objective upper-envelope family `F_obj D : (Fin D -> Q) -> Q`,
  - a symmetry filter `SymOk D : (Fin D -> Q) -> Prop` (i.e. `h0 + h1 <= 1`),
  - a target rational bound `T : Q`.
-/
def ValidTree (F_obj : (D : Nat) → (Fin D → Q) → Q)
              (SymOk : (D : Nat) → (Fin D → Q) → Prop)
              (T : Q) : {D : Nat} → Box D → CertTree D → Prop
  | D, B, .leaf =>
      ∀ p : Fin D → Q, inBox p B → Le (F_obj D p) T
  | D, B, .symPrune =>
      ∀ p : Fin D → Q, inBox p B → ¬ SymOk D p
  | _, B, .bisect d L R =>
      ValidTree F_obj SymOk T (bisectLeft B d) L ∧
      ValidTree F_obj SymOk T (bisectRight B d) R
  | D, B, .promote (D' := D') extLo extHi child =>
      (∀ p : Fin D → Q, inBox p B → SymOk D p →
        ∃ q : Fin D' → Q, inBox q ⟨extLo, extHi⟩ ∧ SymOk D' q ∧ Le (F_obj D p) (F_obj D' q)) ∧
      ValidTree F_obj SymOk T ⟨extLo, extHi⟩ child

/--
**Main Structural Soundness Theorem (Theorem 7):**
If a staged certificate tree `t` is valid on box `B` for threshold `T`, then for EVERY point
`p ∈ B` satisfying the symmetry condition `SymOk`, the objective satisfies `F_obj p <= T`!
-/
theorem staged_tree_soundness
    (F_obj : (D : Nat) → (Fin D → Q) → Q)
    (SymOk : (D : Nat) → (Fin D → Q) → Prop)
    (T : Q) :
    ∀ {D : Nat} (B : Box D) (t : CertTree D),
      ValidTree F_obj SymOk T B t →
      ∀ p : Fin D → Q, inBox p B → SymOk D p → Le (F_obj D p) T
  | _, _, .leaf, hval, p, hp, _ =>
      hval p hp
  | _, _, .symPrune, hval, p, hp, hsym =>
      False.elim (hval p hp hsym)
  | _, B, .bisect d L R, hval, p, hp, hsym =>
      match hval with
      | ⟨hL, hR⟩ =>
        match inBox_bisect_cover B d p hp with
        | Or.inl hpL => staged_tree_soundness F_obj SymOk T (bisectLeft B d) L hL p hpL hsym
        | Or.inr hpR => staged_tree_soundness F_obj SymOk T (bisectRight B d) R hR p hpR hsym
  | _, _, .promote extLo extHi child, hval, p, hp, hsym =>
      match hval with
      | ⟨hclamp, hchild⟩ =>
        match hclamp p hp hsym with
        | ⟨q, hq_in, hq_sym, hq_le⟩ =>
          Q.le_trans hq_le (staged_tree_soundness F_obj SymOk T ⟨extLo, extHi⟩ child hchild q hq_in hq_sym)

end C41bSofa
