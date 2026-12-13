/-!
# C41bSofa.Rational — Constructive Pure-Init Exact Rational Arithmetic

Zero Mathlib, zero Classical.choice, zero native_decide, zero sorryAx.
All ordering and field identities over Q are proved constructively from `Init`.
-/

namespace C41bSofa

/-- Exact rational number `num / den` with positive denominator `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def zero : Q := ofInt 0
def one : Q := ofInt 1
def two : Q := ofInt 2

def denInt (q : Q) : Int := (q.den : Int)

theorem denInt_pos (q : Q) : (0 : Int) < q.denInt :=
  Int.natCast_pos.mpr q.den_pos

theorem denInt_ne_zero (q : Q) : q.denInt ≠ 0 :=
  Int.ne_of_gt (denInt_pos q)

/-- Exact rational equality `a/b = c/d` iff `a*d = c*b`. -/
def Eq (p q : Q) : Prop := p.num * q.denInt = q.num * p.denInt

/-- Exact rational order `a/b <= c/d` iff `a*d <= c*b`. -/
def Le (p q : Q) : Prop := p.num * q.denInt ≤ q.num * p.denInt

/-- Exact rational strict order `a/b < c/d` iff `a*d < c*b`. -/
def Lt (p q : Q) : Prop := p.num * q.denInt < q.num * p.denInt

instance : DecidableRel Eq := fun p q => inferInstanceAs (Decidable (p.num * q.denInt = q.num * p.denInt))
instance : DecidableRel Le := fun p q => inferInstanceAs (Decidable (p.num * q.denInt ≤ q.num * p.denInt))
instance : DecidableRel Lt := fun p q => inferInstanceAs (Decidable (p.num * q.denInt < q.num * p.denInt))

def neg (p : Q) : Q := ⟨-p.num, p.den, p.den_pos⟩

def add (p q : Q) : Q :=
  ⟨p.num * q.denInt + q.num * p.denInt, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sub (p q : Q) : Q := add p (neg q)

def mul (p q : Q) : Q :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sq (p : Q) : Q := mul p p

def abs (p : Q) : Q := ⟨(p.num.natAbs : Int), p.den, p.den_pos⟩

theorem eq_refl (p : Q) : Eq p p := rfl

theorem eq_symm {p q : Q} (h : Eq p q) : Eq q p := h.symm

theorem le_refl (p : Q) : Le p p := Int.le_refl _

theorem le_of_lt {p q : Q} (h : Lt p q) : Le p q := Int.le_of_lt h

theorem mul_pos_cancel_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  (Int.mul_le_mul_right hc).mp h

theorem mul_pos_cancel_right_eq {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b :=
  Int.le_antisymm (mul_pos_cancel_right hc (Int.le_of_eq h))
                  (mul_pos_cancel_right hc (Int.le_of_eq h.symm))

theorem eq_trans {p q r : Q} (h1 : Eq p q) (h2 : Eq q r) : Eq p r := by
  unfold Eq at *
  have hq : 0 < q.denInt := denInt_pos q
  have h : (p.num * r.denInt) * q.denInt = (r.num * p.denInt) * q.denInt := by
    calc (p.num * r.denInt) * q.denInt
        = (p.num * q.denInt) * r.denInt := by rw [Int.mul_right_comm]
      _ = (q.num * p.denInt) * r.denInt := by rw [h1]
      _ = (q.num * r.denInt) * p.denInt := by rw [Int.mul_right_comm]
      _ = (r.num * q.denInt) * p.denInt := by rw [h2]
      _ = (r.num * p.denInt) * q.denInt := by rw [Int.mul_right_comm]
  exact mul_pos_cancel_right_eq hq h

theorem le_trans {p q r : Q} (h1 : Le p q) (h2 : Le q r) : Le p r := by
  unfold Le at *
  have hp : 0 < p.denInt := denInt_pos p
  have hq : 0 < q.denInt := denInt_pos q
  have hr : 0 < r.denInt := denInt_pos r
  have m1 : (p.num * q.denInt) * r.denInt ≤ (q.num * p.denInt) * r.denInt :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hr)
  have m2 : (q.num * r.denInt) * p.denInt ≤ (r.num * q.denInt) * p.denInt :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hp)
  have m2' : (q.num * p.denInt) * r.denInt ≤ (r.num * p.denInt) * q.denInt := by
    rw [Int.mul_right_comm q.num p.denInt r.denInt]
    rw [Int.mul_right_comm r.num p.denInt q.denInt]
    exact m2
  have h3 : (p.num * r.denInt) * q.denInt ≤ (r.num * p.denInt) * q.denInt := by
    rw [Int.mul_right_comm p.num r.denInt q.denInt]
    exact Int.le_trans m1 m2'
  exact mul_pos_cancel_right hq h3

theorem lt_trans {p q r : Q} (h1 : Lt p q) (h2 : Lt q r) : Lt p r := by
  unfold Lt at *
  have hp : 0 < p.denInt := denInt_pos p
  have hq : 0 < q.denInt := denInt_pos q
  have hr : 0 < r.denInt := denInt_pos r
  have m1 : (p.num * q.denInt) * r.denInt < (q.num * p.denInt) * r.denInt :=
    (Int.mul_lt_mul_right hr).mpr h1
  have m2 : (q.num * r.denInt) * p.denInt < (r.num * q.denInt) * p.denInt :=
    (Int.mul_lt_mul_right hp).mpr h2
  have m2' : (q.num * p.denInt) * r.denInt < (r.num * p.denInt) * q.denInt := by
    rw [Int.mul_right_comm q.num p.denInt r.denInt]
    rw [Int.mul_right_comm r.num p.denInt q.denInt]
    exact m2
  have h3 : (p.num * r.denInt) * q.denInt < (r.num * p.denInt) * q.denInt := by
    rw [Int.mul_right_comm p.num r.denInt q.denInt]
    exact Int.lt_trans m1 m2'
  exact (Int.mul_lt_mul_right hq).mp h3

theorem le_total (p q : Q) : Le p q ∨ Le q p :=
  Int.le_total _ _

theorem add_comm_eq (p q : Q) : Eq (add p q) (add q p) := by
  unfold Eq add denInt
  simp only [Int.natCast_mul]
  rw [Int.add_comm (p.num * ↑q.den) (q.num * ↑p.den), Int.mul_comm (↑p.den) (↑q.den)]

theorem sub_self_eq_zero (p : Q) : Eq (sub p p) zero := by
  unfold Eq sub add neg zero ofInt denInt
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  exact Int.add_right_neg (p.num * ↑p.den)

theorem neg_neg_eq (p : Q) : Eq (neg (neg p)) p := by
  unfold Eq neg
  simp only [Int.neg_neg]

theorem le_of_eq_left {p p' q : Q} (heq : Eq p p') (h : Le p' q) : Le p q := by
  unfold Eq Le at *
  have hp' : 0 < p'.denInt := denInt_pos p'
  have hp : 0 < p.denInt := denInt_pos p
  have m1 : (p.num * q.denInt) * p'.denInt = (p'.num * q.denInt) * p.denInt := by
    calc (p.num * q.denInt) * p'.denInt
        = (p.num * p'.denInt) * q.denInt := by rw [Int.mul_right_comm]
      _ = (p'.num * p.denInt) * q.denInt := by rw [heq]
      _ = (p'.num * q.denInt) * p.denInt := by rw [Int.mul_right_comm]
  have m2 : (p'.num * q.denInt) * p.denInt ≤ (q.num * p'.denInt) * p.denInt :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  have m3 : (p.num * q.denInt) * p'.denInt ≤ (q.num * p.denInt) * p'.denInt := by
    rw [m1, Int.mul_right_comm q.num p.denInt p'.denInt]
    exact m2
  exact mul_pos_cancel_right hp' m3

theorem le_of_eq_right {p q q' : Q} (heq : Eq q q') (h : Le p q') : Le p q := by
  unfold Eq Le at *
  have hq' : 0 < q'.denInt := denInt_pos q'
  have hq : 0 < q.denInt := denInt_pos q
  have m1 : (p.num * q'.denInt) * q.denInt ≤ (q'.num * p.denInt) * q.denInt :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq)
  have m2 : (q'.num * p.denInt) * q.denInt = (q.num * p.denInt) * q'.denInt := by
    calc (q'.num * p.denInt) * q.denInt
        = (q'.num * q.denInt) * p.denInt := by rw [Int.mul_right_comm]
      _ = (q.num * q'.denInt) * p.denInt := by rw [heq.symm]
      _ = (q.num * p.denInt) * q'.denInt := by rw [Int.mul_right_comm]
  have m3 : (p.num * q.denInt) * q'.denInt ≤ (q.num * p.denInt) * q'.denInt := by
    rw [Int.mul_right_comm p.num q.denInt q'.denInt, ← m2]
    exact m1
  exact mul_pos_cancel_right hq' m3

theorem le_abs (p : Q) : Le p (abs p) := by
  unfold Le abs denInt
  apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg p.den)
  exact Int.le_natAbs

theorem neg_le_abs (p : Q) : Le (neg p) (abs p) := by
  unfold Le neg abs denInt
  apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg p.den)
  have h := Int.le_natAbs (a := -p.num)
  rw [Int.natAbs_neg] at h
  exact h

theorem abs_nonneg (p : Q) : Le zero (abs p) := by
  unfold Le zero ofInt abs denInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.natCast_nonneg _

theorem abs_add_le (p q : Q) : Le (abs (add p q)) (add (abs p) (abs q)) := by
  unfold Le abs add denInt
  simp only [Int.natCast_mul]
  have hpos : (0 : Int) ≤ ↑p.den * ↑q.den :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  apply Int.mul_le_mul_of_nonneg_right _ hpos
  have h1 : (p.num * ↑q.den + q.num * ↑p.den).natAbs ≤
      (p.num * ↑q.den).natAbs + (q.num * ↑p.den).natAbs := Int.natAbs_add_le _ _
  have h2 : (p.num * ↑q.den).natAbs = p.num.natAbs * q.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h3 : (q.num * ↑p.den).natAbs = q.num.natAbs * p.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [h2, h3] at h1
  have h4 := Int.ofNat_le.mpr h1
  simp only [Int.natCast_add, Int.natCast_mul] at h4
  exact h4

theorem add_le_add {a b c d : Q} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) := by
  unfold Le add denInt at *
  simp only [Int.natCast_mul]
  have ha : (0 : Int) ≤ ↑a.den := Int.natCast_nonneg _
  have hb : (0 : Int) ≤ ↑b.den := Int.natCast_nonneg _
  have hc : (0 : Int) ≤ ↑c.den := Int.natCast_nonneg _
  have hd : (0 : Int) ≤ ↑d.den := Int.natCast_nonneg _
  have m1 : a.num * ↑b.den * (↑c.den * ↑d.den) ≤ b.num * ↑a.den * (↑c.den * ↑d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have m2 : c.num * ↑d.den * (↑a.den * ↑b.den) ≤ d.num * ↑c.den * (↑a.den * ↑b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have lhs_eq : (a.num * ↑c.den + c.num * ↑a.den) * (↑b.den * ↑d.den) =
      a.num * ↑b.den * (↑c.den * ↑d.den) + c.num * ↑d.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    congr 1
    · calc a.num * ↑c.den * (↑b.den * ↑d.den)
          = a.num * (↑c.den * (↑b.den * ↑d.den)) := by rw [Int.mul_assoc]
        _ = a.num * (↑b.den * (↑c.den * ↑d.den)) := by rw [Int.mul_left_comm (↑c.den)]
        _ = a.num * ↑b.den * (↑c.den * ↑d.den) := by rw [← Int.mul_assoc]
    · calc c.num * ↑a.den * (↑b.den * ↑d.den)
          = c.num * (↑a.den * (↑b.den * ↑d.den)) := by rw [Int.mul_assoc]
        _ = c.num * (↑d.den * (↑a.den * ↑b.den)) := by
            rw [← Int.mul_assoc (↑a.den), Int.mul_comm (↑a.den * ↑b.den) (↑d.den)]
        _ = c.num * ↑d.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  have rhs_eq : (b.num * ↑d.den + d.num * ↑b.den) * (↑a.den * ↑c.den) =
      b.num * ↑a.den * (↑c.den * ↑d.den) + d.num * ↑c.den * (↑a.den * ↑b.den) := by
    rw [Int.add_mul]
    congr 1
    · calc b.num * ↑d.den * (↑a.den * ↑c.den)
          = b.num * (↑d.den * (↑a.den * ↑c.den)) := by rw [Int.mul_assoc]
        _ = b.num * (↑a.den * (↑c.den * ↑d.den)) := by
            rw [Int.mul_left_comm (↑d.den), Int.mul_comm (↑d.den) (↑c.den)]
        _ = b.num * ↑a.den * (↑c.den * ↑d.den) := by rw [← Int.mul_assoc]
    · calc d.num * ↑b.den * (↑a.den * ↑c.den)
          = d.num * (↑b.den * (↑a.den * ↑c.den)) := by rw [Int.mul_assoc]
        _ = d.num * (↑c.den * (↑a.den * ↑b.den)) := by
            rw [Int.mul_comm (↑a.den) (↑c.den), Int.mul_left_comm (↑b.den) (↑c.den),
                Int.mul_comm (↑b.den) (↑a.den)]
        _ = d.num * ↑c.den * (↑a.den * ↑b.den) := by rw [← Int.mul_assoc]
  rw [lhs_eq, rhs_eq]
  exact Int.add_le_add m1 m2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : Le a b) (hc : Le zero c) : Le (mul a c) (mul b c) := by
  unfold Le mul zero ofInt denInt at *
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.natCast_mul] at *
  have hcn : (0 : Int) ≤ c.num := hc
  have hcd : (0 : Int) ≤ ↑c.den := Int.natCast_nonneg _
  have m1 : a.num * ↑b.den * (c.num * ↑c.den) ≤ b.num * ↑a.den * (c.num * ↑c.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hcn hcd)
  have l_eq : a.num * c.num * (↑b.den * ↑c.den) = a.num * ↑b.den * (c.num * ↑c.den) := by
    calc a.num * c.num * (↑b.den * ↑c.den)
        = a.num * (c.num * (↑b.den * ↑c.den)) := by rw [Int.mul_assoc]
      _ = a.num * (↑b.den * (c.num * ↑c.den)) := by rw [Int.mul_left_comm c.num]
      _ = a.num * ↑b.den * (c.num * ↑c.den) := by rw [← Int.mul_assoc]
  have r_eq : b.num * c.num * (↑a.den * ↑c.den) = b.num * ↑a.den * (c.num * ↑c.den) := by
    calc b.num * c.num * (↑a.den * ↑c.den)
        = b.num * (c.num * (↑a.den * ↑c.den)) := by rw [Int.mul_assoc]
      _ = b.num * (↑a.den * (c.num * ↑c.den)) := by rw [Int.mul_left_comm c.num]
      _ = b.num * ↑a.den * (c.num * ↑c.den) := by rw [← Int.mul_assoc]
  rw [l_eq, r_eq]
  exact m1

end Q
end C41bSofa
