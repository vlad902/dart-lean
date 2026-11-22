module

public import Mathlib.Tactic.NoncommRing
public import DartLean.Slop.Rings.R_114.Def

@[expose] public section

namespace DartLean

namespace R_114

/-! ### The relations of `RING_000114`, in usable form -/

theorem neg_eq (x : R_114) : -x = x := by
  have h : ((-1 : ZMod 2)) = 1 := by decide
  calc -x = (-1 : ZMod 2) • x := by rw [neg_smul, one_smul]
    _ = (1 : ZMod 2) • x := by rw [h]
    _ = x := one_smul _ _

theorem rel_a0b1_a1b0 : a 0 * b 1 + a 1 * b 0 = 0 := by
  rw [a, a, b, b, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_114.Rel.a0b1_a1b0).trans (map_zero _)

theorem rel_a0b2_a1b1_a2b0 : a 0 * b 2 + a 1 * b 1 + a 2 * b 0 = 0 := by
  rw [a, a, a, b, b, b, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_114.Rel.a0b2_a1b1_a2b0).trans (map_zero _)

theorem rel_a1b2_a2b1 : a 1 * b 2 + a 2 * b 1 = 0 := by
  rw [a, a, b, b, ← map_mul, ← map_mul, ← map_add]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_114.Rel.a1b2_a2b1).trans (map_zero _)

theorem rel_a2b2 : a 2 * b 2 = 0 := by
  rw [a, b, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) R_114.Rel.a2b2).trans (map_zero _)

/-! ### The cubic relators, for elements of the augmentation ideal -/

theorem rel_a0rb0 (r : R_114) (hr : eps r = 0) : a 0 * r * b 0 = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective r
  rw [eps_mk] at hr
  rw [a, b, ← map_mul, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_114.Rel.a0rb0 x hr)).trans (map_zero _)

theorem rel_a2rb2 (r : R_114) (hr : eps r = 0) : a 2 * r * b 2 = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective r
  rw [eps_mk] at hr
  rw [a, b, ← map_mul, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_114.Rel.a2rb2 x hr)).trans (map_zero _)

theorem rel_asumrbsum (r : R_114) (hr : eps r = 0) :
    (a 0 + a 1 + a 2) * r * (b 0 + b 1 + b 2) = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective r
  rw [eps_mk] at hr
  rw [a, a, a, b, b, b, ← map_add, ← map_add, ← map_add, ← map_add, ← map_mul, ← map_mul]
  exact (RingQuot.mkAlgHom_rel (ZMod 2) (R_114.Rel.asumrbsum x hr)).trans (map_zero _)

/-- `A⁴ = 0`: any product of four elements of the augmentation ideal vanishes. -/
theorem quartic (p q r s : R_114) (hp : eps p = 0) (hq : eps q = 0) (hr : eps r = 0)
    (hs : eps s = 0) : p * q * r * s = 0 := by
  obtain ⟨P, rfl⟩ := mk_surjective p
  obtain ⟨Q, rfl⟩ := mk_surjective q
  obtain ⟨R, rfl⟩ := mk_surjective r
  obtain ⟨S, rfl⟩ := mk_surjective s
  rw [eps_mk] at hp hq hr hs
  exact quartic_eq_zero P Q R S hp hq hr hs

theorem add_self (x : R_114) : x + x = 0 := by
  have h := neg_eq x
  calc x + x = -x + x := by rw [h]
    _ = 0 := neg_add_cancel x

/-- Every element with `ε = 1` is a unit: it is `1 + n` with `n⁴ = 0`. -/
theorem isUnit_of_eps_eq_one {u : R_114} (hu : eps u = 1) : IsUnit u := by
  set n := u - 1 with hn
  have hne : eps n = 0 := by rw [hn, map_sub, hu, map_one, sub_self]
  have hu' : u = 1 + n := by rw [hn]; abel
  have h4 : n * n * n * n = 0 := quartic n n n n hne hne hne hne
  set v := 1 + n + n * n + n * n * n with hv
  have e1 : u * v = 1 := by
    rw [hu', hv]
    have h : (1 + n) * (1 + n + n * n + n * n * n)
        = 1 + (n + n) + (n * n + n * n) + (n * n * n + n * n * n) + n * n * n * n := by
      noncomm_ring
    rw [h, h4, add_self, add_self, add_self]
    simp
  have e2 : v * u = 1 := by
    rw [hu', hv]
    have h : (1 + n + n * n + n * n * n) * (1 + n)
        = 1 + (n + n) + (n * n + n * n) + (n * n * n + n * n * n) + n * n * n * n := by
      noncomm_ring
    rw [h, h4, add_self, add_self, add_self]
    simp
  exact ⟨⟨u, v, e1, e2⟩, rfl⟩

end R_114

end DartLean
