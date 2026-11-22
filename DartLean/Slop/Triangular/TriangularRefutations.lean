module

public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.RingProperties.P_155.Def

@[expose] public section

universe u

namespace DartLean

/-! # Two generic refutations for triangular rings

* `Triangular.not_P_155` — **no triangular ring with nonzero off-diagonal part is Armendariz.**
  DART's reason for `RING_000020` is the explicit pair
  `([[1,1],[0,0]] x + [[1,0],[0,0]]) · ([[0,-1],[0,1]] x + [[0,0],[0,1]]) = 0`; every entry there
  is `0`, `±1`, so the same pair works verbatim in `[[A, N], [0, B]]` for any nonzero `n : N`.

* `Triangular.fst_smul_eq_op_snd_smul_of_mem_center` — the one consequence of centrality used to
  compute `e Z(R) e`: a central element `[[a, m], [0, b]]` acts the same way on `N` from the left
  through `a` and from the right through `b` (obtained by commuting with `[[0, n], [0, 0]]`).
-/

namespace Triangular

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- A central element of a triangular ring acts on `N` the same way from either corner. -/
theorem fst_smul_eq_op_snd_smul_of_mem_center {z : Triangular A B N} (hz : z ∈ Set.center _)
    (n : N) : z.fst.1 • n = (MulOpposite.op z.fst.2 : Bᵐᵒᵖ) • n := by
  have h : z * off n = off n * z := (Semigroup.mem_center_iff.mp hz (off n)).symm
  rw [mul_off, off_mul] at h
  exact off_injective h

/-- **A triangular ring with nonzero off-diagonal part is not Armendariz** (`PROP_000155`). -/
theorem not_P_155 [Nontrivial N] : ¬ P_155 (Triangular A B N) := by
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  intro h
  set a₀ : Triangular A B N := mk 1 0 0 with ha₀
  set a₁ : Triangular A B N := mk 1 0 n with ha₁
  set b₀ : Triangular A B N := mk 0 1 0 with hb₀
  set b₁ : Triangular A B N := mk 0 1 (-n) with hb₁
  have h00 : a₀ * b₀ = 0 := by
    rw [ha₀, hb₀, mk_mul_mk, ← mk_zero_zero_zero]
    exact mk_eq_mk_iff.mpr ⟨mul_zero _, zero_mul _, by simp⟩
  have h11 : a₁ * b₁ = 0 := by
    rw [ha₁, hb₁, mk_mul_mk, ← mk_zero_zero_zero]
    exact mk_eq_mk_iff.mpr ⟨mul_zero _, zero_mul _, by simp⟩
  have h01 : a₀ * b₁ = off (-n) := by
    rw [ha₀, hb₁, mk_mul_mk, off]
    exact mk_eq_mk_iff.mpr ⟨mul_zero _, zero_mul _, by simp⟩
  have h10 : a₁ * b₀ = off n := by
    rw [ha₁, hb₀, mk_mul_mk, off]
    exact mk_eq_mk_iff.mpr ⟨mul_zero _, zero_mul _, by simp⟩
  set f : Polynomial (Triangular A B N) := Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X with hf
  set g : Polynomial (Triangular A B N) := Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X with hg
  have hswap : ∀ c d : Triangular A B N,
      Polynomial.C c * Polynomial.X * Polynomial.C d = Polynomial.C (c * d) * Polynomial.X := by
    intro c d
    rw [mul_assoc, Polynomial.X_mul, ← mul_assoc, ← Polynomial.C_mul]
  have hfg : f * g = 0 := by
    rw [hf, hg, add_mul, mul_add, mul_add, ← mul_assoc (Polynomial.C a₁ * Polynomial.X),
      hswap a₁ b₁, h11, map_zero, zero_mul, zero_mul, add_zero, hswap a₁ b₀,
      ← mul_assoc (Polynomial.C a₀), ← Polynomial.C_mul, ← Polynomial.C_mul, h00, map_zero,
      zero_add, ← add_mul, ← Polynomial.C_add]
    rw [show a₀ * b₁ + a₁ * b₀ = 0 from by
      rw [h01, h10, off, off, mk_add_mk, add_zero, add_zero, neg_add_cancel, mk_zero_zero_zero]]
    rw [map_zero, zero_mul]
  have hf0 : f.coeff 0 = a₀ := by rw [hf]; simp
  have hg1 : g.coeff 1 = b₁ := by rw [hg]; simp
  have hcoeff := h f g hfg 0 1
  rw [hf0, hg1, h01, off_eq_zero_iff] at hcoeff
  exact hn (neg_eq_zero.mp hcoeff)


/-- `[[0, 0], [0, 1]] * [[a, n], [0, b]] * [[0, 0], [0, 1]] = [[0, 0], [0, b]]`: the corner ring
cut out by the lower idempotent of a triangular ring is the lower corner `B`. -/
theorem f_mul_mul_f (p : Triangular A B N) :
    mk 0 1 0 * p * mk 0 1 0 = mk (0 : A) p.fst.2 (0 : N) := by
  conv_lhs => rw [← mk_fst_snd p]
  rw [mk_mul_mk, mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by simp, by simp, by simp⟩

theorem isIdempotentElem_f : IsIdempotentElem (mk (0 : A) (1 : B) (0 : N)) := by
  change mk (0 : A) 1 0 * mk (0 : A) 1 0 = mk (0 : A) 1 0
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by simp, by simp, by simp⟩

/-- **A triangular ring whose lower corner is bigger than the "diagonal" part of its centre is not
compressible** (`PROP_000144`): for the idempotent `e = [[0,0],[0,1]]`, the corner ring `eRe` is
all of `B` (commutative, so equal to its own centre), while `e Z(R) e` only sees the `(2,2)`
entries of central elements. -/
theorem not_P_144_of_notMem_center_snd (hB : ∀ b b' : B, b * b' = b' * b) (s : B)
    (hs : ∀ z : Triangular A B N, z ∈ Set.center (Triangular A B N) → z.fst.2 ≠ s) :
    ¬ P_144 (Triangular A B N) := by
  intro h
  have hx : mk (0 : A) s (0 : N) ∈ cornerCenter (mk (0 : A) (1 : B) (0 : N)) := by
    refine ⟨⟨mk 0 s 0, ?_⟩, ?_⟩
    · change mk (0 : A) 1 0 * mk (0 : A) s 0 * mk (0 : A) 1 0 = _
      rw [f_mul_mul_f, fst_mk]
    · rintro y ⟨r, rfl⟩
      change mk (0 : A) s 0 * (mk (0 : A) 1 0 * r * mk (0 : A) 1 0)
        = (mk (0 : A) 1 0 * r * mk (0 : A) 1 0) * mk (0 : A) s 0
      rw [f_mul_mul_f, mk_mul_mk, mk_mul_mk]
      exact mk_eq_mk_iff.mpr ⟨by simp, hB _ _, by simp⟩
  rw [h _ isIdempotentElem_f] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  rw [show (fun w : Triangular A B N => mk (0 : A) 1 0 * w * mk (0 : A) 1 0) z
      = mk (0 : A) 1 0 * z * mk (0 : A) 1 0 from rfl, f_mul_mul_f] at hzx
  exact hs z hz (mk_eq_mk_iff.mp hzx).2.1

end Triangular

end DartLean
