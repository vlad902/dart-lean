module

public import DartLean.RingProperties.P_52.Def
public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

namespace DartLean

/-! # Co-Hopfian CS rings are clean -/

variable {R : Type*} [Ring R]

/-- Choose an idempotent whose left ideal contains the elements killed by powers of `a`
essentially. If `x * a = x * e` and `x * e ≠ 0`, rescale `x` so that `x * e` is nonzero and
killed by a power of `a`. Then `x * a`, and hence `x`, are killed by powers of `a`. This gives
`x * a = x` for the rescaled element, a contradiction. -/
private theorem exists_idempotent_sub_left_regular (hcs : IsCSRing R) (a : R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R, x * (a - e) = 0 → x = 0 := by
  let K : Ideal R :=
    { carrier := {x | ∃ n : ℕ, x * a ^ n = 0}
      zero_mem' := ⟨0, zero_mul _⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        use m + n
        have hx : x * a ^ (m + n) = 0 := by rw [pow_add, ← mul_assoc, hm, zero_mul]
        have hy : y * a ^ (m + n) = 0 := by rw [Nat.add_comm m n, pow_add, ← mul_assoc, hn, zero_mul]
        rw [add_mul, hx, hy, add_zero]
      smul_mem' := by
        rintro r x ⟨n, hn⟩
        exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩ }
  obtain ⟨e, he, hK⟩ := exists_idem_isEssentialIn hcs K
  have hfix {x : R} (hx : x ∈ K) : x * e = x :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hK.le hx)
  have hpreimage {x : R} (hx : x * a ∈ K) : x ∈ K := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n + 1, by rwa [pow_succ', ← mul_assoc]⟩
  refine ⟨e, he, fun x hx => ?_⟩
  rw [mul_sub, sub_eq_zero] at hx
  have hxe : x * e = 0 := by
    by_contra hne
    obtain ⟨r, hr0, hrK⟩ := exists_smul_mem_of_isEssentialIn hK
      (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) hne
    rw [smul_eq_mul, ← mul_assoc] at hr0 hrK
    have hr : (r * x) * a = (r * x) * e := by rw [mul_assoc, hx, ← mul_assoc]
    have hrx := hpreimage (hr.symm ▸ hrK)
    have hre := hfix hrx
    have hfixed : (r * x) * a = r * x := hr.trans hre
    have hpow (n : ℕ) : (r * x) * a ^ n = r * x := by
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfixed]
    obtain ⟨n, hn⟩ := hrx
    exact hr0 (hre.trans ((hpow n).symm.trans hn))
  have hxK : x ∈ K := ⟨1, by rw [pow_one, hx, hxe]⟩
  exact (hfix hxK).symm.trans hxe

/-- In a left co-Hopfian CS ring, the left-regular remainder from the CS correction is a unit.
This is the left regular module case of Camillo–Khurana–Lam–Nicholson–Zhou, Corollary 4.6. -/
@[dart_ring_theorem]
theorem T_101493 : P_83.left R ∧ P_110.left R → P_52 R := by
  intro ⟨hco, hcs⟩ a
  obtain ⟨e, he, hregular⟩ := exists_idempotent_sub_left_regular (isCSRing_of_P_110 hcs) a
  exact ⟨e, a - e, he, hco _ hregular, by abel⟩

/-- The same criterion for right ideals. -/
theorem T_101493_right : P_83.right R ∧ P_110.right R → P_52 R :=
  fun h => P_52.well_defined (RingEquiv.opOp R).symm (P_52.symmetric (T_101493 h))

end DartLean
