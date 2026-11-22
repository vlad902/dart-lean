module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101097` — right FI-injective ∧ right nonsingular ⟹ left Rickart

**Proof** (stated on DaRT's sides; the Lean core `FINonsingularRickart.exists_idem` is its
left–right mirror).  Let `n ∈ R` and let `C` be a complement of `nR` in `R_R`, so `nR ⊕ C` is an
essential right ideal.  The map `nR ⊕ C → R`, `nr + c ↦ nr`, has cyclic image `nR`, so by right
FI-injectivity it is left multiplication by some `b`: `bn = n`, `bC = 0`.
* `(b² − b)(nr + c) = 0`, so `r(b² − b)` is essential and `b² − b ∈ Z(R_R) = 0`: `b` is idempotent.
* `(1 − b)n = 0`, so `R(1 − b) ⊆ l(n)`; if `xn = 0` then `xb(nr + c) = xnr = 0`, so
  `xb ∈ Z(R_R) = 0` and `x = x(1 − b)`.

So `l(n) = R(1 − b)` is a summand.  Only FI-injectivity for the single map `nR ⊕ C → nR` per `n`
is used.

No source states this rule (cf. Nicholson–Yousif, Faith–Huynh, Dung–Huynh–Smith,
Sumioka–Tokashiki on FI-injective rings), so it is this project's own proof.  Stronger conclusions (left Baer, regular, right Rickart,
left semihereditary) and weaker hypotheses (right P-injective, right simple-injective) are refuted
by known rings. -/

namespace FINonsingularRickart

open IdealHomExtension

variable {S : Type u} [Ring S]

/-- **Core (left-handed mirror).**  In a left FI-injective, left nonsingular ring, every `n` has an
idempotent `b` with `n b = n` and `n x = 0 → b x = 0`; hence `r(n) = (1 − b) S`. -/
theorem exists_idem (hfi : P_108.left S) (hns : IsLeftNonsingular S) (n : S) :
    ∃ b : S, b * b = b ∧ n * b = n ∧ ∀ x : S, n * x = 0 → b * x = 0 := by
  obtain ⟨C, hdisj, hess⟩ := exists_disjoint_sup_essential (Ideal.span {n} : Ideal S)
  obtain ⟨b, hCb, hLb⟩ :=
    FIInjective.exists_mul_of_disjoint hfi hdisj.symm (Submodule.fg_span_singleton n)
  have hn : n * b = n := hLb n (Ideal.mem_span_singleton_self n)
  -- every element of `Sn ⊕ C` is `l + c`, with `(l + c) b = l`.
  have key : ∀ z ∈ (Ideal.span {n} : Ideal S) ⊔ C, ∃ l ∈ (Ideal.span {n} : Ideal S),
      z = l + (z - l) ∧ z * b = l := by
    intro z hz
    obtain ⟨l, hl, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨l, hl, by abel, by rw [add_mul, hLb l hl, hCb c hc, add_zero]⟩
  refine ⟨b, ?_, hn, fun x hx => ?_⟩
  · have h0 : b * b - b = 0 := by
      apply hns
      refine IsEssential.mono (fun z hz => ?_) hess
      obtain ⟨l, hl, -, hzb⟩ := key z hz
      rw [mem_leftAnnihilator_singleton, mul_sub, ← mul_assoc, hzb, hLb l hl, sub_self]
    exact sub_eq_zero.mp h0
  · apply hns
    refine IsEssential.mono (fun z hz => ?_) hess
    obtain ⟨l, hl, -, hzb⟩ := key z hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hl
    rw [mem_leftAnnihilator_singleton, ← mul_assoc, hzb, mul_assoc, hx, mul_zero]

end FINonsingularRickart

variable {R : Type u} [Ring R]

/-- **T_101097** (matching `T_101097/LOG.yaml`, side codes `3:108 ∧ 3:73 ⟹ 2:72`):
*right FI-injective ∧ right nonsingular ⟹ left Rickart.* -/
@[dart_ring_theorem]
theorem T_101097 : P_108.right R ∧ P_73.right R → P_72.left R := by
  rintro ⟨hfi, hns⟩
  rw [P_72_left_iff_exists_isIdempotentElem]
  intro n
  obtain ⟨b, hbb, hnb, hb⟩ :=
    FINonsingularRickart.exists_idem (S := Rᵐᵒᵖ) hfi hns (MulOpposite.op n)
  set e := b.unop
  have he : e * e = e := by simpa using congrArg MulOpposite.unop hbb
  have hen : e * n = n := by simpa using congrArg MulOpposite.unop hnb
  have hy : ∀ y : R, y * n = 0 → y * e = 0 := fun y h => by
    have h' : MulOpposite.op n * MulOpposite.op y = 0 := by
      rw [← MulOpposite.op_mul, h, MulOpposite.op_zero]
    simpa using congrArg MulOpposite.unop (hb (MulOpposite.op y) h')
  refine ⟨1 - e, (IsIdempotentElem.one_sub he), ?_⟩
  ext y
  rw [mem_leftAnnihilator_singleton, Ideal.mem_span_singleton']
  constructor
  · intro h
    exact ⟨y, by rw [mul_sub, mul_one, hy y h, sub_zero]⟩
  · rintro ⟨r, rfl⟩
    rw [mul_assoc, sub_mul, one_mul, hen, sub_self, mul_zero]

/-- **T_101097, mirror form** (`2:108 ∧ 2:73 ⟹ 3:72`): left FI-injective ∧ left nonsingular ⟹
right Rickart. -/
theorem T_101097_right : P_108.left R ∧ P_73.left R → P_72.right R := fun ⟨hfi, hns⟩ =>
  (RingProperty.right_iff_left_op R).mpr
    (T_101097 ⟨RingProperty.right_op_of_left R hfi, RingProperty.right_op_of_left R hns⟩)

end DartLean
