module

public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingTheorems.T_100144
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_101053` — ACC on left annihilators ∧ right P-injective ∧ right Kasch ⟹ nilpotent radical

**Strengthening.**  The rule as first found was
`2:89 ∧ 3:95 ∧ 0:25 ∧ 3:101 ⟹ 0:21`, i.e. *ACC on left annihilators ∧ right GPF ⟹ `J` nilpotent*:
Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158 (2003), Thm 5.31(5)
(`J = Z_l` for a right GPF ring) with the Mewborn–Winton lemma (Lemma 3.29, mirrored).  The
proof of `J ⊆ Z_l` in Thm 5.31(5) only needs right P-injectivity and right Kasch, so semiperfect
and essential right socle are replaced by right Kasch.  The original 4-hypothesis form is the
corollary `T_101053_gpf` (right GPF ⟹ right Kasch is N-Y Thm 5.31(1), here `T_100144`).

**Proof.**  Let `j ∈ J` and `x ≠ 0`.  The right ideal `T₀ = r(x) + jR` is proper: `1 = t + j r`
with `x t = 0` gives `x (1 - j r) = 0`, so `x = 0`.  By right Kasch a maximal right ideal
`T ⊇ T₀` has `y ≠ 0` with `y T = 0`.  Then `y` kills `r(x)`, so `y = c x` by right
P-injectivity (`l(r(x)) = Rx`), and `y j = 0`.  So `0 ≠ c x ∈ Rx ∩ l(j)`: `l(j)` is an essential
left ideal, i.e. `J ⊆ Z_l`.  ACC on left annihilators makes such an ideal nilpotent
(Mewborn–Winton, `isNilpotent_of_wellFoundedGT_leftAnnihilator`).

**Citation.**  None for the strengthened form: N-Y Thm 5.31 needs semiperfect and essential right
socle, which this rule drops; no source stating the Kasch form is known.
-/

namespace KaschPInjNil

variable {R : Type u} [Ring R]

/-- **Right P-injective ∧ right Kasch ⟹ `J ⊆ Z_l`**: every element of the Jacobson radical has
an essential left annihilator. -/
theorem isEssential_leftAnnihilator_of_mem_jacobson (h95 : P_95.right R) (h81 : P_81.right R)
    {j : R} (hj : j ∈ Ring.jacobson R) : IsEssential (leftAnnihilator {j}) := by
  intro K hK
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
  -- `T₀ = r(x) + jR`, as a left ideal of `Rᵐᵒᵖ`.
  let T₀ : Ideal Rᵐᵒᵖ :=
    { carrier := {t | ∃ r : R, x * t.unop = x * j * r}
      add_mem' := by
        rintro a b ⟨r, hr⟩ ⟨s, hs⟩
        exact ⟨r + s, by simp [mul_add, hr, hs]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨r, hr⟩
        exact ⟨r * c.unop, by simp [smul_eq_mul, ← mul_assoc, hr]⟩ }
  have hT₀ : T₀ ≠ ⊤ := by
    intro htop
    obtain ⟨r, hr⟩ : (1 : Rᵐᵒᵖ) ∈ T₀ := htop ▸ Submodule.mem_top
    have hu : IsUnit (1 + 1 * -(j * r)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
        (neg_mem (Ideal.mul_mem_right r _ hj)) 1
    have h0 : x * (1 + 1 * -(j * r)) = 0 := by
      simp only [unop_one, mul_one] at hr
      rw [one_mul, mul_add, mul_one, mul_neg, ← mul_assoc, ← hr, add_neg_cancel]
    exact hx0 (hu.mul_left_eq_zero.mp h0)
  obtain ⟨T, hTmax, hT₀T⟩ := Ideal.exists_le_maximal T₀ hT₀
  have h81' : P_81.left Rᵐᵒᵖ := h81
  obtain ⟨y, hy0, hyT⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81' hTmax
  -- `y.unop` kills `r(x)` and `j`.
  have hyann : ∀ t : R, op t ∈ T → y.unop * t = 0 := fun t ht => by
    simpa using congrArg unop (hyT (op t) ht)
  have hyx : ∀ t : R, x * t = 0 → y.unop * t = 0 := fun t ht =>
    hyann t (hT₀T ⟨0, by simpa [unop_op] using ht⟩)
  have hyj : y.unop * j = 0 := hyann j (hT₀T ⟨1, by simp⟩)
  obtain ⟨c, hc⟩ := (P_95_iff Rᵐᵒᵖ).mp h95 (op x) y fun z hz =>
    by simpa using congrArg op (hyx z.unop (by simpa using congrArg unop hz))
  have hcx : y.unop = c.unop * x := by simpa using congrArg unop hc
  refine (Submodule.ne_bot_iff _).mpr ⟨y.unop, ⟨?_, ?_⟩, fun h => hy0 (by simpa using congrArg op h)⟩
  · exact mem_leftAnnihilator_singleton.mpr hyj
  · rw [hcx]; exact K.smul_mem c.unop hxK

/-- **ACC on left annihilators ∧ right P-injective ∧ right Kasch ⟹ `J` nilpotent.** -/
theorem isNilpotent_jacobson (h89 : P_89.left R) (h95 : P_95.right R) (h81 : P_81.right R) :
    IsNilpotent (Ring.jacobson R) :=
  isNilpotent_of_wellFoundedGT_leftAnnihilator (wellFoundedGT_leftAnnihilatorPoset h89)
    (fun _ ha r => Ideal.mul_mem_right r _ ha)
    (fun _ ha => isEssential_leftAnnihilator_of_mem_jacobson h95 h81 ha)

end KaschPInjNil

variable {R : Type u} [Ring R]

/-- **T_101053**: ACC on left annihilators ∧ right P-injective ∧ right Kasch ⟹ nilpotent radical. -/
@[dart_ring_theorem]
theorem T_101053 : P_89.left R ∧ P_95.right R ∧ P_81.right R → P_21 R :=
  fun ⟨h89, h95, h81⟩ => KaschPInjNil.isNilpotent_jacobson h89 h95 h81

/-- Mirror of `T_101053`: ACC on right annihilators ∧ left P-injective ∧ left Kasch ⟹ nilpotent
radical. -/
theorem T_101053_right : P_89.right R ∧ P_95.left R ∧ P_81.left R → P_21 R :=
  fun ⟨h89, h95, h81⟩ => (SymmetricRingProperty.symmetric_iff' R P_21).mpr
    (T_101053 (R := Rᵐᵒᵖ) ⟨h89, (RingProperty.left_iff_right_op R).mp h95,
      (RingProperty.left_iff_right_op R).mp h81⟩)

/-- The rule as first found (Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Thm 5.31(5) with
Lemma 3.29 mirrored): ACC on left annihilators ∧ right GPF (right P-injective, semiperfect,
essential right socle) ⟹ nilpotent radical.  Right GPF ⟹ right Kasch is `T_100144`. -/
theorem T_101053_gpf : P_89.left R ∧ P_95.right R ∧ P_25 R ∧ P_101.right R → P_21 R :=
  fun ⟨h89, h95, h25, h101⟩ => T_101053 ⟨h89, h95, (T_100144 ⟨h95, h25, h101⟩).1.2⟩

end DartLean
