module

public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingTheorems.T_69

@[expose] public section

universe u

namespace DartLean

/-! # `T_100287` — right quasi-duo: von Neumann regular ⟺ left V-ring

**Citation** (`T_100287/CITE.yaml`): H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. **37**
(1995), 21–31, Theorem 2.7 ((1) ⟺ (4) for a right quasi-duo ring).

**Proof.** Not Yu's.  Yu's `⟸` goes through Fisher (V-ring ⟹ fully idempotent), Ramamurthi
(fully idempotent domains are simple) and Goodearl, *Von Neumann Regular Rings*, Thm 1.21.  Here
it is direct: a left V-ring has `J = 0` (`T_69`), so under right quasi-duo it is reduced (Yu, Cor.
2.4).  If `aR + r(a) ≠ R`, a maximal right ideal `M` containing it is two-sided (right quasi-duo);
two-sided ideals of a left V-ring are idempotent (Michler–Villamayor Cor. 2.2,
`exists_mem_mul_self_of_vRing`), so `a = u a` with `u ∈ M`; reducedness turns `(1 - u) a = 0`
into `a (1 - u) = 0`, i.e. `1 - u ∈ r(a) ⊆ M`, whence `1 ∈ M`.  So `1 = ab + t` with `at = 0`,
hence `ta = 0` and `a = aba`.

`⟹`: regular + right quasi-duo ⟹ reduced (`J = 0`, Cor. 2.4) ⟹ strongly regular ⟹ left and right
V-ring (`T_379`).

**Strengthening.**  The `⟹` direction gives the V-ring property on *both* sides
(`T_100287_strong`). -/

variable {R : Type u} [Ring R]

open MulOpposite

namespace YuQD

/-- Right quasi-duo with `J(R) = 0` is reduced (Yu, Cor. 2.4, right-handed). -/
theorem isReduced_of_P_96_right (hqd : P_96.right R) (hJ : P_6 R) : IsReduced R := by
  have : IsReduced Rᵐᵒᵖ := isReduced_of_P_96_left hqd (P_6.symmetric hJ)
  exact (SymmetricRingProperty.symmetric_iff R P_10).mpr this

/-- **Yu, Thm 2.7 (4) ⟹ (1).** A right quasi-duo left V-ring is von Neumann regular. -/
theorem isVonNeumannRegular_of_P_96_right_of_P_75_left (hqd : P_96.right R)
    (hV : P_75.left R) : IsVonNeumannRegular R := by
  have hred : IsReduced R := isReduced_of_P_96_right hqd (T_69_of_left hV)
  intro a
  -- the right ideal `aR + r(a)`, as a left ideal of `Rᵐᵒᵖ`
  set K : Ideal Rᵐᵒᵖ := LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op a)) with hK
  have memK : ∀ t : R, op t ∈ K ↔ a * t = 0 := by
    intro t
    simp only [hK, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [← op_mul, op_eq_zero_iff]
  have htop : Ideal.span {op a} ⊔ K = ⊤ := by
    by_contra hne
    obtain ⟨L, hL, hle⟩ := Ideal.exists_le_maximal _ hne
    -- `I = {r | op r ∈ L}` is a two-sided ideal of `R`
    let I : Ideal R :=
      { carrier := {r | op r ∈ L}
        add_mem' := fun hx hy => by simpa using L.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun s r hr => by
          change op (s * r) ∈ L
          rw [op_mul]; exact hqd L hL _ hr _ }
    have hI : ∀ x ∈ I, ∀ r : R, x * r ∈ I := fun x hx r => by
      change op (x * r) ∈ L
      rw [op_mul]; exact L.mul_mem_left _ hx
    have haI : a ∈ I := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    obtain ⟨u, huI, hu⟩ := exists_mem_mul_self_of_vRing hV hI haI
    have h1 : (1 - u) * a = 0 := by rw [sub_mul, one_mul, ← hu, sub_self]
    have h2 : a * (1 - u) = 0 := DartLean.IsReduced.mul_eq_zero_comm hred h1
    have h3 : (1 - u : R) ∈ I := hle (Ideal.mem_sup_right ((memK _).mpr h2))
    have : (1 : R) ∈ I := by
      have := I.add_mem h3 huI
      rwa [sub_add_cancel] at this
    exact hL.ne_top ((Ideal.eq_top_iff_one L).mpr this)
  have h1 : (1 : Rᵐᵒᵖ) ∈ Ideal.span {op a} ⊔ K := htop ▸ Submodule.mem_top
  obtain ⟨y, hy, k, hk, hsum⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have hk' : a * unop k = 0 := (memK _).mp (by simpa using hk)
  have hka : unop k * a = 0 := DartLean.IsReduced.mul_eq_zero_comm hred hk'
  have hsum' : a * unop c + unop k = 1 := by
    have := congrArg unop hsum
    simpa using this
  refine ⟨unop c, ?_⟩
  calc a = (a * unop c + unop k) * a := by rw [hsum', one_mul]
    _ = a * unop c * a := by rw [add_mul, hka, add_zero]

end YuQD

/-- `⟹` with the stronger two-sided conclusion. -/
theorem T_100287_strong (hqd : P_96.right R) (hreg : P_14 R) : P_75.left R ∧ P_75.right R := by
  have hred : IsReduced R :=
    YuQD.isReduced_of_P_96_right hqd (jacobson_eq_bot_of_isVonNeumannRegular hreg)
  exact T_379 ⟨hreg, hred⟩

/-- **T_100287** (Yu, Thm 2.7 (1) ⟺ (4)): for a right quasi-duo ring, von Neumann regular ⟺ left
V-ring. -/
@[dart_ring_theorem]
theorem T_100287 :
    P_96.right R ∧ P_14 R ↔ P_96.right R ∧ P_75.left R :=
  and_congr_right_iff.mpr fun hqd => ⟨fun h => (T_100287_strong hqd h).1,
    fun h => YuQD.isVonNeumannRegular_of_P_96_right_of_P_75_left hqd h⟩

/-- Mirror of **T_100287**: for a left quasi-duo ring, von Neumann regular ⟺ right V-ring. -/
theorem T_100287_mirror (hqd : P_96.left R) : P_14 R ↔ P_75.right R := by
  have hqd' : P_96.right Rᵐᵒᵖ := P_96.well_defined (RingEquiv.opOp R) hqd
  rw [SymmetricRingProperty.symmetric_iff' R P_14]
  exact (and_congr_right_iff.mp T_100287 hqd')

end DartLean
