module

public import DartLean.Slop.Idealization.TrivSqZeroExtComm
public import DartLean.Slop.Modules.PruferTwoExtra
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

/-! # A uniform ring with a disconnected localization

`A = ℤ ×_{𝔽₂} ℤ = {(a, b) ∈ ℤ² : a ≡ b mod 2}` is connected but not a domain, and inverting
`σ = (2, 2)` disconnects it: `(2, 0) + (0, 2) = σ`, `(2, 0)(0, 2) = 0`.  Let
`M = (ℤ(2^∞) ⊕ ℤ(2^∞)) / 𝔽₂(e₁, e₁)` be the two Prüfer groups amalgamated along their socles,
with `(a, b)` acting coordinatewise.  `M` is a faithful `A`-module with simple essential socle
`m₀ = [(e₁, 0)] = [(0, e₁)]`, so every nonzero ideal of `R = A ⋉ M` contains `(0, m₀)`: `R` is
**uniform** (`P_105`).  In `R[1/(σ, 0)]` the images of `((2, 0), 0)` and `((0, 2), 0)` are
nonzero with product `0` and sum a unit, so the principal ideals they generate meet in `0`:
the localization is **not uniform**.  Hence `MP_9 P_105` fails.

This is the arithmetic analogue of the `k⟦u,v⟧/(uv) ⋉ E(k)` witness behind `not_MP_9_P_105`
(`DartLean/Slop/RingProperties/P_105/MetaRefutations.lean`).
-/

noncomputable section

namespace DartLean

namespace R_100173

open TrivSqZeroExt Pru2

/-- `A = {(a, b) ∈ ℤ² : a ≡ b mod 2}`. -/
def A : Subring (ℤ × ℤ) :=
  RingHom.eqLocus ((Int.castRingHom (ZMod 2)).comp (RingHom.fst ℤ ℤ))
    ((Int.castRingHom (ZMod 2)).comp (RingHom.snd ℤ ℤ))

theorem mem_A {p : ℤ × ℤ} : p ∈ A ↔ ((p.1 : ZMod 2) = p.2) := by
  simp [A, RingHom.mem_eqLocus]

theorem smul_e_one_eq {r : A} : r.val.1 • (e 1 : Pru) = r.val.2 • e 1 := by
  have h : (2 : ℤ) ∣ r.val.2 - r.val.1 := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub r.val.1 r.val.2 2).mp (mem_A.mp r.property)
    exact_mod_cast this
  obtain ⟨c, hc⟩ := h
  rw [eq_comm, ← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, two_smul_e_one, smul_zero]

/-- `ℤ(2^∞) × ℤ(2^∞)` (type synonym, to carry the coordinatewise `A`-action). -/
def PP : Type := Pru × Pru

instance : AddCommGroup PP := inferInstanceAs (AddCommGroup (Pru × Pru))

/-- Build an element of `PP`. -/
def pp (x y : Pru) : PP := (x, y)

instance : SMul A PP := ⟨fun r p => pp (r.val.1 • (p : Pru × Pru).1) (r.val.2 • (p : Pru × Pru).2)⟩

theorem smul_pp (r : A) (x y : Pru) : r • pp x y = pp (r.val.1 • x) (r.val.2 • y) := rfl

instance : Module A PP where
  one_smul _ := Prod.ext (one_smul ℤ _) (one_smul ℤ _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Prod.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Prod.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Prod.ext (zero_smul ℤ _) (zero_smul ℤ _)

theorem pp_add (x y x' y' : Pru) : pp x y + pp x' y' = pp (x + x') (y + y') := rfl
theorem pp_zero : pp 0 0 = 0 := rfl
theorem pp_inj {x y x' y' : Pru} : pp x y = pp x' y' ↔ x = x' ∧ y = y' := Prod.ext_iff

/-- The diagonal socle `𝔽₂ (e₁, e₁)`. -/
def D : Submodule A PP := Submodule.span A {pp (e 1) (e 1)}

theorem mem_D {p : PP} : p ∈ D ↔ ∃ z : Pru, (z = 0 ∨ z = e 1) ∧ p = pp z z := by
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h
    refine ⟨r.val.1 • e 1, ?_, by rw [smul_pp, ← smul_e_one_eq]⟩
    obtain ⟨c, hc | hc⟩ := Int.even_or_odd' r.val.1
    · left; rw [hc, mul_comm, mul_smul, two_smul_e_one, smul_zero]
    · right; rw [hc, add_smul, mul_comm, mul_smul, two_smul_e_one, smul_zero, zero_add, one_smul]
  · rintro ⟨z, hz | hz, rfl⟩
    · subst hz; rw [pp_zero]; exact D.zero_mem
    · subst hz; exact Submodule.subset_span rfl

/-- The amalgam `M = PP / D`. -/
abbrev M : Type := PP ⧸ D

instance : Module Aᵐᵒᵖ M := oppositeModuleOfComm _ _
instance : IsCentralScalar A M := ⟨fun _ _ => rfl⟩

/-- `m₀ = [(e₁, 0)]`. -/
def m₀ : M := Submodule.Quotient.mk (pp (e 1) 0)

theorem m₀_eq : (Submodule.Quotient.mk (pp 0 (e 1)) : M) = m₀ := by
  rw [m₀, Submodule.Quotient.eq, mem_D]
  refine ⟨e 1, Or.inr rfl, ?_⟩
  change (0 - e 1, e 1 - 0) = (e 1, e 1)
  rw [zero_sub, sub_zero, neg_eq_of_add_eq_zero_left (by rw [← two_smul ℤ]; exact two_smul_e_one)]

theorem m₀_ne_zero : m₀ ≠ 0 := by
  rw [m₀, Ne, Submodule.Quotient.mk_eq_zero, mem_D]
  rintro ⟨z, -, h⟩
  obtain ⟨h1, h2⟩ := pp_inj.mp h
  exact e_one_ne_zero (h1.trans h2.symm)

theorem two_smul_eq_zero {x : Pru} (h : (2 : ℤ) • x = 0) : x = 0 ∨ x = e 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  obtain ⟨n, hn⟩ := exists_smul_eq_e_one hx
  obtain ⟨c, hc | hc⟩ := Int.even_or_odd' n
  · exact absurd (by rw [← hn, hc, mul_comm, mul_smul, h, smul_zero]) e_one_ne_zero
  · right; rw [← hn, hc, add_smul, mul_comm, mul_smul, h, smul_zero, zero_add, one_smul]

/-- Every nonzero element of `M` has an `A`-multiple equal to `m₀`. -/
theorem exists_smul_eq_m₀ {m : M} (hm : m ≠ 0) : ∃ r : A, r • m = m₀ := by
  induction m using Submodule.Quotient.induction_on with
  | H p =>
  obtain ⟨x, y⟩ := p
  change Submodule.Quotient.mk (pp x y) ≠ 0 at hm
  by_cases hx : (2 : ℤ) • x = 0
  · by_cases hy : (2 : ℤ) • y = 0
    · refine ⟨1, ?_⟩
      rw [one_smul]
      rcases two_smul_eq_zero hx with rfl | rfl <;> rcases two_smul_eq_zero hy with rfl | rfl
      · exact absurd (by rw [pp_zero]; rfl) hm
      · exact m₀_eq
      · rfl
      · exact absurd ((Submodule.Quotient.mk_eq_zero _).mpr (mem_D.mpr ⟨e 1, Or.inr rfl, rfl⟩)) hm
    · obtain ⟨n, hn⟩ := exists_smul_eq_e_one hy
      refine ⟨⟨(0, n * 2), by simp [mem_A, show (2 : ZMod 2) = 0 from rfl]⟩, ?_⟩
      change Submodule.Quotient.mk (pp ((0 : ℤ) • x) ((n * 2) • y)) = _
      rw [zero_smul, mul_smul, hn, m₀_eq]
  · obtain ⟨n, hn⟩ := exists_smul_eq_e_one hx
    refine ⟨⟨(n * 2, 0), by simp [mem_A, show (2 : ZMod 2) = 0 from rfl]⟩, ?_⟩
    change Submodule.Quotient.mk (pp ((n * 2) • x) ((0 : ℤ) • y)) = _
    rw [zero_smul, mul_smul, hn]
    rfl

/-- `R = A ⋉ M`. -/
abbrev R : Type := TrivSqZeroExt A M

theorem mul_inr (z : R) (m : M) : z * inr m = inr (z.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, mul_zero, fst_inr]
  · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_inr]

theorem inr_m₀_ne_zero : (inr m₀ : R) ≠ 0 := fun h =>
  m₀_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h)

/-- **Every nonzero ideal of `R` contains `(0, m₀)`.** -/
theorem inr_m₀_mem (I : Ideal R) (hI : I ≠ ⊥) : inr m₀ ∈ I := by
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  by_cases hfz : z.fst = 0
  · have hsnd : z.snd ≠ 0 := fun h => hz (TrivSqZeroExt.ext (by rw [hfz, fst_zero])
      (by rw [h, snd_zero]))
    obtain ⟨r, hr⟩ := exists_smul_eq_m₀ hsnd
    have hzeq : z = inr z.snd := TrivSqZeroExt.ext (by rw [hfz, fst_inr]) (by rw [snd_inr])
    have : (inl r : R) * z ∈ I := I.mul_mem_left _ hzI
    rwa [hzeq, mul_inr, fst_inl, hr] at this
  · -- `z.fst = (a, b) ≠ 0`: divide `e₁` by a nonzero coordinate.
    suffices h : ∃ m : M, z.fst • m = m₀ by
      obtain ⟨m, hm⟩ := h
      have : z * inr m ∈ I := I.mul_mem_right _ hzI
      rwa [mul_inr, hm] at this
    by_cases ha : z.fst.val.1 = 0
    · have hb : z.fst.val.2 ≠ 0 := fun hb => hfz (Subtype.ext (Prod.ext ha hb))
      obtain ⟨y, hy⟩ := Pru2.divisible _ hb (e 1)
      refine ⟨Submodule.Quotient.mk (pp 0 y), ?_⟩
      change Submodule.Quotient.mk (pp (z.fst.val.1 • 0) (z.fst.val.2 • y)) = _
      rw [smul_zero, hy, m₀_eq]
    · obtain ⟨x, hx⟩ := Pru2.divisible _ ha (e 1)
      refine ⟨Submodule.Quotient.mk (pp x 0), ?_⟩
      change Submodule.Quotient.mk (pp (z.fst.val.1 • x) (z.fst.val.2 • 0)) = _
      rw [smul_zero, hx]
      rfl

instance : Nontrivial R := ⟨⟨inr m₀, 0, inr_m₀_ne_zero⟩⟩

/-- **`R = A ⋉ M` is uniform.** -/
theorem P_105_left_R : P_105.left R :=
  ⟨inferInstance, fun I J hI hJ h => inr_m₀_ne_zero (by
    have : inr m₀ ∈ I ⊓ J := ⟨inr_m₀_mem I hI, inr_m₀_mem J hJ⟩
    rwa [h, Ideal.mem_bot] at this)⟩

/-- `(2, 0)`, `(0, 2)` and `σ = (2, 2)` in `A`. -/
def a₁ : A := ⟨(2, 0), by simp [mem_A, show (2 : ZMod 2) = 0 from rfl]⟩
def a₂ : A := ⟨(0, 2), by simp [mem_A, show (2 : ZMod 2) = 0 from rfl]⟩

/-- `s = ((2, 2), 0)`. -/
def s : R := inl (a₁ + a₂)

/-- `T = R[1/s]`. -/
abbrev T : Type := Localization.Away s

theorem inl_ne_zero_T {a : A} (ha : ∀ n : ℕ, (a₁ + a₂) ^ n * a ≠ 0) :
    algebraMap R T (inl a) ≠ 0 := by
  rw [Ne, IsLocalization.map_eq_zero_iff (Submonoid.powers s)]
  rintro ⟨⟨_, n, rfl⟩, h⟩
  refine ha n ?_
  simpa [s, ← inl_pow, ← inl_mul] using congrArg TrivSqZeroExt.fst h

theorem pow_mul_a₁ (n : ℕ) : (((a₁ + a₂) ^ n * a₁ : A) : ℤ × ℤ).1 = 2 ^ n * 2 := by
  simp [a₁, a₂]

theorem pow_mul_a₂ (n : ℕ) : (((a₁ + a₂) ^ n * a₂ : A) : ℤ × ℤ).2 = 2 ^ n * 2 := by
  simp [a₁, a₂]

theorem ne_zero_a₁ : algebraMap R T (inl a₁) ≠ 0 := inl_ne_zero_T fun n h => by
  have := pow_mul_a₁ n
  rw [h] at this
  simp at this

theorem ne_zero_a₂ : algebraMap R T (inl a₂) ≠ 0 := inl_ne_zero_T fun n h => by
  have := pow_mul_a₂ n
  rw [h] at this
  simp at this

theorem a₁_mul_a₂ : a₁ * a₂ = 0 := by
  apply Subtype.ext; simp [a₁, a₂]

/-- **`T = R[1/s]` is not uniform**: `T (2,0)` and `T (0,2)` are nonzero and meet in `0`. -/
theorem not_P_105_left_T : ¬ P_105.left T := by
  rintro ⟨-, h⟩
  set x := algebraMap R T (inl a₁)
  set y := algebraMap R T (inl a₂)
  have hxy : x * y = 0 := by
    rw [← map_mul, ← inl_mul, a₁_mul_a₂, inl_zero, map_zero]
  have hu : IsUnit (x + y) := by
    rw [← map_add, ← inl_add]
    exact IsLocalization.map_units T (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)
  refine h (Ideal.span {x}) (Ideal.span {y}) (by simpa using ne_zero_a₁)
    (by simpa using ne_zero_a₂) (eq_bot_iff.mpr fun z hz => ?_)
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Ideal.mem_span_singleton'.mp hz.1)
    (Ideal.mem_span_singleton'.mp hz.2)
  rw [Ideal.mem_bot]
  have h1 : c * x * y = 0 := by rw [mul_assoc, hxy, mul_zero]
  have h2 : c * x * x = 0 := by rw [← hd, mul_assoc, mul_comm y, hxy, mul_zero]
  have : c * x * (x + y) = 0 := by rw [mul_add, h1, h2, add_zero]
  exact (hu.mul_left_eq_zero).mp this

theorem localizationOf : LocalizationOf T R := ⟨Submonoid.powers s, ⟨RingEquiv.refl _⟩⟩

end R_100173

end DartLean
