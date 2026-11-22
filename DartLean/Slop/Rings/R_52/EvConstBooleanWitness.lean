module

public import DartLean.Slop.Rings.R_52.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.RingTheory.Finiteness.Prod
public import DartLean.Slop.Rings.R_57.ULift

@[expose] public section

universe u

namespace DartLean

/-! # The Boolean ring of eventually-constant `𝔽₂`-sequences, in any universe

`EvConstBW ⊆ ∏_ℕ 𝔽₂` (a subring of `BooleanWitness`) is DART's `RING_000052` (`R_52`, the countably
infinite Boolean ring), rebuilt in `Type u` so it can witness universe-sensitive properties:
`EvConstBW.ringEquivR_52 : EvConstBW.{u} ≃+* ULift.{u} R_52`.  The four failures below are
transported to `R_52` at the end of the file.

It is Boolean, so every stalk is `𝔽₂` (`isField_localizationAtPrime_of_boolean`), and it is the
standard `MP_11` witness for the **injectivity family**.  Everything comes from one observation:
the indicator of the even numbers is not eventually constant (`not_isEvenIndicator`).  With the
ideals `oddZero` (vanish at odd places) and `evenZero` (vanish at even places), which meet in `0`
and whose annihilators consist of eventually-zero sequences:

* not self-injective (`not_P_80_evConstBW`): `x ↦ x · χ_even` on the eventually-zero sequences
  has no extension to the whole ring;
* not Ikeda–Nakayama (`not_P_106_evConstBW`): `ann(oddZero ∩ evenZero) = R ≠ ann(oddZero) + ann(evenZero)`;
* not CS (`not_P_110_evConstBW`): `oddZero` is essential in no direct summand;
* not FPF (`not_P_79_evConstBW`): `R/oddZero × R/evenZero` is finitely generated and faithful but
  every map from its powers to `R` lands in the eventually-zero sequences.
-/

/-- The eventually-constant sequences in `BooleanWitness = ULift (ℕ → 𝔽₂)`. -/
def evConstBW : Subring BooleanWitness.{u} where
  carrier := {f | ∃ N, ∀ n ≥ N, f.down n = f.down N}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change f.down n + g.down n = f.down (max N M) + g.down (max N M)
    rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), hN _ (le_max_left _ _),
      hM _ (le_max_right _ _)]
  mul_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change f.down n * g.down n = f.down (max N M) * g.down (max N M)
    rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), hN _ (le_max_left _ _),
      hM _ (le_max_right _ _)]
  neg_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, fun n hn => by change -f.down n = -f.down N; rw [hN n hn]⟩

/-- `R_52` in `Type u`: eventually-constant `𝔽₂`-sequences. -/
abbrev EvConstBW : Type u := ↥evConstBW.{u}

namespace EvConstBW

/-- The `n`-th coordinate. -/
def c (x : EvConstBW.{u}) (n : ℕ) : ZMod 2 := x.val.down n

@[simp] theorem c_add (x y : EvConstBW.{u}) (n : ℕ) : c (x + y) n = c x n + c y n := rfl
@[simp] theorem c_mul (x y : EvConstBW.{u}) (n : ℕ) : c (x * y) n = c x n * c y n := rfl
@[simp] theorem c_one (n : ℕ) : c (1 : EvConstBW.{u}) n = 1 := rfl
@[simp] theorem c_zero (n : ℕ) : c (0 : EvConstBW.{u}) n = 0 := rfl

theorem ext {x y : EvConstBW.{u}} (h : ∀ n, c x n = c y n) : x = y :=
  Subtype.ext (ULift.ext (funext h))

theorem evConst (x : EvConstBW.{u}) : ∃ N, ∀ n ≥ N, c x n = c x N := x.property

theorem boolean (x : EvConstBW.{u}) : x * x = x := ext fun _ => DartLean.ZMod.two_mul_self _

instance : Nontrivial EvConstBW.{u} :=
  ⟨⟨0, 1, fun h => by simpa using congrArg (fun x => c x 0) h⟩⟩

/-- The coordinate idempotent `eₙ`. -/
def e (n : ℕ) : EvConstBW.{u} :=
  ⟨ULift.up fun m => if m = n then (1 : ZMod 2) else 0, n + 1, fun m hm => by
    change (if m = n then (1 : ZMod 2) else 0) = if n + 1 = n then 1 else 0
    simp only [show m ≠ n by omega, show n + 1 ≠ n by omega, ite_false]⟩

theorem c_e (n m : ℕ) : c (e.{u} n) m = if m = n then 1 else 0 := rfl

theorem c_e_self (n : ℕ) : c (e.{u} n) n = 1 := by simp [c_e]

theorem e_ne_zero (n : ℕ) : e.{u} n ≠ 0 := fun h => by
  simpa [c_e_self] using congrArg (fun x => c x n) h

/-- **The indicator of the evens is not eventually constant.** -/
theorem not_isEvenIndicator (x : EvConstBW.{u}) :
    ¬ ((∀ k, c x (2 * k) = 1) ∧ ∀ k, c x (2 * k + 1) = 0) := by
  rintro ⟨h1, h0⟩
  obtain ⟨N, hN⟩ := evConst x
  have := (hN (2 * N) (by omega)).trans (hN (2 * N + 1) (by omega)).symm
  rw [h1, h0] at this
  exact one_ne_zero this

/-- Vanishing at every even place forces eventual vanishing. -/
theorem eventually_zero_of_even {x : EvConstBW.{u}} (h : ∀ k, c x (2 * k) = 0) :
    ∃ N, ∀ n ≥ N, c x n = 0 := by
  obtain ⟨N, hN⟩ := evConst x
  exact ⟨N, fun n hn => by rw [hN n hn, ← hN (2 * N) (by omega), h]⟩

/-- Vanishing at every odd place forces eventual vanishing. -/
theorem eventually_zero_of_odd {x : EvConstBW.{u}} (h : ∀ k, c x (2 * k + 1) = 0) :
    ∃ N, ∀ n ≥ N, c x n = 0 := by
  obtain ⟨N, hN⟩ := evConst x
  exact ⟨N, fun n hn => by rw [hN n hn, ← hN (2 * N + 1) (by omega), h]⟩

/-- The ideal of sequences vanishing at every odd place. -/
def oddZero : Ideal EvConstBW.{u} where
  carrier := {x | ∀ k, c x (2 * k + 1) = 0}
  add_mem' hx hy k := by simp [hx k, hy k]
  zero_mem' k := rfl
  smul_mem' a x hx k := by simp [smul_eq_mul, hx k]

/-- The ideal of sequences vanishing at every even place. -/
def evenZero : Ideal EvConstBW.{u} where
  carrier := {x | ∀ k, c x (2 * k) = 0}
  add_mem' hx hy k := by simp [hx k, hy k]
  zero_mem' k := rfl
  smul_mem' a x hx k := by simp [smul_eq_mul, hx k]

theorem mem_oddZero {x : EvConstBW.{u}} : x ∈ oddZero ↔ ∀ k, c x (2 * k + 1) = 0 := Iff.rfl
theorem mem_evenZero {x : EvConstBW.{u}} : x ∈ evenZero ↔ ∀ k, c x (2 * k) = 0 := Iff.rfl

theorem e_even_mem (k : ℕ) : e.{u} (2 * k) ∈ oddZero := fun j => by rw [c_e]; simp; omega
theorem e_odd_mem (k : ℕ) : e.{u} (2 * k + 1) ∈ evenZero := fun j => by rw [c_e]; simp; omega

theorem oddZero_inf_evenZero : (oddZero.{u} ⊓ evenZero) = ⊥ := by
  refine le_bot_iff.mp fun x ⟨h1, h2⟩ => (Ideal.mem_bot).mpr (ext fun n => ?_)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact h2 k
  · exact h1 k

/-- Anything killing `oddZero` vanishes at the even places. -/
theorem ann_oddZero {b : EvConstBW.{u}} (h : ∀ x ∈ oddZero.{u}, x * b = 0) (k : ℕ) :
    c b (2 * k) = 0 := by
  have := congrArg (fun y => c y (2 * k)) (h _ (e_even_mem k))
  simpa [c_e_self] using this

/-- Anything killing `evenZero` vanishes at the odd places. -/
theorem ann_evenZero {b : EvConstBW.{u}} (h : ∀ x ∈ evenZero.{u}, x * b = 0) (k : ℕ) :
    c b (2 * k + 1) = 0 := by
  have := congrArg (fun y => c y (2 * k + 1)) (h _ (e_odd_mem k))
  simpa [c_e_self] using this

/-- `1` is not a sum of an annihilator of `oddZero` and one of `evenZero`. -/
theorem one_ne_ann_add_ann {b d : EvConstBW.{u}} (hb : ∀ x ∈ oddZero.{u}, x * b = 0)
    (hd : ∀ x ∈ evenZero.{u}, x * d = 0) : (1 : EvConstBW.{u}) ≠ b + d := by
  intro h
  obtain ⟨N, hN⟩ := eventually_zero_of_even (ann_oddZero hb)
  obtain ⟨M, hM⟩ := eventually_zero_of_odd (ann_evenZero hd)
  have := congrArg (fun y => c y (max N M)) h
  simp only [c_one, c_add, hN _ (le_max_left _ _), hM _ (le_max_right _ _), add_zero] at this
  exact one_ne_zero this

/-! ### The four failures -/

/-- **Not Ikeda–Nakayama.** -/
theorem not_P_106 : ¬ P_106.left EvConstBW.{u} := by
  intro h
  obtain ⟨b, d, hb, hd, hbd⟩ := (h oddZero evenZero 1).mp fun x hx => by
    rw [oddZero_inf_evenZero, Ideal.mem_bot] at hx; simp [hx]
  exact one_ne_ann_add_ann hb hd hbd

/-- The eventually-zero sequences. -/
def evZero : Ideal EvConstBW.{u} where
  carrier := {x | ∃ N, ∀ n ≥ N, c x n = 0}
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' a x := by
    rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [smul_eq_mul, hN n hn]⟩

/-- The even indicator times an eventually-zero sequence, as an element of the ring. -/
def evenPart (x : evZero.{u}) : EvConstBW.{u} :=
  ⟨ULift.up fun n => c x.val n * (if Even n then 1 else 0), by
    obtain ⟨N, hN⟩ := x.property
    exact ⟨N, fun n hn => by
      change c x.val n * _ = c x.val N * _
      rw [hN n hn, hN N le_rfl, zero_mul, zero_mul]⟩⟩

theorem c_evenPart (x : evZero.{u}) (n : ℕ) :
    c (evenPart x) n = c x.val n * (if Even n then 1 else 0) := rfl

/-- `x ↦ x · χ_even` on the eventually-zero ideal. -/
def evenPartₗ : evZero.{u} →ₗ[EvConstBW.{u}] EvConstBW.{u} where
  toFun := evenPart
  map_add' x y := ext fun n => by
    simp only [c_evenPart, Submodule.coe_add, c_add]; ring
  map_smul' r x := ext fun n => by
    simp only [c_evenPart, Submodule.coe_smul, smul_eq_mul, c_mul, RingHom.id_apply]; ring

theorem evenPartₗ_apply (x : evZero.{u}) : evenPartₗ x = evenPart x := rfl

theorem e_mem_evZero (n : ℕ) : e.{u} n ∈ evZero := ⟨n + 1, fun m hm => by rw [c_e]; simp; omega⟩

/-- **Not self-injective**: by Baer's criterion, `evenPartₗ` would extend to multiplication by some
`r`, and then `r` would be the indicator of the evens. -/
theorem not_P_80 : ¬ P_80.left EvConstBW.{u} := by
  intro h
  obtain ⟨g, hg⟩ := Module.Baer.of_injective h evZero evenPartₗ
  have hc : ∀ n, c (g 1) n = if Even n then 1 else 0 := by
    intro n
    have h1 := hg (e n) (e_mem_evZero n)
    have h2 : g (e n) = e n * g 1 := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    have := congrArg (fun y => c y n) (h2.symm.trans h1)
    simp only [evenPartₗ_apply, c_evenPart, c_mul, c_e_self, one_mul] at this
    exact this
  exact not_isEvenIndicator (g 1) ⟨fun k => by rw [hc]; simp, fun k => by rw [hc]; simp⟩

/-- **Not CS**: `oddZero` is essential in no direct summand. -/
theorem not_P_110 : ¬ P_110.left EvConstBW.{u} := by
  intro h
  have hne : oddZero.{u} ≠ ⊥ := fun h0 => e_ne_zero (2 * 0) (by
    simpa [h0] using e_even_mem.{u} 0)
  obtain ⟨D, ⟨D', hDD'⟩, hle, hess⟩ := h oddZero hne
  obtain ⟨d, hd, d', hd', hdd'⟩ := Submodule.mem_sup.mp
    (hDD'.sup_eq_top ▸ Submodule.mem_top (x := (1 : EvConstBW.{u})))
  -- `x ∈ D` forces `x = x * d`.
  have hproj : ∀ x ∈ D, x * d = x := by
    intro x hx
    have hx' : x * d' = 0 := by
      have hmem : x * d' ∈ D ⊓ D' := ⟨D.mul_mem_right d' hx, D'.mul_mem_left x hd'⟩
      rwa [hDD'.inf_eq_bot, Ideal.mem_bot] at hmem
    calc x * d = x * d + x * d' := by rw [hx', add_zero]
      _ = x := by rw [← mul_add, hdd', mul_one]
  have hev : ∀ k, c d (2 * k) = 1 := fun k => by
    have := congrArg (fun y => c y (2 * k)) (hproj _ (hle (e_even_mem k)))
    simpa [c_e_self] using this
  obtain ⟨N, hN⟩ := evConst d
  have hodd : c d (2 * N + 1) = 1 := by rw [hN _ (by omega), ← hN (2 * N) (by omega), hev]
  have hmemD : e.{u} (2 * N + 1) ∈ D := by
    have : e.{u} (2 * N + 1) * d = e (2 * N + 1) := ext fun n => by
      rw [c_mul, c_e]; split_ifs with hn <;> simp [hn, hodd]
    rw [← this]; exact D.mul_mem_left _ hd
  refine hess (Ideal.span {e (2 * N + 1)}) ((Ideal.span_singleton_le_iff_mem _).mpr hmemD)
    (fun h0 => e_ne_zero (2 * N + 1) (by simpa using h0)) (le_bot_iff.mp fun y ⟨hy1, hy2⟩ => ?_)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy2
  refine (Ideal.mem_bot).mpr (ext fun n => ?_)
  rw [c_mul, c_e]
  split_ifs with hn
  · subst hn
    have := hy1 N
    rw [c_mul, c_e_self, mul_one] at this
    simp [this]
  · simp

/-- **Not FPF**: `M = R/oddZero × R/evenZero` is finitely generated and faithful, but every linear
map `Mⁿ → R` takes values in `ann(oddZero) + ann(evenZero)`, which misses `1`. -/
theorem not_P_79 : ¬ P_79.left EvConstBW.{u} := by
  intro h
  let M := (EvConstBW.{u} ⧸ oddZero.{u}) × (EvConstBW.{u} ⧸ evenZero.{u})
  have hfaith : FaithfulSMul EvConstBW.{u} M := ⟨fun {r s} hrs => by
    have := hrs (Submodule.Quotient.mk 1, Submodule.Quotient.mk 1)
    have e1 := congrArg Prod.fst this
    have e2 := congrArg Prod.snd this
    change r • (Submodule.Quotient.mk 1 : EvConstBW.{u} ⧸ oddZero.{u}) =
      s • Submodule.Quotient.mk 1 at e1
    change r • (Submodule.Quotient.mk 1 : EvConstBW.{u} ⧸ evenZero.{u}) =
      s • Submodule.Quotient.mk 1 at e2
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at e1 e2
    have h1 := (Submodule.Quotient.eq _).mp e1
    have h2 := (Submodule.Quotient.eq _).mp e2
    have : r - s ∈ oddZero.{u} ⊓ evenZero := ⟨h1, h2⟩
    rw [oddZero_inf_evenZero, Ideal.mem_bot] at this
    exact sub_eq_zero.mp this⟩
  have hQ : ∀ I : Ideal EvConstBW.{u}, Module.Finite EvConstBW.{u} (EvConstBW.{u} ⧸ I) := fun I =>
    Module.Finite.of_surjective (Submodule.mkQ I) (Submodule.mkQ_surjective _)
  have hfin : Module.Finite EvConstBW.{u} M := by
    have := hQ oddZero; have := hQ evenZero; exact Module.Finite.prod
  obtain ⟨n, f, hf⟩ := h M hfin hfaith
  obtain ⟨v, hv⟩ := hf 1
  let v₁ : Fin n → M := fun i => ((v i).1, 0)
  let v₂ : Fin n → M := fun i => (0, (v i).2)
  have hv12 : v = v₁ + v₂ := funext fun i => Prod.ext (by simp [v₁, v₂]) (by simp [v₁, v₂])
  have kill : ∀ (I : Ideal EvConstBW.{u}) (x : EvConstBW.{u}), x ∈ I →
      ∀ a : EvConstBW.{u} ⧸ I, x • a = 0 := by
    intro I x hx a
    induction a using Submodule.Quotient.induction_on with
    | H r => rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact
        I.mul_mem_right r hx
  have h1 : ∀ x ∈ oddZero.{u}, x * f v₁ = 0 := fun x hx => by
    rw [← smul_eq_mul, ← LinearMap.map_smul]
    convert f.map_zero using 2
    exact funext fun i => Prod.ext (kill _ x hx _) (smul_zero x)
  have h2 : ∀ x ∈ evenZero.{u}, x * f v₂ = 0 := fun x hx => by
    rw [← smul_eq_mul, ← LinearMap.map_smul]
    convert f.map_zero using 2
    exact funext fun i => Prod.ext (smul_zero x) (kill _ x hx _)
  exact one_ne_ann_add_ann h1 h2 (by rw [← hv, hv12, map_add])

/-! ### `EvConstBW` is `R_52` -/

/-- `EvConstBW.{u}` is `ULift.{u} R_52`: both are the eventually-constant sequences `ℕ → 𝔽₂`. -/
def ringEquivR_52 : EvConstBW.{u} ≃+* ULift.{u} R_52 where
  toFun x := ULift.up ⟨x.val.down, by obtain ⟨N, hN⟩ := x.property; exact ⟨_, N, hN⟩⟩
  invFun y := ⟨ULift.up y.down.val, by
    obtain ⟨c, N, h⟩ := y.down.property
    exact ⟨N, fun n hn => (h n hn).trans (h N le_rfl).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `EvConstBW.{0} ≃+* R_52`. -/
def ringEquivR_52₀ : EvConstBW.{0} ≃+* R_52 := ringEquivR_52.trans ULift.ringEquiv

end EvConstBW

/-! ### The four failures for `R_52` -/

@[dart_ring_property]
theorem not_P_106_left_R_52 : ¬ P_106.left R_52 := fun h =>
  EvConstBW.not_P_106 (P_106.well_defined EvConstBW.ringEquivR_52₀.symm h)

@[dart_ring_property]
theorem not_P_106_right_R_52 : ¬ P_106.right R_52 := fun h => not_P_106_left_R_52
  ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

@[dart_ring_property]
theorem not_P_80_left_R_52 : ¬ P_80.left R_52 := fun h =>
  EvConstBW.not_P_80 (P_80.well_defined EvConstBW.ringEquivR_52₀.symm h)

@[dart_ring_property]
theorem not_P_80_right_R_52 : ¬ P_80.right R_52 := fun h => not_P_80_left_R_52
  ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

@[dart_ring_property]
theorem not_P_110_left_R_52 : ¬ P_110.left R_52 := fun h =>
  EvConstBW.not_P_110 (P_110.well_defined EvConstBW.ringEquivR_52₀.symm h)

@[dart_ring_property]
theorem not_P_110_right_R_52 : ¬ P_110.right R_52 := fun h => not_P_110_left_R_52
  ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

@[dart_ring_property]
theorem not_P_79_left_R_52 : ¬ P_79.left R_52 := fun h =>
  EvConstBW.not_P_79 (P_79.well_defined EvConstBW.ringEquivR_52₀.symm h)

@[dart_ring_property]
theorem not_P_79_right_R_52 : ¬ P_79.right R_52 := fun h => not_P_79_left_R_52
  ((RingProperty.left_iff_right_of_isMulCommutative CommMagma.to_isCommutative).mpr h)

end DartLean
