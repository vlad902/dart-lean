module

public import DartLean.Slop.Rings.R_58.FredholmCorner
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
public import DartLean.Slop.Rings.R_58.PruferComplement

@[expose] public section

namespace DartLean

/-! # Operators all of whose polynomials have index zero (torsion stabilises, quotient divisible)

Let `D` be an endomorphism of a `k`-vector space `V` such that (`R_58.Hyp D`)
* every `p(D)`, `p ≠ 0`, has finite-dimensional kernel and cokernel and index `0`, and
* for every splitting `V = Z ⊕ Y` with `Y` `D`-invariant and the projection onto `Z` commuting
  with `D` up to finite rank, every `p(BDB|_Z)`, `p ≠ 0`, has index `0`.

(For `R_58`, a lift `D` of `σ(d₀)` has these properties by the corner lemma `R_58.hyp_of_lift`.)

* **Stabilisation** (`exists_ker_pow_succ_le`): for every irreducible `π`, the kernels `ker π(D)^n`
  stabilise.  Otherwise the `π`-divisible part `E = ⋂ₙ π(D)^n T_π` of the `π`-primary torsion is
  nonzero (finite-dimensional socle + stabilisation of `π(D)^n T_π ∩ ker π(D)`), `π(D)` maps it
  onto itself (Mittag-Leffler), it is divisible by every `r ≠ 0`, hence has a `D`-invariant
  complement (`DivisibleComplement`), and `π(D|_E)` is surjective with nonzero finite kernel:
  index `> 0`.
* `exists_ker_aeval_pow_eq`: hence `ker p(D)^n` stabilises for every `p ≠ 0` (coprime induction).
* **Divisibility** (`exists_sub_mem_ker`): every `v` is congruent to some `p(D) w` modulo the
  torsion, i.e. `V / T` is divisible by every `p ≠ 0`. -/

namespace R_58

open LinearMap Submodule Polynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The standing hypotheses on `D`. -/
structure Hyp (D : Module.End k V) : Prop where
  fin : ∀ p : k[X], p ≠ 0 → FiniteDimensional k (ker (aeval D p))
  cofin : ∀ p : k[X], p ≠ 0 → FiniteDimensional k (V ⧸ range (aeval D p))
  index : ∀ p : k[X], p ≠ 0 → (aeval D p).index = 0
  corner : ∀ (Z Y : Submodule k V) (h : IsCompl Z Y), (∀ y ∈ Y, D y ∈ Y) →
    (Z.projection Y h * D - D * Z.projection Y h).HasFiniteRange →
    ∀ p : k[X], p ≠ 0 → (aeval (R_58.corner h D) p).index = 0

variable {D : Module.End k V}

/-- The projection onto `Z` along `Y` commutes with `D` if both are `D`-invariant. -/
theorem projection_mul_comm {Z Y : Submodule k V} (h : IsCompl Z Y) (hY : ∀ y ∈ Y, D y ∈ Y)
    (hZ : ∀ z ∈ Z, D z ∈ Z) : Z.projection Y h * D = D * Z.projection Y h := by
  refine LinearMap.ext fun v => ?_
  have hv := projection_add_projection_eq_self h v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  conv_lhs => rw [← hv, map_add, map_add]
  rw [projection_apply_of_mem_left h (hZ _ (projection_apply_mem _ _)),
    projection_apply_of_mem_right h (hY _ (projection_apply_mem _ _)), add_zero]

theorem Hyp.corner_of_invariant (hD : Hyp D) (Z Y : Submodule k V) (h : IsCompl Z Y)
    (hY : ∀ y ∈ Y, D y ∈ Y) (hZ : ∀ z ∈ Z, D z ∈ Z) (p : k[X]) (hp : p ≠ 0) :
    (aeval (R_58.corner h D) p).index = 0 := by
  refine hD.corner Z Y h hY ?_ p hp
  rw [projection_mul_comm h hY hZ, sub_self]
  exact LinearMap.HasFiniteRange.zero

/-- An antitone sequence of subspaces inside a finite-dimensional one stabilises. -/
theorem antitone_stabilizes {A : ℕ → Submodule k V} (hA : Antitone A)
    [FiniteDimensional k (A 0)] : ∃ N, ∀ n, N ≤ n → A n = A N := by
  classical
  have hfin : ∀ n, FiniteDimensional k (A n) := fun n =>
    Submodule.finiteDimensional_of_le (hA (Nat.zero_le n))
  have hex : ∃ v, ∃ n, Module.finrank k (A n) = v := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, fun n hn => ?_⟩
  have := hfin N
  refine Submodule.eq_of_le_of_finrank_eq (hA hn) ?_
  have h1 : Module.finrank k (A n) ≤ Module.finrank k (A N) := Submodule.finrank_mono (hA hn)
  have h2 : Module.finrank k (A N) ≤ Module.finrank k (A n) := by
    rw [hN]
    exact Nat.find_min' hex ⟨n, rfl⟩
  exact le_antisymm h1 h2

/-- If `f` has finite-dimensional kernel and cokernel, index `0`, and `ker f ⊓ range f = ⊥`, then
`ker f ⊔ range f = ⊤`. -/
theorem sup_ker_range_eq_top {f : Module.End k V} [FiniteDimensional k (ker f)]
    [FiniteDimensional k (V ⧸ range f)] (h0 : f.index = 0) (hd : ker f ⊓ range f = ⊥) :
    ker f ⊔ range f = ⊤ := by
  set φ : ker f →ₗ[k] V ⧸ range f := (range f).mkQ ∘ₗ (ker f).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (x : V) ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp hx
    have : (x : V) ∈ ker f ⊓ range f := ⟨x.property, hx'⟩
    rw [hd] at this
    exact Subtype.ext ((Submodule.mem_bot k).mp this)
  have hrank : Module.finrank k (ker f) = Module.finrank k (V ⧸ range f) := by
    rw [index_eq_finrank_sub] at h0
    omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨x, hx⟩ := hsurj ((range f).mkQ v)
  have : v - x ∈ range f := by
    rw [← Submodule.Quotient.eq]
    exact hx.symm
  rw [show v = x + (v - x) by abel]
  exact Submodule.add_mem_sup x.property this

section StepA

variable (hD : Hyp D) {π : k[X]} (hπ : Irreducible π)
include hD hπ

/-- For irreducible `π`, the kernels of the powers of `π(D)` stabilise. -/
theorem exists_ker_pow_succ_le :
    ∃ m, ker (aeval D π ^ (m + 1)) ≤ ker (aeval D π ^ m) := by
  by_contra hK
  push Not at hK
  have hπ0 : π ≠ 0 := hπ.ne_zero
  set πD := aeval D π with hπD
  have hpow : ∀ n, πD ^ n = aeval D (π ^ n) := fun n => (map_pow _ _ _).symm
  have hK1fin : FiniteDimensional k (ker πD) := hD.fin π hπ0
  -- commuting with `D`
  have hcommD : ∀ (p : k[X]) (x : V), aeval D p (D x) = D (aeval D p x) := fun p x => by
    have := DartLean.R_58.aeval_comm D p X x
    simpa using this
  -- the `π`-primary torsion
  let T : Submodule k V :=
    { carrier := {x | ∃ n, (πD ^ n) x = 0}
      add_mem' := fun {a b} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by
        have e1 : (πD ^ (n + m)) a = 0 := by
          rw [add_comm, pow_add, mul_apply_eq_comp, hn, map_zero]
        have e2 : (πD ^ (n + m)) b = 0 := by
          rw [pow_add, mul_apply_eq_comp, hm, map_zero]
        rw [map_add, e1, e2, add_zero]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c x ⟨n, hn⟩ => ⟨n, by rw [map_smul, hn, smul_zero]⟩ }
  have hTπ : ∀ x ∈ T, πD x ∈ T := fun x ⟨n, hn⟩ => ⟨n, by
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hn, map_zero]⟩
  have hTD : ∀ x ∈ T, D x ∈ T := fun x ⟨n, hn⟩ => ⟨n, by
    rw [hpow, hcommD, ← hpow, hn, map_zero]⟩
  set M : ℕ → Submodule k V := fun n => T.map (πD ^ n) with hM
  have hMmono : Antitone M := by
    refine antitone_nat_of_succ_le fun n => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨πD x, hTπ x hx, by rw [pow_succ, mul_apply_eq_comp]⟩
  have hMD : ∀ n, ∀ x ∈ M n, D x ∈ M n := fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨D x, hTD x hx, by rw [hpow, hcommD]⟩
  set A : ℕ → Submodule k V := fun n => M n ⊓ ker πD with hA
  have hAanti : Antitone A := fun a b hab => inf_le_inf_right _ (hMmono hab)
  have hA0 : FiniteDimensional k (A 0) := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨N, hN⟩ := antitone_stabilizes hAanti
  -- `A N ≠ ⊥`
  obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.not_le_iff_exists.mp (hK N)
  have hx1' : (πD ^ (N + 1)) x = 0 := hx1
  have hy : (πD ^ N) x ∈ A N := by
    refine ⟨⟨x, ⟨N + 1, hx1'⟩, rfl⟩, ?_⟩
    change πD ((πD ^ N) x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact hx1'
  have hy0 : (πD ^ N) x ≠ 0 := hx0
  set x₀ := (πD ^ N) x
  -- the divisible part
  let E : Submodule k V := ⨅ n, M n
  have hmemE : ∀ y, y ∈ E ↔ ∀ n, y ∈ M n := fun y => Submodule.mem_iInf _
  have hx₀E : x₀ ∈ E := by
    rw [hmemE]
    intro n
    rcases le_total n N with h | h
    · exact hMmono h hy.1
    · rw [← hN n h] at hy
      exact hy.1
  have hED : ∀ y ∈ E, D y ∈ E := fun y hy => by
    rw [hmemE] at hy ⊢
    exact fun n => hMD n y (hy n)
  -- Mittag-Leffler: `π(D)` maps `E` onto `E`
  have hsurj : ∀ y ∈ E, ∃ z ∈ E, πD z = y := by
    intro y hyE
    rw [hmemE] at hyE
    have hF : ∀ n, ∃ z ∈ M n, πD z = y := fun n => by
      obtain ⟨u, hu, hu'⟩ := hyE (n + 1)
      refine ⟨(πD ^ n) u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hu', ← mul_apply_eq_comp, ← pow_succ']
    obtain ⟨z, hzM, hzy⟩ := hF N
    refine ⟨z, (hmemE z).mpr fun n => ?_, hzy⟩
    rcases le_total n N with h | h
    · exact hMmono h hzM
    · obtain ⟨z', hz'M, hz'y⟩ := hF n
      have hdiff : z - z' ∈ A n := by
        rw [hN n h]
        refine ⟨(M N).sub_mem hzM (hMmono h hz'M), ?_⟩
        change πD (z - z') = 0
        rw [map_sub, hzy, hz'y, sub_self]
      rw [show z = z' + (z - z') by abel]
      exact (M n).add_mem hz'M hdiff.1
  -- divisibility by every `r ≠ 0`
  have hEpoly : ∀ (p : k[X]) (y : V), y ∈ E → aeval D p y ∈ E := fun p y hy =>
    DivisibleComplement.aeval_mem_of_invariant hED p hy
  have hdiv : ∀ r : k[X], r ≠ 0 → ∀ y ∈ E, ∃ z ∈ E, aeval D r z = y := by
    intro r hr y hyE
    obtain ⟨a, q, hπq, rfl⟩ := WfDvdMonoid.max_power_factor hr hπ
    -- divide by `π ^ a`
    have hpowsurj : ∀ (a : ℕ) (y : V), y ∈ E → ∃ z ∈ E, (πD ^ a) z = y := by
      intro a
      induction a with
      | zero => exact fun y hy => ⟨y, hy, by simp⟩
      | succ a ih =>
        intro y hy
        obtain ⟨z₁, hz₁, rfl⟩ := hsurj y hy
        obtain ⟨z, hz, rfl⟩ := ih z₁ hz₁
        exact ⟨z, hz, by rw [pow_succ', mul_apply_eq_comp]⟩
    obtain ⟨y₁, hy₁E, hy₁⟩ := hpowsurj a y hyE
    -- divide by `q`, coprime to `π`
    have hy₁T : y₁ ∈ T := by
      have := ((hmemE y₁).mp hy₁E 0)
      obtain ⟨u, hu, hu'⟩ := this
      rw [pow_zero, one_apply_eq_self] at hu'
      exact hu' ▸ hu
    obtain ⟨j, hj⟩ := hy₁T
    have hcop : IsCoprime q (π ^ j) :=
      ((hπ.coprime_iff_not_dvd).mpr hπq).symm.pow_right
    obtain ⟨u, w, huw⟩ := hcop
    refine ⟨aeval D u y₁, hEpoly u y₁ hy₁E, ?_⟩
    rw [DartLean.R_58.aeval_mul_apply, map_pow, DartLean.R_58.aeval_comm D q u, ← DartLean.R_58.aeval_mul_apply]
    have h1 : aeval D (u * q) y₁ = y₁ := by
      have : aeval D (u * q + w * π ^ j) y₁ = aeval D (1 : k[X]) y₁ := by rw [huw]
      rw [map_add, map_one, LinearMap.add_apply, one_apply_eq_self, DartLean.R_58.aeval_mul_apply D w,
        map_pow, ← hπD, hj, map_zero, add_zero] at this
      exact this
    rw [h1, ← hπD, hy₁]
  -- an invariant complement and the corner
  obtain ⟨Y, hEY, hYD⟩ := DivisibleComplement.exists_isCompl_invariant hED hdiv
  have hidx := hD.corner_of_invariant E Y hEY hYD hED π hπ0
  set g := aeval (R_58.corner hEY D) π
  have hg : ∀ z : E, (g z : V) = πD z := fun z => by
    rw [← R_58.aeval_corner hEY hYD π z, ← hπD,
      projectionOnto_apply_of_mem_left hEY (hEpoly π z z.property)]
  have hgsurj : Function.Surjective g := by
    intro y
    obtain ⟨z, hzE, hz⟩ := hsurj y y.property
    exact ⟨⟨z, hzE⟩, Subtype.ext (by rw [hg]; exact hz)⟩
  have hkerfin : FiniteDimensional k (ker g) := by
    have hle : (ker g).map E.subtype ≤ ker πD := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_ker, Submodule.subtype_apply, ← hg, mem_ker.mp hz, Submodule.coe_zero]
    have : FiniteDimensional k ((ker g).map E.subtype) := Submodule.finiteDimensional_of_le hle
    exact Module.Finite.equiv ((ker g).equivMapOfInjective E.subtype E.injective_subtype).symm
  have hkerne : (⟨x₀, hx₀E⟩ : E) ∈ ker g := by
    rw [mem_ker]
    exact Subtype.ext (by rw [hg]; exact hy.2)
  have hpos : 0 < Module.finrank k (ker g) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨_, hkerne⟩, fun h => hy0 (congrArg (fun z : ker g => ((z : E) : V)) h)⟩
  rw [index_of_surjective hgsurj] at hidx
  omega

end StepA

/-- `ker p(D)^n` stabilises for every `p ≠ 0` (from `exists_ker_pow_succ_le` by coprime induction).
-/
theorem exists_ker_aeval_pow_eq (hD : Hyp D) (p : k[X]) (hp : p ≠ 0) :
    ∃ m, ∀ n, m ≤ n → ker (aeval D (p ^ n)) = ker (aeval D (p ^ m)) := by
  induction p using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hp
  | h1 hu =>
    refine ⟨0, fun n _ => ?_⟩
    have hun : IsUnit (aeval D (_ ^ n)) := (hu.pow n).map (aeval D)
    rw [pow_zero, map_one, LinearMap.ker_eq_bot.mpr
      ((Module.End.isUnit_iff _).mp hun).injective]
    exact (LinearMap.ker_eq_bot.mpr Function.injective_id).symm
  | hpr i hπ =>
    rename_i π
    obtain ⟨m₀, hm₀⟩ := exists_ker_pow_succ_le hD hπ.irreducible
    have hconst := Module.End.ker_pow_constant (f := aeval D π) (k := m₀)
      (le_antisymm (by rw [pow_succ']; exact LinearMap.ker_le_ker_comp _ _) hm₀)
    have hall : ∀ n, m₀ ≤ n → ker (aeval D π ^ n) = ker (aeval D π ^ m₀) := fun n hn => by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (hconst c).symm
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨0, fun n _ => ?_⟩
      simp
    · refine ⟨m₀, fun n hn => ?_⟩
      rw [← pow_mul, ← pow_mul, map_pow, map_pow, hall _ (le_trans hn (Nat.le_mul_of_pos_left n hi)),
        hall _ (Nat.le_mul_of_pos_left m₀ hi)]
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx : x ≠ 0 := left_ne_zero_of_mul hp
    have hy : y ≠ 0 := right_ne_zero_of_mul hp
    obtain ⟨mx, hmx⟩ := ihx hx
    obtain ⟨my, hmy⟩ := ihy hy
    have hcop : IsCoprime x y := hxy.isCoprime
    have hsplit : ∀ n, ker (aeval D ((x * y) ^ n)) =
        ker (aeval D (x ^ n)) ⊔ ker (aeval D (y ^ n)) := fun n => by
      rw [mul_pow, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ (hcop.pow)]
    refine ⟨max mx my, fun n hn => ?_⟩
    rw [hsplit, hsplit, hmx n (le_of_max_le_left hn), hmy n (le_of_max_le_right hn),
      hmx _ (le_max_left _ _), hmy _ (le_max_right _ _)]

/-- **Fitting splitting.** For `p ≠ 0` there is `M > 0` with `V = ker p(D)^M ⊕ range p(D)^M`,
and `ker p(D)^n = ker p(D)^M` for all `n ≥ M`. -/
theorem exists_isCompl_ker_range' (hD : Hyp D) {p : k[X]} (hp : p ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ IsCompl (ker (aeval D (p ^ M))) (range (aeval D (p ^ M))) ∧
      ∀ n, M ≤ n → ker (aeval D (p ^ n)) = ker (aeval D (p ^ M)) := by
  obtain ⟨m, hm⟩ := exists_ker_aeval_pow_eq hD p hp
  set f := aeval D (p ^ (m + 1)) with hf
  have hpm : p ^ (m + 1) ≠ 0 := pow_ne_zero _ hp
  have := hD.fin _ hpm
  have := hD.cofin _ hpm
  have hkerf : ker f = ker (aeval D (p ^ m)) := hm (m + 1) (Nat.le_succ m)
  have hd : ker f ⊓ range f = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxk, y, hy⟩ => ?_
    have h2 : aeval D (p ^ m) (aeval D (p ^ (m + 1)) y) = 0 := by
      rw [← hf, hy, ← mem_ker, ← hkerf]; exact hxk
    rw [← DartLean.R_58.aeval_mul_apply, ← pow_add] at h2
    have h3 : y ∈ ker f := by
      rw [hkerf, ← hm (m + (m + 1)) (by omega)]
      exact h2
    rw [← hy]
    exact h3
  refine ⟨m + 1, Nat.succ_pos m, IsCompl.of_eq hd (sup_ker_range_eq_top (hD.index _ hpm) hd),
    fun n hn => ?_⟩
  rw [hm n (by omega), hkerf]

/-- **Fitting splitting.** For `p ≠ 0` there is `M > 0` with `V = ker p(D)^M ⊕ range p(D)^M`. -/
theorem exists_isCompl_ker_range (hD : Hyp D) {p : k[X]} (hp : p ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ IsCompl (ker (aeval D (p ^ M))) (range (aeval D (p ^ M))) :=
  let ⟨M, h1, h2, _⟩ := exists_isCompl_ker_range' hD hp
  ⟨M, h1, h2⟩

/-- Every vector is congruent to some `p(D) w` modulo the torsion: there are `w` and
`m` with `p(D)^m (v − p(D) w) = 0`. -/
theorem exists_sub_mem_ker (hD : Hyp D) {p : k[X]} (hp : p ≠ 0) (v : V) :
    ∃ w : V, ∃ m : ℕ, aeval D (p ^ m) (v - aeval D p w) = 0 := by
  obtain ⟨M, hM, hc⟩ := exists_isCompl_ker_range hD hp
  have hv : v ∈ ker (aeval D (p ^ M)) ⊔ range (aeval D (p ^ M)) :=
    hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨s, hs, r, ⟨u, rfl⟩, hsr⟩ := Submodule.mem_sup.mp hv
  refine ⟨aeval D (p ^ (M - 1)) u, M, ?_⟩
  have : v - aeval D p (aeval D (p ^ (M - 1)) u) = s := by
    rw [← hsr, ← DartLean.R_58.aeval_mul_apply, ← pow_succ', Nat.sub_add_cancel hM]
    abel
  rw [this]
  exact hs

end R_58

end DartLean
