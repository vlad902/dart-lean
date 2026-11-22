module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_79.Def
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

namespace CommFPFQuotientInjective

/-! # A commutative classical FPF ring is self-injective

Faith–Pillay, *Classification of Commutative FPF Rings* (1990), Theorem 2.21 ((1) ⟹ (2)),
specialised to a commutative ring `A` that is its own classical quotient ring (every
non-zero-divisor is a unit).  In that case Faith's flat-epic / `Q_max` machinery collapses to an
elementwise argument inside an injective hull `E ⊇ A`, which needs no ring structure on `E`.

Write `e ∈ E` for the image of `1`, `Z = {s ∈ A | ann s essential}` (the singular ideal) and, for
`z ∈ E`, `T = (A : z) = {t | t z ∈ A e}`.

* `mem_of_isEssential_ann` (Faith–Pillay Thm 2.16): if `ann z` is essential then `z ∈ A e`.
  FPF on `A e + A z` gives `φ(e) + ψ(z) = 1` with `ψ(z) ∈ Z`, so `φ(e)` is regular, hence a unit,
  and `φ` is injective by essentiality.
* `exists_smul_eq_sub` (Faith–Pillay Lemma 2.17 with `Q' = A`): for any `χ : A e + A z → A`,
  `χ(z) e - χ(e) z` is killed by the essential ideal `T`, so lies in `Z e`; in particular
  `χ(e) ∈ T`.  FPF on `A e + A z` then gives `e = t₁ e + t₂ z` with `t₁, t₂ ∈ T`.
* `exists_isEssential_ann_mul_sub` (Faith–Pillay Lemma 2.19 / Thm 2.20(1) in this case):
  `A ⧸ Z` is von Neumann regular.  With `K` a complement of `I = ann a`, FPF on
  `A ⧸ I ⊕ A ⧸ K` gives `1 = u + v`, `u I = 0 = v K`; then `a + v` is regular, hence a unit `w⁻¹`,
  and `a - a² w = a v w ∈ Z`.
* `exists_smul_eq` (the "VNR rings are epic-final" step): with `tᵢ (1 - tᵢ bᵢ) ∈ Z`, the element
  `c = (1 - t₁ b₁)(1 - t₂ b₂)` satisfies `c e = c t₁ e + c t₂ z ∈ Z e`, so `c ∈ Z ⊆ T`, while
  `1 - c ∈ T`; hence `1 ∈ T`, i.e. `z ∈ A e`.
-/

variable {A : Type u} [CommRing A]

/-- The annihilator ideal of an element of an `A`-module. -/
def ann {N : Type*} [AddCommGroup N] [Module A N] (x : N) : Submodule A A :=
  LinearMap.ker (LinearMap.toSpanSingleton A N x)

theorem mem_ann {N : Type*} [AddCommGroup N] [Module A N] {x : N} {r : A} :
    r ∈ ann x ↔ r • x = 0 := by
  simp [ann]

theorem exists_mul_ne_zero_mem {I : Ideal A} (hI : IsEssential I) {y : A} (hy : y ≠ 0) :
    ∃ t : A, t * y ≠ 0 ∧ t * y ∈ I := by
  have hne : (Submodule.span A {y} : Ideal A) ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hy
  obtain ⟨w, ⟨hwI, hwy⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hI _ hne)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwy
  exact ⟨t, hw0, hwI⟩

theorem isEssential_ann_mul_left {s : A} (hs : IsEssential (ann (A := A) s)) (y : A) :
    IsEssential (ann (A := A) (y * s)) :=
  hs.mono fun r hr => by
    rw [mem_ann, smul_eq_mul] at hr ⊢
    rw [mul_left_comm, hr, mul_zero]

theorem isEssential_ann_add {s s' : A} (hs : IsEssential (ann (A := A) s))
    (hs' : IsEssential (ann (A := A) s')) :
    IsEssential (ann (A := A) (s + s')) :=
  (essential_inf hs hs').mono fun r hr => by
    rw [Submodule.mem_inf, mem_ann, mem_ann] at hr
    rw [mem_ann, smul_add, hr.1, hr.2, add_zero]

/-- **The pair test.**  If `y, x` generate a faithful submodule, a commutative FPF ring writes
`1 = φ(y) + ψ(x)` for linear functionals `φ, ψ` on `A y + A x`. -/
theorem exists_pair_eq_one (h79 : P_79.left A) {N : Type u} [AddCommGroup N] [Module A N]
    (y x : N) (hfaith : ∀ r : A, r • y = 0 → r • x = 0 → r = 0) :
    ∃ φ ψ : (Submodule.span A {y, x}) →ₗ[A] A,
      φ ⟨y, Submodule.subset_span (by simp)⟩ + ψ ⟨x, Submodule.subset_span (by simp)⟩ = 1 := by
  classical
  set M := Submodule.span A {y, x}
  have hy : y ∈ M := Submodule.subset_span (by simp)
  have hx : x ∈ M := Submodule.subset_span (by simp)
  have hfa : FaithfulSMul A M := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp (hfaith _ ?_ ?_)⟩
    · rw [sub_smul, sub_eq_zero]
      simpa using congrArg Subtype.val (h ⟨y, hy⟩)
    · rw [sub_smul, sub_eq_zero]
      simpa using congrArg Subtype.val (h ⟨x, hx⟩)
  have hfin : Module.Finite A M := Module.Finite.span_of_finite A (Set.toFinite _)
  obtain ⟨n, f, hf⟩ := h79 M hfin hfa
  obtain ⟨v, hv⟩ := hf 1
  have hmem : ∀ i, ∃ a b : A, a • y + b • x = (v i : N) :=
    fun i => Submodule.mem_span_pair.mp (v i).property
  choose a b hab using hmem
  refine ⟨∑ i, a i • (f ∘ₗ LinearMap.single A (fun _ => M) i),
    ∑ i, b i • (f ∘ₗ LinearMap.single A (fun _ => M) i), ?_⟩
  have hvi : ∀ i, v i = a i • (⟨y, hy⟩ : M) + b i • (⟨x, hx⟩ : M) :=
    fun i => Subtype.ext (by simp [hab i])
  rw [← hv, ← Finset.univ_sum_single v, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.coe_single]
  rw [hvi i, Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

/-- **`A ⧸ Z(A)` is von Neumann regular** for a commutative FPF ring whose non-zero-divisors are
units: every `a` has `b` with `a (1 - a b)` singular. -/
theorem exists_isEssential_ann_mul_sub
    (hcl : ∀ x : A, (∀ y : A, y * x = 0 → y = 0) → IsUnit x) (h79 : P_79.left A) (a : A) :
    ∃ b : A, IsEssential (ann (A := A) (a * (1 - a * b))) := by
  obtain ⟨K, hdisj, hess⟩ := exists_disjoint_sup_essential (ann (A := A) a)
  obtain ⟨n, s₁, z₁, s₂, z₂, hz₁, hz₂, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 (ann a) K (fun r h₁ h₂ => by
      have := hdisj.le_bot ⟨by simpa using h₁ 1, by simpa using h₂ 1⟩
      simpa using this)
  set u := ∑ i, s₁ i * z₁ i
  set v := ∑ i, s₂ i * z₂ i
  have huv : u + v = 1 := by rw [← hsum, Finset.sum_add_distrib]
  have hu : ∀ l ∈ ann a, l * u = 0 := fun l hl => by
    simp only [u, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_left_comm, hz₁ i l hl, mul_zero]
  have hv : ∀ l ∈ K, l * v = 0 := fun l hl => by
    simp only [v, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_left_comm, hz₂ i l hl, mul_zero]
  -- `a + v` is a non-zero-divisor, hence a unit.
  have hreg : ∀ y : A, y * (a + v) = 0 → y = 0 := by
    intro y hy
    by_contra hy0
    obtain ⟨t, ht0, htm⟩ := exists_mul_ne_zero_mem hess hy0
    obtain ⟨i, hi, k, hk, hik⟩ := Submodule.mem_sup.mp htm
    have h1 : i * a = 0 := by simpa [mem_ann] using hi
    have h2 : k * v = 0 := hv k hk
    have h3 : i * u = 0 := hu i hi
    have hw : (i + k) * (a + v) = 0 := by rw [hik, mul_assoc, hy, mul_zero]
    have hka : k * a = 0 := by
      linear_combination u * hw - u * h1 - u * h2 - v * h3 + a * h2 - k * a * huv
    have hk0 : k = 0 := by
      have : k ∈ ann a ⊓ K := ⟨by simpa [mem_ann] using hka, hk⟩
      simpa using hdisj.le_bot this
    have hiv : i * v = 0 := by
      linear_combination hw - h1 - h2 - hka
    have hi0 : i = 0 := by linear_combination -i * huv + h3 + hiv
    exact ht0 (by rw [← hik, hi0, hk0, add_zero])
  obtain ⟨w, hw⟩ := (hcl _ hreg).exists_right_inv
  refine ⟨w, ?_⟩
  have heq : a * (1 - a * w) = a * v * w := by linear_combination -a * hw
  rw [heq]
  refine hess.mono (sup_le (fun i hi => ?_) (fun k hk => ?_))
  · have h1 : i * a = 0 := by simpa [mem_ann] using hi
    rw [mem_ann, smul_eq_mul]
    linear_combination v * w * h1
  · rw [mem_ann, smul_eq_mul]
    linear_combination a * w * hv k hk

section Hull

variable {E : Type u} [AddCommGroup E] [Module A E] {e : E}
  (he : ∀ a : A, a • e = 0 → a = 0)
  (hess : ∀ m : E, m ≠ 0 → ∃ r : A, r • m ≠ 0 ∧ ∃ a : A, a • e = r • m)
  (hcl : ∀ x : A, (∀ y : A, y * x = 0 → y = 0) → IsUnit x) (h79 : P_79.left A)
include he hess hcl h79

/-- **Faith–Pillay 2.16, classical case**: an element of an essential extension `E ⊇ A e` with
essential annihilator already lies in `A e`. -/
theorem mem_of_isEssential_ann {x : E} (hx : IsEssential (ann (A := A) x)) :
    ∃ a : A, a • e = x := by
  obtain ⟨φ, ψ, hφψ⟩ := exists_pair_eq_one h79 e x (fun r hr _ => he r hr)
  set Y : Submodule.span A {e, x} := ⟨e, Submodule.subset_span (by simp)⟩
  set X : Submodule.span A {e, x} := ⟨x, Submodule.subset_span (by simp)⟩
  have hs : IsEssential (ann (A := A) (ψ X)) := hx.mono fun r hr => by
    rw [mem_ann] at hr ⊢
    have : r • X = 0 := Subtype.ext (by simpa [X] using hr)
    rw [← map_smul, this, map_zero]
  have hc : IsUnit (φ Y) := by
    refine hcl _ fun y hy => ?_
    by_contra hy0
    obtain ⟨t, ht0, hts⟩ := exists_mul_ne_zero_mem hs hy0
    rw [mem_ann, smul_eq_mul] at hts
    have hφ : φ Y = 1 - ψ X := by linear_combination hφψ
    rw [hφ] at hy
    exact ht0 (by linear_combination t * hy + hts)
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  have hm : φ Y • x - φ X • e = 0 := by
    by_contra hm
    obtain ⟨r, hr0, a, ha⟩ := hess _ hm
    have hmM : r • (φ Y • X - φ X • Y) = a • Y := Subtype.ext (by simp [X, Y, ha])
    have hzero : a * φ Y = 0 := by
      have := congrArg φ hmM
      rw [map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, mul_comm (φ Y) (φ X), sub_self, mul_zero] at this
      exact this.symm
    have ha0 : a = 0 := by linear_combination c' * hzero - a * hc'
    exact hr0 (by rw [← ha, ha0, zero_smul])
  refine ⟨c' * φ X, ?_⟩
  rw [mul_smul, ← sub_eq_zero.mp hm, smul_smul, hc', one_smul]

omit hess hcl h79 in
theorem isEssential_ann_of_smul_eq {x : E} {δ : A} (hδ : δ • e = x)
    (hx : IsEssential (ann (A := A) x)) :
    IsEssential (ann (A := A) δ) :=
  hx.mono fun r hr => by
    rw [mem_ann] at hr ⊢
    exact he _ (by rw [smul_eq_mul, mul_smul, hδ, hr])

/-- A singular scalar moves every element of `E` into `Z(A) e`. -/
theorem exists_smul_eq_smul {s : A} (hs : IsEssential (ann (A := A) s)) (x : E) :
    ∃ δ : A, δ • e = s • x ∧ IsEssential (ann (A := A) δ) := by
  have hsx : IsEssential (ann (A := A) (s • x)) := hs.mono fun r hr => by
    rw [mem_ann] at hr ⊢
    rw [smul_smul, ← smul_eq_mul, hr, zero_smul]
  obtain ⟨δ, hδ⟩ := mem_of_isEssential_ann he hess hcl h79 hsx
  exact ⟨δ, hδ, isEssential_ann_of_smul_eq he hδ hsx⟩

omit he hcl h79 in
/-- The conductor `T = (A : z)` is essential: anything killed by `T` has essential annihilator. -/
theorem isEssential_ann_of_conductor (z d : E)
    (hd : ∀ t : A, (∃ a : A, a • e = t • z) → t • d = 0) : IsEssential (ann (A := A) d) := by
  refine isEssential_of_forall_exists_mul fun y hy => ?_
  by_cases hyz : y • z = 0
  · exact ⟨1, by simpa using hy, by
      rw [mem_ann, one_mul]; exact hd y ⟨0, by rw [zero_smul, hyz]⟩⟩
  · obtain ⟨r, hr0, a, ha⟩ := hess _ hyz
    refine ⟨r, fun h => hr0 ?_, ?_⟩
    · rw [smul_smul, h, zero_smul]
    · rw [mem_ann]
      exact hd _ ⟨a, by rw [ha, mul_smul]⟩

/-- **Faith–Pillay Lemma 2.17, classical case.**  For a functional `χ` on `A e + A z`,
`χ(z) e - χ(e) z ∈ Z(A) e`. -/
theorem exists_smul_eq_sub (z : E) (χ : Submodule.span A {e, z} →ₗ[A] A) :
    ∃ δ : A, δ • e = χ ⟨z, Submodule.subset_span (by simp)⟩ • e
        - χ ⟨e, Submodule.subset_span (by simp)⟩ • z ∧ IsEssential (ann (A := A) δ) := by
  set Y : Submodule.span A {e, z} := ⟨e, Submodule.subset_span (by simp)⟩
  set Z : Submodule.span A {e, z} := ⟨z, Submodule.subset_span (by simp)⟩
  have hd : IsEssential (ann (A := A) (χ Z • e - χ Y • z)) := by
    refine isEssential_ann_of_conductor hess z _ fun t ⟨a, ha⟩ => ?_
    have htZ : t • Z = a • Y := Subtype.ext (by simp [Y, Z, ha])
    have hχ : t * χ Z = a * χ Y := by
      rw [← smul_eq_mul, ← map_smul, htZ, map_smul, smul_eq_mul]
    rw [smul_sub, smul_smul, hχ, smul_comm t (χ Y) z, ← ha, smul_smul, mul_comm a, sub_self]
  obtain ⟨δ, hδ⟩ := mem_of_isEssential_ann he hess hcl h79 hd
  exact ⟨δ, hδ, isEssential_ann_of_smul_eq he hδ hd⟩

/-- **Every element of the essential extension lies in `A e`.** -/
theorem exists_smul_eq (z : E) : ∃ a : A, a • e = z := by
  obtain ⟨φ, ψ, hφψ⟩ := exists_pair_eq_one h79 e z (fun r hr _ => he r hr)
  obtain ⟨δ₁, hδ₁, -⟩ := exists_smul_eq_sub he hess hcl h79 z φ
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := exists_smul_eq_sub he hess hcl h79 z ψ
  set Y : Submodule.span A {e, z} := ⟨e, Submodule.subset_span (by simp)⟩
  set Z : Submodule.span A {e, z} := ⟨z, Submodule.subset_span (by simp)⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t : A, t = φ Y + δ₂ := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t : A, t = ψ Y := ⟨_, rfl⟩
  -- `e = t₁ e + t₂ z`
  have hid : e = t₁ • e + t₂ • z := by
    have h1 : (φ Y + ψ Z) • e = e := by rw [hφψ, one_smul]
    rw [ht₁, ht₂, add_smul, hδ₂]
    conv_lhs => rw [← h1]
    rw [add_smul]
    abel
  -- `t₁, t₂ ∈ T = (A : z)`
  obtain ⟨a₁, ha₁⟩ : ∃ a : A, a • e = t₁ • z := by
    obtain ⟨δ, hδ, -⟩ := exists_smul_eq_smul he hess hcl h79 hδ₂s z
    refine ⟨φ Z - δ₁ + δ, ?_⟩
    rw [add_smul, sub_smul, hδ₁, hδ, ht₁, add_smul]
    abel
  obtain ⟨a₂, ha₂⟩ : ∃ a : A, a • e = t₂ • z :=
    ⟨ψ Z - δ₂, by rw [sub_smul, hδ₂, ht₂]; abel⟩
  -- `A ⧸ Z(A)` is von Neumann regular
  obtain ⟨b₁, hb₁⟩ := exists_isEssential_ann_mul_sub hcl h79 t₁
  obtain ⟨b₂, hb₂⟩ := exists_isEssential_ann_mul_sub hcl h79 t₂
  obtain ⟨c, hc⟩ : ∃ c : A, c = (1 - t₁ * b₁) * (1 - t₂ * b₂) := ⟨_, rfl⟩
  have hc₁ : IsEssential (ann (A := A) (c * t₁)) := by
    have := isEssential_ann_mul_left hb₁ (1 - t₂ * b₂)
    rwa [show (1 - t₂ * b₂) * (t₁ * (1 - t₁ * b₁)) = c * t₁ by rw [hc]; ring] at this
  have hc₂ : IsEssential (ann (A := A) (c * t₂)) := by
    have := isEssential_ann_mul_left hb₂ (1 - t₁ * b₁)
    rwa [show (1 - t₁ * b₁) * (t₂ * (1 - t₂ * b₂)) = c * t₂ by rw [hc]; ring] at this
  obtain ⟨δ, hδ, hδs⟩ := exists_smul_eq_smul he hess hcl h79 hc₂ z
  -- `c e = (c t₁ + δ) e`, so `c ∈ Z(A)`
  have hce : c • e = (c * t₁) • e + (c * t₂) • z := by
    conv_lhs => rw [hid]
    rw [smul_add, smul_smul, smul_smul]
  have hcZ : IsEssential (ann (A := A) c) := by
    have : c = c * t₁ + δ := by
      refine sub_eq_zero.mp (he _ ?_)
      rw [sub_smul, add_smul, hδ, hce, sub_self]
    rw [this]
    exact isEssential_ann_add hc₁ hδs
  -- so `c ∈ T`, and `1 - c ∈ T`
  obtain ⟨a₀, ha₀, -⟩ := exists_smul_eq_smul he hess hcl h79 hcZ z
  refine ⟨a₀ + b₁ * a₁ + b₂ * a₂ - b₁ * t₂ * b₂ * a₁, ?_⟩
  have h1 : c + b₁ * t₁ + b₂ * t₂ - b₁ * t₂ * b₂ * t₁ = 1 := by rw [hc]; ring
  have key : (a₀ + b₁ * a₁ + b₂ * a₂ - b₁ * t₂ * b₂ * a₁) • e
      = (c + b₁ * t₁ + b₂ * t₂ - b₁ * t₂ * b₂ * t₁) • z := by
    simp only [add_smul, sub_smul, mul_smul, ha₀, ha₁, ha₂]
  rw [key, h1, one_smul]

end Hull

/-- **Faith–Pillay Theorem 2.21 ((1) ⟹ (2)), classical case**: a commutative ring in which every
non-zero-divisor is a unit and which is FPF is self-injective. -/
theorem injective_of_classical_of_P_79
    (hcl : ∀ x : A, (∀ y : A, y * x = 0 → y = 0) → IsUnit x) (h79 : P_79.left A) :
    Module.Injective A A := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := A) A
  have hιe : ∀ a : A, ι a = a • ι 1 := fun a => by rw [← map_smul, smul_eq_mul, mul_one]
  have he : ∀ a : A, a • ι 1 = 0 → a = 0 := fun a ha =>
    hι.injective_map (by rw [hιe, ha, map_zero])
  have hess : ∀ m : E, m ≠ 0 → ∃ r : A, r • m ≠ 0 ∧ ∃ a : A, a • ι 1 = r • m := by
    intro m hm
    have hne : Submodule.span A {m} ≠ ⊥ := by simpa [Submodule.span_singleton_eq_bot] using hm
    obtain ⟨w, ⟨⟨a, rfl⟩, hwm⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hι.essential_range _ hne)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwm
    exact ⟨r, by rw [hr]; exact hw0, a, by rw [← hιe, hr]⟩
  have hsurj : Function.Surjective ι := fun z => by
    obtain ⟨a, ha⟩ := exists_smul_eq he hess hcl h79 z
    exact ⟨a, by rw [hιe, ha]⟩
  exact injective_of_linearEquiv
    (LinearEquiv.ofBijective ι ⟨hι.injective_map, hsurj⟩).symm hι.injective_module

end CommFPFQuotientInjective

end DartLean
