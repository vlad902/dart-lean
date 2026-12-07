module

public import DartLean.Slop.Injectivity.PerfectSimpleInjectiveCountable
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_618
public import DartLean.Slop.RingTheorems.T_101158
public import DartLean.Slop.RingTheorems.T_100002
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.RingProperties.P_88.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_101345` — countable ∧ semicommutative ∧ left FI-injective ∧ left ACCP ⟹ QF

**Proof.** Left FI ∧ left ACCP ⟹ semiperfect (`T_101158_mirror`, `T_117`, `T_100002`);
semicommutative ⟹ idempotents central, so `R ≅ ∏ eᵢRεᵢ` is a finite product of local rings
inheriting all hypotheses, and QF is closed under finite products (`MP_5_P_19`).

For a local factor `A` (with `J = J(A)`) it suffices to find `x ≠ 0` with `J x = 0`: then the
left socle is nonzero, `A` is left Kasch (`T_252_mirror`), left perfect (`T_101028`, `T_105`),
left simple-injective (`T_159`) and the countable perfect-ring argument gives QF.  Suppose instead (`H`) that every
`x ≠ 0` has `t ∈ J` with `t x ≠ 0`.

* Left FI gives `r(l(x)) = xA`, left uniformity, and right duo (`t a ∈ a A`, using
  semicommutativity).
* **Graph lemma.** If `q = b d = c e` with `c d = b e = 0`, then every map `g : L → A q`
  (`l(q) ⊆ L`, `g(l(q)) = 0`) is `y ↦ y q v`: extend `x b + y c ↦ x q + g y` (cyclic image).
* **Cardinal test.** Under `H`, from `q ≠ 0` build `x₀ = q`, `xₙ₊₁ = tₙ xₙ ≠ 0`; the left
  annihilators `l(xₙ)` strictly increase (left ACCP), and the `2^ℵ₀` maps
  `y ↦ Σ εₙ y xₙ` on `⋃ l(xₙ)` give distinct multipliers, impossible for countable `A`.
* Hence right annihilators, then left annihilators, then principal right ideals are comparable.
* In this right chain ring `J = t A` (left ACCP), `tⁿ ≠ 0` for all `n` (by `H`), some `s ≠ 0`
  has `s t = 0`, `s ∈ D = ⋂ tⁿ A`, and every `x ∈ D` is `t y` with `y ∈ D`, so left ACCP fails.

No published source is known for this statement.
-/

namespace T101345

open IdealHomExtension

variable {A : Type u} [Ring A]

/-- Elements of `J` give units `1 - r t`. -/
theorem isUnit_one_sub {t : A} (ht : t ∈ Ring.jacobson A) (r : A) : IsUnit (1 - r * t) := by
  have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left (R := A)).mp ht (-r)
  simpa [sub_eq_add_neg] using this

theorem eq_zero_of_eq_mul {t z r : A} (ht : t ∈ Ring.jacobson A) (h : z = r * t * z) : z = 0 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub ht r
  have h0 : (1 - r * t) * z = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rw [← hu] at h0
  simpa using congrArg (fun w => (↑u⁻¹ : A) * w) h0

/-- **Iteration against left ACCP**: no sequence of nonzero `aₙ = yₙ aₙ₊₁` with `yₙ ∈ J`. -/
theorem no_seq (h88 : P_88.left A) (a y : ℕ → A) (ha : ∀ n, a n ≠ 0)
    (hy : ∀ n, y n ∈ Ring.jacobson A) (hay : ∀ n, a n = y n * a (n + 1)) : False := by
  have hwf : WellFoundedGT {I : Ideal A // I.IsPrincipal} := h88
  let f : ℕ → {I : Ideal A // I.IsPrincipal} := fun n => ⟨Ideal.span {a n}, ⟨a n, rfl⟩⟩
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    change Ideal.span {a n} < Ideal.span {a (n + 1)}
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton'.mpr ⟨y n, (hay n).symm⟩))
    · have : a (n + 1) ∈ Ideal.span {a n} := heq ▸ Ideal.mem_span_singleton_self _
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp this
      apply ha (n + 1)
      refine eq_zero_of_eq_mul (hy n) (r := r) ?_
      calc a (n + 1) = r * a n := hr.symm
        _ = r * y n * a (n + 1) := by rw [hay n, mul_assoc]
  exact not_strictMono_of_wellFoundedGT f hmono

/-- Set form of `no_seq`. -/
theorem no_set (h88 : P_88.left A) (P : A → Prop)
    (hP : ∀ x, P x → x ≠ 0 ∧ ∃ z, P z ∧ ∃ y ∈ Ring.jacobson A, x = y * z) : ∀ x, ¬ P x := by
  intro x₀ hx₀
  classical
  let step : {x // P x} → {x // P x} := fun x => ⟨_, (Classical.choose_spec (hP x.val x.property).2).1⟩
  let a : ℕ → {x // P x} := fun n => step^[n] ⟨x₀, hx₀⟩
  refine no_seq h88 (fun n => (a n).val)
    (fun n => Classical.choose (Classical.choose_spec (hP (a n).val (a n).property).2).2)
    (fun n => (hP _ (a n).property).1)
    (fun n => (Classical.choose_spec (Classical.choose_spec (hP (a n).val (a n).property).2).2).1)
    (fun n => ?_)
  have := (Classical.choose_spec (Classical.choose_spec (hP (a n).val (a n).property).2).2).2
  simpa [a, Function.iterate_succ_apply', step] using this

variable [IsLocalRing A]

theorem isUnit_of_notMem {x : A} (hx : x ∉ Ring.jacobson A) : IsUnit x := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal, not_not] at hx
  exact hx

theorem mem_of_mul_eq_zero {x d : A} (hx : x ≠ 0) (h : x * d = 0) : d ∈ Ring.jacobson A := by
  by_contra hd
  obtain ⟨u, rfl⟩ := isUnit_of_notMem hd
  exact hx (by simpa using congrArg (· * (↑u⁻¹ : A)) h)

theorem one_notMem : (1 : A) ∉ Ring.jacobson A := fun h => by
  have := isUnit_one_sub h 1
  simp at this

variable (hfi : P_108.left A)
include hfi

omit [IsLocalRing A] in
/-- **FI factorization**: `ker φ ⊆ ker ψ`, `ψ` with f.g. range ⟹ `ψ = φ · d`. -/
theorem factor {M : Type u} [AddCommGroup M] [Module A M] (φ ψ : M →ₗ[A] A)
    (hk : ∀ m, φ m = 0 → ψ m = 0) (hfg : (LinearMap.range ψ).FG) :
    ∃ d, ∀ m, ψ m = φ m * d := by
  have hle : LinearMap.ker φ ≤ LinearMap.ker ψ := fun m hm => hk m hm
  let f : LinearMap.range φ →ₗ[A] A :=
    ((LinearMap.ker φ).liftQ ψ hle).comp φ.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ m, f ⟨φ m, LinearMap.mem_range_self φ m⟩ = ψ m := fun m => by
    have := φ.quotKerEquivRange_symm_apply_image m (LinearMap.mem_range_self φ m)
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, this,
      Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hrange : LinearMap.range f = LinearMap.range ψ := by
    apply le_antisymm
    · rintro _ ⟨⟨_, m, rfl⟩, rfl⟩; exact ⟨m, (hf m).symm⟩
    · rintro _ ⟨m, rfl⟩; exact ⟨_, hf m⟩
  obtain ⟨g, hg⟩ := hfi (LinearMap.range φ) f (hrange ▸ hfg)
  refine ⟨g 1, fun m => ?_⟩
  rw [← hf m, ← hg (φ m) (LinearMap.mem_range_self φ m), ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [IsLocalRing A] in
/-- Principal double annihilation `r(l(x)) = xA`. -/
theorem pinj {x y : A} (h : ∀ r : A, r * x = 0 → r * y = 0) : ∃ d, y = x * d := by
  obtain ⟨d, hd⟩ := factor hfi (LinearMap.toSpanSingleton A A x) (LinearMap.toSpanSingleton A A y)
    (fun m hm => by simpa using h m (by simpa using hm))
    (by rw [← LinearMap.span_singleton_eq_range]; exact Submodule.fg_span_singleton y)
  exact ⟨d, by simpa using hd 1⟩

/-- Left uniformity. -/
theorem uniform {s t : A} (hs : s ≠ 0) (ht : t ≠ 0) : ∃ a b : A, a * s = b * t ∧ a * s ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let φ : A × A →ₗ[A] A :=
    (LinearMap.toSpanSingleton A A s).coprod (LinearMap.toSpanSingleton A A t)
  let ψ : A × A →ₗ[A] A := (LinearMap.toSpanSingleton A A s).comp (LinearMap.fst A A A)
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr LinearMap.fst_surjective),
      ← LinearMap.span_singleton_eq_range]
    exact Submodule.fg_span_singleton s
  obtain ⟨d, hd⟩ := factor hfi φ ψ (fun m hm => by
    simp only [φ, ψ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.fst_apply] at hm ⊢
    exact hcon m.1 (-m.2) (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hm)) hfg
  have h1 := hd (1, 0)
  have h2 := hd (0, 1)
  simp only [φ, ψ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.fst_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
  have hd1 : 1 - d ∈ Ring.jacobson A := mem_of_mul_eq_zero hs (by rw [mul_sub, mul_one, ← h1,
    sub_self])
  have hd2 : d ∈ Ring.jacobson A := mem_of_mul_eq_zero ht h2.symm
  exact one_notMem (by simpa using add_mem hd1 hd2)

omit [IsLocalRing A] in
/-- Right duo. -/
theorem rduo (h32 : P_32 A) (a t : A) : ∃ s, t * a = a * s :=
  pinj hfi fun r hr => by rw [← mul_assoc]; exact h32 r a hr t

omit [IsLocalRing A] in
/-- **Graph lemma.** -/
theorem graph {b c d e q : A} (hbd : q = b * d) (hce : q = c * e) (hcd : c * d = 0)
    (hbe : b * e = 0) (L : Ideal A) (hL : ∀ y, y * q = 0 → y ∈ L) (g : L →ₗ[A] A)
    (hg : ∀ y : L, ∃ r, g y = r * q) (hg0 : ∀ y : L, (y : A) * q = 0 → g y = 0) :
    ∃ v, ∀ y : L, g y = (y : A) * q * v := by
  let φ : A × L →ₗ[A] A :=
    (LinearMap.toSpanSingleton A A b).coprod ((LinearMap.toSpanSingleton A A c).comp L.subtype)
  let ψ : A × L →ₗ[A] A := (LinearMap.toSpanSingleton A A q).coprod g
  have hrange : LinearMap.range ψ = Submodule.span A {q} := by
    apply le_antisymm
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      obtain ⟨r, hr⟩ := hg y
      simp only [ψ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, hr]
      exact add_mem (Ideal.mul_mem_left _ x (Ideal.mem_span_singleton_self q))
        (Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self q))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨(1, 0), by simp [ψ]⟩
  obtain ⟨w, hw⟩ := factor hfi φ ψ (fun ⟨x, y⟩ hm => by
    simp only [φ, ψ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      LinearMap.comp_apply, Submodule.subtype_apply] at hm ⊢
    have hxb : x * b = -((y : A) * c) := eq_neg_of_add_eq_zero_left hm
    have h1 : x * q = 0 := by rw [hbd, ← mul_assoc, hxb, neg_mul, mul_assoc, hcd]; simp
    have h2 : (y : A) * q = 0 := by
      rw [hce, ← mul_assoc, eq_neg_of_add_eq_zero_right hm, neg_mul, mul_assoc, hbe]; simp
    rw [h1, hg0 y h2, add_zero]) (hrange ▸ Submodule.fg_span_singleton q)
  have hy : ∀ y : L, g y = (y : A) * (c * w) := fun y => by
    have := hw (0, y)
    simpa [φ, ψ, mul_assoc] using this
  obtain ⟨v, hv⟩ := pinj hfi (x := q) (y := c * w) fun r hr => by
    have := hy ⟨r, hL r hr⟩
    rw [← this, hg0 _ hr]
  exact ⟨v, fun y => by rw [hy, hv, mul_assoc]⟩

variable (h32 : P_32 A) (h88 : P_88.left A) [Countable A]
  (H : ∀ x : A, x ≠ 0 → ∃ t ∈ Ring.jacobson A, t * x ≠ 0)
include h32 h88 H

omit [IsLocalRing A] in
/-- **Cardinal test.** -/
theorem card {b c d e q : A} (hq : q ≠ 0) (hbd : q = b * d) (hce : q = c * e) (hcd : c * d = 0)
    (hbe : b * e = 0) : False := by
  classical
  let T : A → A := fun z => if h : z ≠ 0 then Classical.choose (H z h) else 0
  have hT : ∀ z, z ≠ 0 → T z ∈ Ring.jacobson A ∧ T z * z ≠ 0 := fun z hz => by
    simp only [T, dite_eq_left_of_eq_true (eq_true hz)]; exact Classical.choose_spec (H z hz)
  let x : ℕ → A := fun n => Nat.rec q (fun _ z => T z * z) n
  have hx0 : x 0 = q := rfl
  have hxs : ∀ n, x (n + 1) = T (x n) * x n := fun n => rfl
  have hxne : ∀ n, x n ≠ 0 := by
    intro n; induction n with
    | zero => exact hq
    | succ n ih => rw [hxs]; exact (hT _ ih).2
  have hxq : ∀ n, ∃ r, x n = r * q := by
    intro n; induction n with
    | zero => exact ⟨1, by simp [hx0]⟩
    | succ n ih => obtain ⟨r, hr⟩ := ih; exact ⟨T (x n) * r, by rw [hxs, hr, mul_assoc]⟩
  have hmono1 : ∀ y n, y * x n = 0 → y * x (n + 1) = 0 := fun y n h => by
    rw [hxs, ← mul_assoc]; exact h32 _ _ h _
  have hmono : ∀ y n m, n ≤ m → y * x n = 0 → y * x m = 0 := by
    intro y n m hnm h
    induction hnm with
    | refl => exact h
    | step _ ih => exact hmono1 _ _ ih
  -- strictness of the annihilator chain
  have hstrict : ∀ n, ∃ y, y * x (n + 1) = 0 ∧ y * x n ≠ 0 := by
    intro n
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := pinj hfi (x := x (n + 1)) (y := x n) hcon
    have ht := (hT _ (hxne n)).1
    have hk : ∀ k, x n * w ^ k = T (x n) * (x n * w ^ (k + 1)) := fun k => by
      conv_lhs => rw [hw, hxs]
      rw [pow_succ']; simp only [mul_assoc]
    have hne : ∀ k, x n * w ^ k ≠ 0 := by
      intro k; induction k with
      | zero => simpa using hxne n
      | succ k ih => intro h0; apply ih; rw [hk k, h0, mul_zero]
    exact no_seq h88 (fun k => x n * w ^ k) (fun _ => T (x n)) hne (fun _ => ht) hk
  -- the domain
  let L : Ideal A :=
    { carrier := {y | ∃ n, y * x n = 0}
      add_mem' := by
        rintro y z ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨max n m, ?_⟩
        rw [add_mul, hmono _ _ _ (le_max_left _ _) hn, hmono _ _ _ (le_max_right _ _) hm,
          add_zero]
      zero_mem' := ⟨0, zero_mul _⟩
      smul_mem' := by
        rintro r y ⟨n, hn⟩
        exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩ }
  let F : (ℕ → Bool) → ℕ → A → A := fun ε N y =>
    ∑ k ∈ Finset.range N, if ε k then y * x k else 0
  have hFstab : ∀ ε y n N, y * x n = 0 → n ≤ N → F ε N y = F ε n y := by
    intro ε y n N hn hnN
    induction hnN with
    | refl => rfl
    | step h ih =>
      simp only [F, Finset.sum_range_succ] at ih ⊢
      rw [ih, hmono _ _ _ h hn]; simp
  have hFeq : ∀ ε y n m, y * x n = 0 → y * x m = 0 → F ε n y = F ε m y := fun ε y n m hn hm =>
    (hFstab ε y n (max n m) hn (le_max_left _ _)).symm.trans
      (hFstab ε y m (max n m) hm (le_max_right _ _))
  have hFadd : ∀ ε N y z, F ε N (y + z) = F ε N y + F ε N z := fun ε N y z => by
    simp only [F, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [add_mul]
  have hFsmul : ∀ ε N r y, F ε N (r * y) = r * F ε N y := fun ε N r y => by
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mul_assoc]
  have hFq : ∀ ε N y, ∃ r, F ε N y = r * q := by
    intro ε N y
    induction N with
    | zero => exact ⟨0, by simp [F]⟩
    | succ N ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := hxq N
      simp only [F, Finset.sum_range_succ] at hr ⊢
      rw [hr]
      split_ifs
      · exact ⟨r + y * s, by rw [hs, add_mul, mul_assoc]⟩
      · exact ⟨r, by simp⟩
  let n0 : L → ℕ := fun y => Classical.choose y.property
  have hn0 : ∀ y : L, (y : A) * x (n0 y) = 0 := fun y => Classical.choose_spec y.property
  have hkill : ∀ (y z : A) n m, y * x n = 0 → z * x m = 0 →
      y * x (max n m) = 0 ∧ z * x (max n m) = 0 ∧ (y + z) * x (max n m) = 0 := by
    intro y z n m hn hm
    have h1 := hmono _ _ _ (le_max_left n m) hn
    have h2 := hmono _ _ _ (le_max_right n m) hm
    exact ⟨h1, h2, by rw [add_mul, h1, h2, add_zero]⟩
  let g : (ℕ → Bool) → L →ₗ[A] A := fun ε =>
    { toFun := fun y => F ε (n0 y) y
      map_add' := fun y z => by
        obtain ⟨h1, h2, h3⟩ := hkill _ _ _ _ (hn0 y) (hn0 z)
        change F ε (n0 (y + z)) ((y : A) + z) = F ε (n0 y) y + F ε (n0 z) z
        rw [hFeq ε ((y : A) + z) (n0 (y + z)) _ (hn0 (y + z)) h3, hFeq ε _ _ _ (hn0 y) h1, hFeq ε _ _ _ (hn0 z) h2,
          hFadd]
      map_smul' := fun r y => by
        have h1 : (r * (y : A)) * x (n0 y) = 0 := by rw [mul_assoc, hn0 y, mul_zero]
        change F ε (n0 (r • y)) (r * (y : A)) = r * F ε (n0 y) y
        rw [hFeq ε (r * (y : A)) (n0 (r • y)) _ (hn0 (r • y)) h1, hFsmul] }
  have hgval : ∀ ε (y : L) N, (y : A) * x N = 0 → g ε y = F ε N y := fun ε y N hN =>
    hFeq ε _ _ _ (hn0 y) hN
  have hLq : ∀ y, y * q = 0 → y ∈ L := fun y hy => ⟨0, by rw [hx0]; exact hy⟩
  have hv : ∀ ε, ∃ v, ∀ y : L, g ε y = (y : A) * q * v := fun ε =>
    graph hfi hbd hce hcd hbe L hLq (g ε) (fun y => hFq ε _ _)
      (fun y hy => by rw [hgval ε y 0 (by rw [hx0]; exact hy)]; simp [F])
  choose v hv using hv
  have hinj : Function.Injective v := by
    intro ε ε' heq
    by_contra hne
    have hex : ∃ n, ε n ≠ ε' n := by
      by_contra h; push Not at h; exact hne (funext h)
    let n := Nat.find hex
    have hn : ε n ≠ ε' n := Nat.find_spec hex
    have hlt : ∀ k < n, ε k = ε' k := fun k hk => by
      have := Nat.find_min hex hk; push Not at this; exact this
    obtain ⟨y, hy1, hy0⟩ := hstrict n
    have hyL : y ∈ L := ⟨n + 1, hy1⟩
    have e1 := hgval ε ⟨y, hyL⟩ (n + 1) hy1
    have e2 := hgval ε' ⟨y, hyL⟩ (n + 1) hy1
    rw [hv, heq, ← hv, e2] at e1
    simp only [F, Finset.sum_range_succ] at e1
    rw [Finset.sum_congr rfl fun k hk => by rw [← hlt k (Finset.mem_range.mp hk)]] at e1
    have := add_left_cancel e1
    cases h1 : ε n <;> cases h2 : ε' n <;> simp_all
  have : Countable (ℕ → Bool) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have := congrFun hn n
  cases h : f n n <;> simp_all

/-- Right annihilators are comparable. -/
theorem rann_comp (b c : A) :
    (∀ z, b * z = 0 → c * z = 0) ∨ (∀ z, c * z = 0 → b * z = 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨e, hbe, hce⟩, ⟨d, hcd, hbd⟩⟩ := hcon
  obtain ⟨α, β, hab, hne⟩ := uniform hfi hbd hce
  obtain ⟨u, hu⟩ := rduo hfi h32 b α
  obtain ⟨u', hu'⟩ := rduo hfi h32 c β
  refine card hfi h32 h88 H (b := b) (c := c) (d := u * d) (e := u' * e) hne
    (by rw [← mul_assoc, ← mul_assoc, hu, mul_assoc]) ?_ (by rw [← mul_assoc]; exact h32 _ _ hcd u)
    (by rw [← mul_assoc]; exact h32 _ _ hbe u')
  rw [hab, ← mul_assoc, hu', mul_assoc]

/-- Principal right ideals form a chain. -/
theorem chain (b c : A) : (∃ s, c = b * s) ∨ (∃ s, b = c * s) := by
  by_cases h1 : ∀ r : A, r * b = 0 → r * c = 0
  · exact Or.inl (pinj hfi h1)
  by_cases h2 : ∀ r : A, r * c = 0 → r * b = 0
  · exact Or.inr (pinj hfi h2)
  push Not at h1 h2
  obtain ⟨x, hxb, hxc⟩ := h1
  obtain ⟨y, hyc, hyb⟩ := h2
  rcases rann_comp hfi h32 h88 H x y with h | h
  · exact absurd (h b hxb) hyb
  · exact absurd (h c hyc) hxc

/-- The final contradiction. -/
theorem false_of : False := by
  -- `J` is principal on the right
  have hprin : ∃ t ∈ Ring.jacobson A, ∀ j ∈ Ring.jacobson A, ∃ s, j = t * s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t0, ht0, ht0'⟩ := H 1 one_ne_zero
    refine no_set h88 (fun x => x ∈ Ring.jacobson A ∧ x ≠ 0) (fun x ⟨hxJ, hx0⟩ => ⟨hx0, ?_⟩)
      (t0 * 1) ⟨Ideal.mul_mem_right _ _ ht0, ht0'⟩
    obtain ⟨j, hj, hjx⟩ := hcon x hxJ
    rcases chain hfi h32 h88 H x j with ⟨s, hs⟩ | ⟨z, hz⟩
    · exact absurd hs (hjx s)
    have hzJ : z ∈ Ring.jacobson A := by
      by_contra hzJ
      obtain ⟨u, rfl⟩ := isUnit_of_notMem hzJ
      exact hjx (↑u⁻¹) (by rw [hz, mul_assoc]; simp)
    exact ⟨z, ⟨hzJ, fun h0 => hx0 (by rw [hz, h0, mul_zero])⟩, j, hj, hz⟩
  obtain ⟨t, ht, htJ⟩ := hprin
  have hpow : ∀ n, t ^ n ≠ 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨j, hj, hjn⟩ := H _ ih
      obtain ⟨s, rfl⟩ := htJ j hj
      obtain ⟨s', hs'⟩ := rduo hfi h32 (t ^ n) s
      intro h0
      apply hjn
      rw [mul_assoc, hs', ← mul_assoc, ← pow_succ', h0, zero_mul]
  -- `l(t) ≠ 0`
  obtain ⟨s, hst, hs0⟩ : ∃ s : A, s * t = 0 ∧ s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨d, hd⟩ := pinj hfi (x := t) (y := 1) fun r hr => by
      rw [mul_one]; exact hcon r hr
    exact one_notMem (hd ▸ Ideal.mul_mem_right _ _ ht)
  let D : A → Prop := fun x => ∀ n, ∃ r, x = t ^ n * r
  have hsD : D s := by
    intro n
    rcases chain hfi h32 h88 H (t ^ n) s with h | ⟨r, hr⟩
    · exact h
    · exfalso
      obtain ⟨r', hr'⟩ := rduo hfi h32 t r
      apply hpow (n + 1)
      rw [pow_succ, hr, mul_assoc, hr', ← mul_assoc, hst, zero_mul]
  refine no_set h88 (fun x => D x ∧ x ≠ 0) (fun x ⟨hxD, hx0⟩ => ?_) s ⟨hsD, hs0⟩
  obtain ⟨y, hy⟩ := hxD 1
  rw [pow_one] at hy
  refine ⟨hx0, y, ⟨fun n => ?_, fun h0 => hx0 (by rw [hy, h0, mul_zero])⟩, t, ht, hy⟩
  rcases chain hfi h32 h88 H (t ^ n) y with h | ⟨r, hr⟩
  · exact h
  · exfalso
    obtain ⟨r'', hr''⟩ := hxD (n + 2)
    have h1 : t ^ (n + 1) = t ^ (n + 1) * (t * (r'' * r)) := by
      calc t ^ (n + 1) = t * (y * r) := by rw [pow_succ', hr]
        _ = x * r := by rw [hy, mul_assoc]
        _ = t ^ (n + 1) * (t * (r'' * r)) := by rw [hr'', pow_succ, mul_assoc, mul_assoc]
    obtain ⟨u, hu⟩ := isUnit_one_sub (Ideal.mul_mem_right (r'' * r) _ ht) 1
    apply hpow (n + 1)
    have h0 : t ^ (n + 1) * (1 - 1 * (t * (r'' * r))) = 0 := by
      rw [one_mul, mul_sub, mul_one, ← h1, sub_self]
    rw [← hu] at h0
    simpa using congrArg (· * (↑u⁻¹ : A)) h0

omit H in
/-- **Local case**: some `x ≠ 0` has `J x = 0`. -/
theorem exists_jac_mul : ∃ x : A, x ≠ 0 ∧ ∀ t ∈ Ring.jacobson A, t * x = 0 := by
  by_contra hcon
  push Not at hcon
  exact false_of hfi h32 h88 hcon

omit H [Countable A] in
/-- **Local QF.** -/
theorem P_19_of_local (h149 : P_149 A) : P_19 A := by
  have : Countable A := h149
  obtain ⟨x, hx0, hx⟩ := exists_jac_mul hfi h32 h88
  have hmin : ContKasch.IsMinElt x := ⟨hx0, fun r hr => by
    by_cases hrJ : r ∈ Ring.jacobson A
    · exact absurd (hx r hrJ) hr
    · obtain ⟨u, rfl⟩ := isUnit_of_notMem hrJ
      exact ⟨↑u⁻¹, by simp [← mul_assoc]⟩⟩
  have h23 : P_23 A := (inferInstance : IsLocalRing A)
  have h100 : P_100.left A := fun h => hx0 (by
    have := hmin.mem_socle
    rw [h] at this
    simpa using this)
  have h81 : P_81.left A := T_252_mirror ⟨h23, h100⟩
  have h97 : P_97.left A := T_101028 ⟨hfi, h81, h88⟩
  have h24 : P_24 A := (T_100596.mpr (T_95 h23)).1
  have h107 := T_159 hfi
  have h20 := PerfectSICountable.P_20_of_P_107_left_of_P_82_left h149 h107
    (T_105.mpr ⟨h97, h24⟩) h81
  have h80 := T_463 ⟨h20, h107⟩
  exact (SymmetricRingProperty.symmetric_iff' A P_19).mpr (T_618 (R := Aᵐᵒᵖ)
    ⟨P_149.symmetric h149, (RingProperty.left_iff_right_op A).mp h80⟩)

end T101345

variable {R : Type u} [Ring R]

/-- **T_101345**: countable ∧ semicommutative ∧ left FI-injective ∧ left ACCP ⟹ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101345 : P_149 R ∧ P_32 R ∧ P_108.left R ∧ P_88.left R → P_19 R := by
  rintro ⟨h149, h32, h108, h88⟩
  have : Countable R := h149
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨(inferInstance : IsNoetherianRing R), ?_⟩
    change Module.Injective R R
    exact Module.Baer.injective fun I g => ⟨0, fun x _ => Subsingleton.elim _ _⟩
  have h25 : P_25 R := T_100002.mp ⟨T_101158_mirror ⟨h108, h88⟩, T_117 (Or.inl h88)⟩
  obtain ⟨n, ε, hco, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  have h40 : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e := fun e he x =>
    (T_180_mul_self_of_semicommutative h32 he.eq x).1.symm.trans
      (T_180_mul_self_of_semicommutative h32 he.eq x).2
  have hcen : ∀ i, IsMulCentral (ε i) := fun i =>
    Semigroup.mem_center_iff.mpr fun z => (h40 _ (hco.idem i) z).symm
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hco.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_19 (fun i => (hco.idem i).Corner)
    (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
  obtain ⟨_, hlocal⟩ := isLocalIdempotent_iff.mp (hloc i)
  have : Countable (hco.idem i).Corner :=
    (inferInstance : Countable (Subsemigroup.corner (ε i)))
  exact @T101345.P_19_of_local _ _ hlocal
    (AbelianCSMinimalFactor.left_corner_of_MP_100001 MP_100001_P_108 (hco.idem i)
      (h40 _ (hco.idem i)) h108)
    (MP_7_P_32 (hco.idem i) h32) (MP_7_P_88 (hco.idem i) h88) this

/-- Mirror of `T_101345`: the right-handed hypotheses also give QF. -/
theorem T_101345_right : P_149 R ∧ P_32 R ∧ P_108.right R ∧ P_88.right R → P_19 R := by
  rintro ⟨h149, h32, h108, h88⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr (T_101345 (R := Rᵐᵒᵖ)
    ⟨(SymmetricRingProperty.symmetric_iff' R P_149).mp h149,
      (SymmetricRingProperty.symmetric_iff' R P_32).mp h32, h108, h88⟩)

end DartLean
