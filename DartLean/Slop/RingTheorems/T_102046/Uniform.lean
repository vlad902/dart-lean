module

public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingProperties.P_106.Def
public import DartLean.Slop.RingTheorems.T_101310

@[expose] public section

/-! # The Ore condition in uniform Ikeda–Nakayama rings

A maximal left annihilator of a nonzero left ideal lets us choose a
denominator whose powers remain outside the annihilator. The IN condition
locates this denominator in the actual Ore colon and compares principal
ideals to prove injectivity on the second side.
-/

namespace DartLean.IkedaNakayamaOre

variable {R : Type*} [Ring R]

open MulOpposite

private theorem span_ne_bot {x : R} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  intro hbot
  exact hx (show x ∈ (⊥ : Ideal R) from hbot ▸ Ideal.subset_span (Set.mem_singleton x))

private theorem exists_maximal_annihilator (h : P_89.left R) (hu : P_105.left R) :
    ∃ U : Ideal R, U ≠ ⊥ ∧ ∀ V : Ideal R, V ≠ ⊥ → V ≤ U →
      leftAnnihilator (V : Set R) = leftAnnihilator (U : Set R) := by
  let : Nontrivial R := hu.1
  let key (U : Ideal R) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator (U : Set R), _, rfl⟩
  let candidates : Set (LeftAnnihilatorPoset R) := {A | ∃ U : Ideal R, U ≠ ⊥ ∧ A = key U}
  obtain ⟨_, ⟨U, hU, rfl⟩, hmax⟩ := (wellFoundedGT_leftAnnihilatorPoset h).has_min
    candidates ⟨key ⊤, ⊤, top_ne_bot, rfl⟩
  refine ⟨U, hU, fun V hV hVU => ?_⟩
  have hle : key U ≤ key V := leftAnnihilator_antitone hVU
  exact congrArg Subtype.val (eq_of_le_of_not_lt hle (hmax _ ⟨V, hV, rfl⟩)).symm

private theorem eq_zero_of_mul_all_mul_eq_zero (hu : P_105.left R)
    {U : Ideal R} (hU : U ≠ ⊥)
    (hmax : ∀ V : Ideal R, V ≠ ⊥ → V ≤ U →
      leftAnnihilator (V : Set R) = leftAnnihilator (U : Set R))
    {q z : R} (hq : q ∉ leftAnnihilator (U : Set R))
    (h : ∀ r : R, q * r * z = 0) : z = 0 := by
  by_contra hn
  apply hq
  let V := Ideal.span {z} ⊓ U
  rw [← hmax V (hu.2 _ _ (span_ne_bot hn) hU) inf_le_right]
  intro y hy
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy.1
  rw [← hr, ← mul_assoc, h]

private theorem ore_colon_not_le_annihilator (hIN : P_106.left R)
    {U : Ideal R} (hU : U ≠ ⊥) (r : R) (s : nonZeroDivisors R) :
    ∃ t : R, t * r ∈ Ideal.span {(s : R)} ∧ t ∉ leftAnnihilator (U : Set R) := by
  have memC (c : R) (x : R) :
      x * r ∈ Ideal.span {(s : R)} ↔
      x * (r + c * (s : R)) ∈ Ideal.span {(s : R)} := by
    have hmem : (x * c) * (s : R) ∈ Ideal.span {(s : R)} :=
      Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
    rw [mul_add, ← mul_assoc]
    exact ⟨fun h => Ideal.add_mem _ h hmem, fun h => by
      simpa using Ideal.sub_mem _ h hmem⟩
  by_contra! hC
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have kill (c : R) : (r + c * (s : R)) * u = 0 := by
    have hkill (z : R) (hz : z ∈ Ideal.span {r + c * (s : R)} ⊓
        Ideal.span {(s : R)}) : z * u = 0 := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz.1
      rw [← ha, mul_assoc]
      exact hC a ((memC c a).mpr (ha ▸ hz.2)) _ (U.mul_mem_left _ huU)
    obtain ⟨b, d, hb, hd, heq⟩ :=
      (hIN (Ideal.span {r + c * (s : R)}) (Ideal.span {(s : R)}) u).mp hkill
    have hd0 := (mem_nonZeroDivisors_iff.mp s.property).1 d (hd _ (Ideal.subset_span (by simp)))
    have hb0 := hb _ (Ideal.subset_span (by simp : r + c * (s : R) ∈ {r + c * (s : R)}))
    simpa [heq, hd0] using hb0
  have hr : r * u = 0 := by simpa using kill 0
  have hs : (s : R) * u = 0 := by simpa [add_mul, hr] using kill 1
  exact hu0 ((mem_nonZeroDivisors_iff.mp s.property).1 u hs)

private theorem exists_nonnilpotent_mod_annihilator (hACC : P_89.left R)
    (hu : P_105.left R) {U C : Ideal R} (hU : U ≠ ⊥)
    (hmax : ∀ V : Ideal R, V ≠ ⊥ → V ≤ U →
      leftAnnihilator (V : Set R) = leftAnnihilator (U : Set R))
    (hC : ∃ t ∈ C, t ∉ leftAnnihilator (U : Set R)) :
    ∃ q ∈ C, ∀ n : ℕ, q ^ n ∉ leftAnnihilator (U : Set R) := by
  let P := leftAnnihilator (U : Set R)
  have hP : P = U.annihilator := leftAnnihilator_eq_annihilator U
  have : P.IsTwoSided := hP ▸ inferInstanceAs U.annihilator.IsTwoSided
  let key (w : R) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator ((w * ·) '' (U : Set R)), _, rfl⟩
  have key_mem (w a : R) : a ∈ (key w : Ideal R) ↔ a * w ∈ P := by
    change a ∈ leftAnnihilator ((w * ·) '' (U : Set R)) ↔ a * w ∈ P
    simp [P, mul_assoc]
  let candidates : Set (LeftAnnihilatorPoset R) :=
    {A | ∃ w ∈ C, w ∉ P ∧ A = key w}
  obtain ⟨_, ⟨w, hwC, hwP, rfl⟩, hkey⟩ := (wellFoundedGT_leftAnnihilatorPoset hACC).has_min
    candidates (by obtain ⟨w, hwC, hwP⟩ := hC; exact ⟨key w, w, hwC, hwP, rfl⟩)
  have hwtw : ∃ t : R, w * t * w ∉ P := by
    by_contra! h
    apply hwP
    intro z hz
    refine eq_zero_of_mul_all_mul_eq_zero hu hU hmax hwP fun r => ?_
    rw [← mul_assoc]
    exact h r z hz
  obtain ⟨t, ht⟩ := hwtw
  let q := t * w
  have hqC : q ∈ C := C.mul_mem_left t hwC
  have hwqP : w * q ∉ P := by simpa [q, mul_assoc] using ht
  have hwqC : w * q ∈ C := C.mul_mem_left w hqC
  have hle : key w ≤ key (w * q) := by
    intro a ha
    rw [key_mem, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ ((key_mem w a).mp ha)
  have heq : key w = key (w * q) :=
    eq_of_le_of_not_lt hle (hkey _ ⟨w * q, hwqC, hwqP, rfl⟩)
  have hstep (a : R) : a * w * q ∈ P → a * w ∈ P := by
    intro ha
    apply (key_mem w a).mp
    rw [heq, key_mem, ← mul_assoc]
    exact ha
  have hpow : ∀ n : ℕ, w * q ^ n ∉ P := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      intro hn
      apply ih
      rw [pow_succ, ← mul_assoc] at hn
      cases n with
      | zero => simpa using hstep 1 (by simpa using hn)
      | succ n =>
        rw [pow_succ, ← mul_assoc] at hn ⊢
        simpa [q, mul_assoc] using hstep (w * q ^ n * t) (by simpa [q, mul_assoc] using hn)
  exact ⟨q, hqC, fun n hn => hpow n (P.mul_mem_left _ hn)⟩

private theorem exists_stable_power_test (h : P_89.left R) (q : R) (T : Set R)
    (hT : ∀ r x : R, x ∈ T → r * x ∈ T) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ a : R,
      (∀ x ∈ T, (a * q ^ m) * x = 0) ↔ (∀ x ∈ T, (a * q ^ n) * x = 0) := by
  let key (n : ℕ) : LeftAnnihilatorPoset R :=
    ⟨leftAnnihilator ((q ^ n * ·) '' T), _, rfl⟩
  have key_mem (n : ℕ) (a : R) : a ∈ (key n : Ideal R) ↔
      ∀ x ∈ T, (a * q ^ n) * x = 0 := by
    change a ∈ leftAnnihilator ((q ^ n * ·) '' T) ↔ _
    simp [mul_assoc]
  have hmon : Monotone key := by
    intro n m hnm a ha
    rw [key_mem] at ha ⊢
    intro x hx
    rw [show m = n + (m - n) by omega, pow_add, mul_assoc a, mul_assoc, ← mul_assoc a]
    exact ha _ (hT _ _ hx)
  let := wellFoundedGT_leftAnnihilatorPoset h
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (⟨key, hmon⟩ : ℕ →o _)
  exact ⟨n, fun m hm a => by
    have heq : key n = key m := hn m hm
    rw [← key_mem, ← key_mem, heq]⟩

private theorem exists_stable_left_kernel (h : P_89.left R) (q : R) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ a : R, a * q ^ m = 0 ↔ a * q ^ n = 0 := by
  obtain ⟨n, hn⟩ := exists_stable_power_test h q Set.univ (fun _ _ _ => Set.mem_univ _)
  refine ⟨n, fun m hm a => ?_⟩
  have heq (k : ℕ) : (∀ x ∈ (Set.univ : Set R), a * q ^ k * x = 0) ↔ a * q ^ k = 0 :=
    ⟨fun h => by simpa using h 1 trivial, fun h x _ => by rw [h, zero_mul]⟩
  exact (heq m).symm.trans ((hn m hm a).trans (heq n))

private theorem exists_stable_right_kernel (h : P_89.right R) (q : R) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ a : R, q ^ m * a = 0 ↔ q ^ n * a = 0 := by
  obtain ⟨n, hn⟩ := exists_stable_left_kernel h (op q)
  exact ⟨n, fun m hm a => by simpa [← op_pow, ← op_mul] using hn m hm (op a)⟩

private theorem mul_eq_zero_of_powers_ne_zero (h : P_89.left R) (hu : P_105.left R) {q : R}
    (hpow : ∀ n : ℕ, q ^ n ≠ 0) : ∀ a : R, a * q = 0 → a = 0 := by
  obtain ⟨n, hn⟩ := exists_stable_left_kernel h q
  intro a ha
  by_contra hne
  have hAnn : leftAnnihilator ({q} : Set R) ≠ ⊥ := by
    intro heq
    exact hne (show a ∈ (⊥ : Ideal R) from heq ▸ mem_leftAnnihilator_singleton.mpr ha)
  obtain ⟨x, ⟨hx, hx'⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hu.2 _ _ (span_ne_bot (hpow n)) hAnn)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx
  apply hx0
  rw [← hb]
  apply (hn (n + 1) (Nat.le_succ n) b).mp
  rw [pow_succ, ← mul_assoc, hb]
  exact mem_leftAnnihilator_singleton.mp hx'

/-- The IN comparison on the ideals generated by `p²` and `p(1+d*p)p`.
The membership condition is written as an annihilator of the left ideal generated by `x`. -/
private theorem comparison (hIN : P_106.left R) {p x d : R}
    (hinj : Function.Injective fun y : R => y * p)
    (hstable : ∀ y : R, p * (p * y) = 0 → p * y = 0)
    (hpx : p * x = 0) (hd : ∀ r : R, (d * p) * r * x = 0) :
    p * (p * (d * x)) = 0 := by
  let v : R := p * (1 + p * d) * p
  let w : R := p * p
  have hw : w * (d * x) = p * (p * (d * x)) := by simp [w, mul_assoc]
  have hwv (a : R) : v * (a * x) = w * (a * x) := by
    have ha := hd a
    simp only [v, w, mul_add, add_mul, mul_one]
    rw [add_eq_left]
    calc
      (p * (p * d)) * p * (a * x) = p * (p * ((d * p) * a * x)) := by simp [mul_assoc]
      _ = 0 := by rw [ha, mul_zero, mul_zero]
  have hkill (z : R) (hz : z ∈ Ideal.span {w} ⊓ Ideal.span {v}) : z * (d * x) = 0 := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hz.1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz.2
    have hcan : a * p = b * p * (1 + p * d) := hinj <| by
      calc
        a * p * p = z := by simpa [w, mul_assoc] using ha
        _ = (b * p * (1 + p * d)) * p := by simpa [v, mul_assoc] using hb.symm
    calc
      z * (d * x) = b * (v * (d * x)) := by rw [← hb, mul_assoc]
      _ = b * (w * (d * x)) := by rw [hwv]
      _ = (b * p * (1 + p * d)) * x := by
        rw [mul_add, mul_one, add_mul, mul_assoc b p x, hpx, mul_zero, zero_add]
        simp [w, mul_assoc]
      _ = 0 := by rw [← hcan, mul_assoc, hpx, mul_zero]
  obtain ⟨y, z, hy, hz, heq⟩ := (hIN (Ideal.span {w}) (Ideal.span {v}) (d * x)).mp hkill
  have hpy := hstable y (by simpa [w, mul_assoc] using hy w (Ideal.subset_span (by simp)))
  have hpv : v * y = 0 := by simp [v, mul_assoc, hpy]
  have hzv := hz v (Ideal.subset_span (by simp))
  rw [← hw, ← hwv, heq, mul_add, hpv, hzv, add_zero]

private theorem essential_ker_of_stable {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hdim : HasFiniteUniformDimension R M) (f : M →ₗ[R] M) (g : M →ₗ[R] N)
    (hstable : ∀ a : M, f (f a) = 0 → f a = 0)
    (hker : LinearMap.ker f ≤ LinearMap.ker g) (hcomp : ∀ a : M, g (f a) = 0) :
    IsEssential (LinearMap.ker g) := by
  let fTo : M →ₗ[R] LinearMap.range f := f.codRestrict _ (fun x => ⟨x, rfl⟩)
  let fEnd : LinearMap.range f →ₗ[R] LinearMap.range f := fTo.comp (LinearMap.range f).subtype
  have hfEnd : Function.Injective fEnd := by
    refine (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, ⟨y, rfl⟩⟩ hx
    apply Subtype.ext
    exact hstable y (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
  have hd : HasFiniteUniformDimension R (LinearMap.range f) :=
    PIRules.hasFiniteUniformDimension_of_injective (LinearMap.range f).subtype
      Subtype.val_injective hdim
  refine IsEssential.mono ?_ (essential_comap fTo
    (GoldieQuotientHelpers.isEssential_range_of_injective hd hfEnd))
  intro a ha
  obtain ⟨⟨z, y, rfl⟩, hz⟩ := LinearMap.mem_range.mp ha
  have he : f (f y) = f a := congrArg Subtype.val hz
  have hk : a - f y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hg := LinearMap.mem_ker.mp (hker hk)
  rw [map_sub, hcomp, sub_zero] at hg
  exact hg

private theorem eq_zero_of_left_mul_eq_zero (hACC : P_89.left R) (hACCr : P_89.right R)
    (hIN : P_106.left R) (hu : P_105.left R) {U : Ideal R} (hU : U ≠ ⊥)
    (hmax : ∀ V : Ideal R, V ≠ ⊥ → V ≤ U →
      leftAnnihilator (V : Set R) = leftAnnihilator (U : Set R))
    {q : R} (hq : ∀ n : ℕ, q ^ n ∉ leftAnnihilator (U : Set R)) :
    ∀ x : R, q * x = 0 → x = 0 := by
  classical
  intro x hx
  by_contra hx₀
  let T : Ideal R := Ideal.span {x}
  let J : Submodule R R := leftAnnihilator (T : Set R)
  let D := R ⧸ J
  let π : R →ₗ[R] D := J.mkQ
  have hπ (a : R) : π a = 0 ↔ a ∈ J := Submodule.Quotient.mk_eq_zero J
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective J
  have hxT : x ∈ T := Ideal.subset_span (by simp)
  have hπ₁ : π 1 ≠ 0 := fun h => hx₀ (by simpa using (hπ 1).mp h x hxT)
  have hJ (d r : R) (hd : d ∈ J) : d * r ∈ J := by
    intro a ha
    rw [mul_assoc]
    exact hd _ (T.mul_mem_left _ ha)
  let g (a : R) (ha : a ∈ T) : D →ₗ[R] R :=
    J.liftQ (LinearMap.mulRight R a) (fun d hd => hd _ ha)
  have hg (a : R) (ha : a ∈ T) (d : R) : g a ha (π d) = d * a := rfl
  obtain ⟨F, hFT, hF⟩ := AnnihilatorTransfer.exists_finset_leftAnnihilator_eq hACCr (T : Set R)
  let G : D →ₗ[R] (F → R) := LinearMap.pi fun a => g a (hFT a.property)
  have hG : Function.Injective G := by
    refine LinearMap.ker_eq_bot.mp ?_
    rw [Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨a, rfl⟩ := hsurj a
    refine (hπ a).mpr ?_
    change a ∈ leftAnnihilator (T : Set R)
    rw [← hF]
    intro y hy
    exact congrFun (LinearMap.mem_ker.mp ha) ⟨y, hy⟩
  have hRdim : HasFiniteUniformDimension R R := hasFiniteUniformDimension_of_inf_ne_bot hu.2
  have hDdim : HasFiniteUniformDimension R D := by
    let e : (F → R) ≃ₗ[R] (Fin F.card → R) :=
      LinearEquiv.funCongrLeft R R F.equivFin.symm
    exact PIRules.hasFiniteUniformDimension_of_injective (e.toLinearMap.comp G)
      (e.injective.comp hG) (hasFiniteUniformDimension_pi_fin hRdim _)
  let endMul (a : R) : D →ₗ[R] D :=
    J.liftQ (π.comp (LinearMap.mulRight R a)) (fun d hd => (hπ _).mpr (hJ d a hd))
  have hend (a d : R) : endMul a (π d) = π (d * a) := rfl
  obtain ⟨k, hk⟩ := exists_stable_power_test hACC q (T : Set R) (fun r _ ha => T.mul_mem_left r ha)
  obtain ⟨j, hj⟩ := exists_stable_right_kernel hACCr q
  let n := max j k + 1
  let p := q ^ n
  have hjn : j ≤ n := by dsimp [n]; omega
  have hkn : k ≤ n := by dsimp [n]; omega
  have hn : n ≠ 0 := by simp [n]
  have hpx : p * x = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [p, hm, pow_succ, mul_assoc, hx]
  have hp2 : p * p ∉ leftAnnihilator (U : Set R) := by simpa [p, pow_add] using hq (n + n)
  have hinj : Function.Injective fun a : R => a * p := by
    intro a b hab
    refine sub_eq_zero.mp (mul_eq_zero_of_powers_ne_zero hACC hu (q := p)
      (fun m h => hq (n * m) (by rw [pow_mul, ← show p = q ^ n from rfl, h]; exact Submodule.zero_mem _))
      _ ?_)
    exact sub_mul a b p |>.trans (sub_eq_zero.mpr hab)
  have hstable (a : R) (ha : p * (p * a) = 0) : p * a = 0 := by
    rw [← mul_assoc, show p * p = q ^ (n + n) by simp [p, pow_add]] at ha
    exact (hj n hjn a).mpr ((hj (n + n) (by omega) a).mp ha)
  have hkill (d : R) (hd : d * p ∈ J) : d * x = 0 := by
    refine eq_zero_of_mul_all_mul_eq_zero hu hU hmax hp2 fun r => ?_
    have hrd : (r * d) * p ∈ J := by rw [mul_assoc]; exact J.smul_mem r hd
    have hc := comparison hIN hinj hstable hpx (d := r * d)
      (fun t => hJ _ t hrd _ hxT)
    simpa [mul_assoc] using hc
  have hEss : IsEssential (LinearMap.ker (g x hxT)) := by
    apply essential_ker_of_stable hDdim (endMul p) (g x hxT)
    · intro a ha
      obtain ⟨a, rfl⟩ := hsurj a
      rw [hend, hend, hπ, mul_assoc, show p * p = q ^ (n + n) by simp [p, pow_add]] at ha
      rw [hend, hπ]
      exact (hk n hkn a).mpr ((hk (n + n) (by omega) a).mp ha)
    · intro a ha
      obtain ⟨a, rfl⟩ := hsurj a
      rw [LinearMap.mem_ker, hend, hπ] at ha
      rw [LinearMap.mem_ker, hg x hxT]
      exact hkill a ha
    · intro a
      obtain ⟨a, rfl⟩ := hsurj a
      rw [hend, hg x hxT, mul_assoc, hpx, mul_zero]
  have hall (z : R) (hz : z ∈ T) : IsEssential (LinearMap.ker (g z hz)) := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
    subst z
    refine IsEssential.mono ?_ (essential_comap (endMul r) hEss)
    intro a ha
    obtain ⟨a, rfl⟩ := hsurj a
    change endMul r (π a) ∈ LinearMap.ker (g x hxT) at ha
    rw [LinearMap.mem_ker, hend, hg x hxT] at ha
    rw [LinearMap.mem_ker, hg _ hz, ← mul_assoc]
    exact ha
  have hEssF : IsEssential (F.inf fun z => LinearMap.ker (if hz : z ∈ T then g z hz else 0)) :=
    Finset.inf_induction isEssential_top (fun _ h₁ _ h₂ => essential_inf h₁ h₂)
      (fun z hz => by
        have hzt : z ∈ T := hFT hz
        rw [dite_eq_left hzt]
        exact hall z hzt)
  have hzero : (F.inf fun z => LinearMap.ker (if hz : z ∈ T then g z hz else 0)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply hG
    ext z
    have hz := (Finset.inf_le (f := fun z => LinearMap.ker (if hz : z ∈ T then g z hz else 0))
      z.property : _ ≤ _) ha
    have hzT : (z : R) ∈ T := hFT z.property
    rw [dite_eq_left hzT, LinearMap.mem_ker] at hz
    rw [map_zero]
    exact hz
  have htop : (⊤ : Submodule R D) ≠ ⊥ := by
    intro h
    exact hπ₁ (show π 1 ∈ (⊥ : Submodule R D) from h ▸ Submodule.mem_top)
  exact (hEssF ⊤ htop) (by rw [hzero, bot_inf_eq])

/-- A uniform left IN ring with both annihilator ACCs is left Ore. -/
theorem p94_left_of_uniform (hACC : P_89.left R) (hACCr : P_89.right R)
    (hIN : P_106.left R) (hu : P_105.left R) : P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun r s => ?_⟩
  obtain ⟨U, hU, hmax⟩ := exists_maximal_annihilator hACC hu
  let C : Ideal R := Submodule.comap (LinearMap.mulRight R r) (Ideal.span {(s : R)})
  obtain ⟨q, hqC, hq⟩ := exists_nonnilpotent_mod_annihilator hACC hu hU hmax
    (C := C) (ore_colon_not_le_annihilator hIN hU r s)
  have hpow : ∀ n : ℕ, q ^ n ≠ 0 := fun n hn =>
    hq n (hn.symm ▸ (leftAnnihilator (U : Set R)).zero_mem)
  have hreg : q ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff.mpr
    ⟨eq_zero_of_left_mul_eq_zero hACC hACCr hIN hu hU hmax hq,
      mul_eq_zero_of_powers_ne_zero hACC hu hpow⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (show q * r ∈ Ideal.span {(s : R)} from hqC)
  exact ⟨⟨q, hreg⟩, b, hb.symm⟩

end DartLean.IkedaNakayamaOre
