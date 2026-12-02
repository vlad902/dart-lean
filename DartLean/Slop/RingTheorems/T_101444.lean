module

public import DartLean.Slop.PIRPrimaryOre.Deep
public import DartLean.Slop.Divisibility.PIRSocleFactor
public import DartLean.Slop.PI.PISemiprimeNoetherian
public import DartLean.Slop.Products.PiSocleEssential
public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.Socle.SocleAtom
public import DartLean.Slop.Socle.Brauer

@[expose] public section

/-! # The essential socle of a left Kasch PI left principal ideal ring

Reduce to primary factors. The last nonzero power of the nilpotent radical
is essential, and its cyclic presentation over the prime quotient has kernel
zero or containing a regular element, by the rank argument. In the first case,
a minimal left ideal in that power makes the prime quotient semisimple. In the
second case, reverse divisibility of principal ideals above a regular element
to use opposite Noetherianity of the prime PI quotient. This gives finite length
of the last layer and hence essential socle and finite cogeneration.

Jategaonkar's *Left Principal Ideal Rings* (1970), II.4–6, supplies the
decomposition and rank method. The implication proved here combines those
ingredients with the semiprime PI theorem and a principal ideal argument. No published
source for the full implication is known.
-/

universe u

namespace DartLean.PIRKaschSocle

/-! ## The last radical layer of a primary left principal ideal ring

For a nilpotent ideal `W = Rw` with prime quotient, apply the rank argument to
the ideals defined by `w^m x w^j = 0` for `m+j=k`, where `W^k` is the last
nonzero power. For positive `m,j` these annihilators are precisely `W`.
The case `m=k` follows from primeness and the case `m=0` shows that the
annihilator of the last generator is zero or contains a regular residue class.
-/

open _root_.Ideal PIRPrimaryOre

variable {R : Type*} [Ring R] [IsPrincipalIdealRing R]
variable (W : Ideal R) [W.IsTwoSided] {w : R} (hw : W = Ideal.span {w})

include hw in
private theorem exists_coeff_pow_mul (k : ℕ) {c : R} {t : ℕ} (ht : W ^ t = ⊥)
    (hc : Ideal.Quotient.mk W c ∈ nonZeroDivisors (R ⧸ W)) (hk : k ≠ 0) :
    ∃ b, b * w ^ k * c = w ^ k := by
  obtain ⟨a, ha⟩ := PIRPrimaryOre.exists_mul_mul_eq W hw ht hc
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨b, hb⟩ := PIRPrimaryOre.exists_pow_mul_eq_mul W hw n a
  refine ⟨b, ?_⟩
  calc b * w ^ (n + 1) * c = (w ^ n * a) * w * c := by rw [pow_succ, ← mul_assoc b, ← hb]
    _ = w ^ (n + 1) := by rw [pow_succ, mul_assoc (w ^ n), mul_assoc (w ^ n), ha]

variable {m j : ℕ}

/-- The left ideal of coefficients killed by the two indicated powers. -/
def sandwich : Ideal R where
  carrier := {r | w ^ m * r * w ^ j = 0}
  add_mem' ha hb := by
    change w ^ m * _ * w ^ j = 0 at ha hb ⊢
    rw [mul_add, add_mul, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' a x hx := by
    change w ^ m * x * w ^ j = 0 at hx
    change w ^ m * (a * x) * w ^ j = 0
    obtain ⟨b, hb⟩ := PIRPrimaryOre.exists_pow_mul_eq_mul W hw m a
    rw [← mul_assoc, hb, mul_assoc b, mul_assoc b, hx, mul_zero]

omit [IsPrincipalIdealRing R] in
@[simp]
theorem mem_sandwich {x : R} :
    x ∈ sandwich (m := m) (j := j) W hw ↔ w ^ m * x * w ^ j = 0 := Iff.rfl

omit [IsPrincipalIdealRing R] in
theorem le_sandwich (hk : W ^ (m + j + 1) = ⊥) (hj : j ≠ 0) :
    W ≤ sandwich (m := m) (j := j) W hw := by
  intro x hx
  rw [mem_sandwich]
  have hx' : x ∈ W ^ 1 := by rwa [Submodule.pow_one]
  have h := PIRPrimaryOre.mul_mem_pow W hj
    (PIRPrimaryOre.mul_mem_pow W one_ne_zero (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw m) hx')
    (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw j)
  rwa [show m + 1 + j = m + j + 1 by omega, hk, Submodule.mem_bot] at h

theorem sandwich_eq_of_no_regular (hk : W ^ (m + j + 1) = ⊥) (hj : j ≠ 0)
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (hreg : ∀ x ∈ sandwich (m := m) (j := j) W hw,
      Ideal.Quotient.mk W x ∉ nonZeroDivisors (R ⧸ W)) :
    sandwich (m := m) (j := j) W hw = W := by
  classical
  let A := R ⧸ W
  let π := Ideal.Quotient.mk W
  let : IsPrincipalIdealRing (R ⧸ W) :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  let L := sandwich (m := m) (j := j) W hw
  let X := L.map π
  have hmem : ∀ x : R, π x ∈ X ↔ x ∈ L := by
    intro x
    refine ⟨fun hx => ?_, Ideal.mem_map_of_mem π⟩
    obtain ⟨y, hy, he⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hx
    have hxy := Ideal.Quotient.eq.mp he
    have := L.sub_mem hy (le_sandwich W hw hk hj hxy)
    rwa [sub_sub_cancel] at this
  choose s hs using (Ideal.Quotient.mk_surjective (I := W))
  choose b hb using PIRPrimaryOre.exists_pow_mul_eq_mul W hw j
  let τ : A → A := fun a => π (b (s a))
  have hlift : ∀ r y : R, π r = π y → w ^ (m + j) * r = w ^ (m + j) * y := by
    intro r y he
    have hz := PIRPrimaryOre.pow_mul_eq_zero W hw hk (Ideal.Quotient.eq.mp he)
    simpa only [mul_sub, sub_eq_zero] using hz
  have heval : ∀ a : A, w ^ m * b (s a) * w ^ j = w ^ (m + j) * s a := by
    intro a
    rw [mul_assoc, ← hb, ← mul_assoc, ← pow_add]
  have hX0 : X = ⊥ := by
    apply PIRPrimaryOre.eq_bot_of_rankTrick (prime_quotient W hprime) X
      (fun a ha => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hreg x ((hmem x).mp ha)) τ
    · change π (b (s 1) - 1) ∈ X
      apply (hmem _).mpr
      rw [mem_sandwich, mul_sub, sub_mul, heval, mul_one, ← pow_add, sub_eq_zero]
      simpa only [mul_one] using hlift (s 1) 1 ((hs 1).trans (map_one π).symm)
    · intro a a'
      change π (b (s (a + a')) - (b (s a) + b (s a'))) ∈ X
      apply (hmem _).mpr
      rw [mem_sandwich, mul_sub, sub_mul, mul_add, add_mul, heval, heval, heval, sub_eq_zero,
        ← mul_add]
      apply hlift
      change Ideal.Quotient.mk W (s (a + a')) = Ideal.Quotient.mk W (s a + s a')
      rw [hs, map_add, hs, hs]
    · intro a a'
      change π (b (s (a * a')) - b (s a) * b (s a')) ∈ X
      apply (hmem _).mpr
      rw [mem_sandwich, mul_sub, sub_mul, heval, sub_eq_zero]
      rw [mul_assoc (w ^ m), mul_assoc (b (s a)), ← hb, ← mul_assoc (b (s a)), ← hb,
        ← mul_assoc (w ^ m), ← mul_assoc (w ^ m), ← pow_add, mul_assoc (w ^ (m + j))]
      apply hlift
      change Ideal.Quotient.mk W (s (a * a')) = Ideal.Quotient.mk W (s a * s a')
      rw [hs, map_mul, hs, hs]
    · intro a ha r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      change π (x * b (s r)) ∈ X
      apply (hmem _).mpr
      have hz := (mem_sandwich W hw).mp ((hmem _).mp ha)
      rw [mem_sandwich, mul_assoc (w ^ m), mul_assoc x, ← hb, ← mul_assoc x,
        ← mul_assoc (w ^ m), ← mul_assoc (w ^ m), hz, zero_mul]
    · intro c hc
      have hcs : π (s c) ∈ nonZeroDivisors A := by rwa [hs]
      obtain ⟨d, hd⟩ := exists_coeff_pow_mul W hw j hk hcs hj
      refine ⟨π d, ?_⟩
      change π (1 - d * b (s c)) ∈ X
      apply (hmem _).mpr
      rw [mem_sandwich, mul_sub, sub_mul, mul_one, mul_assoc (w ^ m), mul_assoc d, ← hb,
        ← mul_assoc d, hd, sub_self]
  refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (le_sandwich W hw hk hj)
  have h := (hmem x).mpr hx
  rwa [hX0, Submodule.mem_bot] at h

/-- If both displayed powers are positive, no regular residue is in the sandwich annihilator. -/
theorem sandwich_eq (hk : W ^ (m + j + 1) = ⊥) (hm : m ≠ 0) (hj : j ≠ 0)
    (hwk : w ^ (m + j) ≠ 0)
    (hprime : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) :
    sandwich (m := m) (j := j) W hw = W := by
  apply sandwich_eq_of_no_regular W hw hk hj hprime
  intro x hx hxreg
  obtain ⟨a, ha⟩ := exists_coeff_pow_mul W hw m hk hxreg hm
  apply hwk
  rw [pow_add, ← ha, mul_assoc a, mul_assoc a, (mem_sandwich W hw).mp hx, mul_zero]

end DartLean.PIRKaschSocle

namespace DartLean

open _root_.Ideal PIRPrimaryOre PIRKaschSocle MulOpposite

variable {R : Type u} [Ring R]

private theorem leftSocle_ne_bot_of_kasch_pi {ι : Type u} (B : ι → Type u)
    [∀ i, Ring (B i)] (hk : P_81.left (∀ i, B i)) (i : ι) [Nontrivial (B i)] :
    Ring.socle (B i) ≠ ⊥ := by
  classical
  let A := ∀ j, B j
  let π := Pi.evalRingHom B i
  obtain ⟨K, hK, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (B i)) bot_ne_top
  let M := B i ⧸ K
  let : Module A M := Module.compHom M π
  let g : M →ₛₗ[π] M :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : RingHomSurjective π := ⟨fun a => ⟨Pi.single i a, by simp [π]⟩⟩
  have hs : IsSimpleModule (B i) M := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hK)
  have hs' : IsSimpleModule A M :=
    (LinearMap.isSimpleModule_iff_of_bijective g Function.bijective_id).mpr hs
  obtain ⟨V, hV, ⟨f⟩⟩ := hk M hs'
  have := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let x := f m
  have hx : (x : A) ∈ Ring.socle A := TauCeti.le_socle hV x.property
  have hx0 : (x : A) ≠ 0 := fun h => by
    apply hm
    apply f.injective
    rw [map_zero]
    exact Subtype.ext h
  have hfix : Pi.single i (1 : B i) * (x : A) = x := by
    have hsmul : Pi.single i (1 : B i) • m = m := by
      change π (Pi.single i 1) • m = m
      simp [π]
    exact congrArg Subtype.val (by simpa only [map_smul] using congrArg f hsmul)
  intro hbot
  have hxi : (x : A) i ∈ Ring.socle (B i) :=
    ((Ideal.mem_pi _ _).mp (PiSocle.socle_le_pi hx)) i
  rw [hbot, Submodule.mem_bot] at hxi
  have hzero : (x : A) = 0 := by
    rw [← hfix]
    funext j
    by_cases h : j = i
    · subst j
      simp [hxi]
    · simp [Pi.single_eq_of_ne h]
  exact hx0 hzero

private theorem lastPower_contains_left_annihilator [IsPrincipalIdealRing R]
    (W : Ideal R) [W.IsTwoSided] {w : R} (hw : W = Ideal.span {w}) {k : ℕ}
    (hk : W ^ (k + 1) = ⊥) (hwk : w ^ k ≠ 0)
    (hp : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    {x : R} (hx : w * x = 0) : x ∈ W ^ k := by
  suffices hh : ∀ j ≤ k, x ∈ W ^ j from hh _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact (Submodule.mem_top : x ∈ (⊤ : Ideal R))
  | succ j ih =>
    intro hle
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hle)
    by_cases hj : j = 0
    · subst j
      have hwkx : w ^ k * x = 0 := by
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_assoc, hx, mul_zero]
      rw [Submodule.pow_one]
      exact PIRPrimaryOre.mem_of_pow_mul_eq_zero W hp hw hk hwk hwkx
    · have hmem := ih (Nat.le_of_succ_le hle)
      rw [PIRGradedPrime.pow_eq_span hw] at hmem
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
      have hmpos : m ≠ 0 := by omega
      have hz : w ^ m * y * w ^ j = 0 := by
        have hwm : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hwm, pow_succ, mul_assoc (w ^ (m - 1)), mul_assoc (w ^ (m - 1)),
          mul_assoc w, hx, mul_zero]
      have hY := (mem_sandwich W hw).mpr hz
      have hs := sandwich_eq W hw (m := m) (j := j) (by rwa [add_comm m j, ← hm])
        hmpos hj (by rwa [add_comm m j, ← hm]) hp
      rw [hs] at hY
      have h := PIRPrimaryOre.mul_mem_pow W hj (by rwa [Submodule.pow_one] : y ∈ W ^ 1)
        (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw j)
      rwa [Nat.add_comm] at h

private theorem essential_lastPower [IsPrincipalIdealRing R]
    (W : Ideal R) [W.IsTwoSided] {w : R} (hw : W = Ideal.span {w}) {k : ℕ}
    (hk : W ^ (k + 1) = ⊥) (hwk : w ^ k ≠ 0)
    (hp : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) :
    IsEssential (W ^ k) := by
  classical
  intro L hL hmeet
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hw0 : w ^ (k + 1) = 0 := by
    have h := PIRPrimaryOre.pow_mem_pow_of_eq_span W hw (k + 1)
    rwa [hk, Submodule.mem_bot] at h
  have hex : ∃ n, w ^ (n + 1) * x = 0 := ⟨k, by rw [hw0, zero_mul]⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  have hy : w * (w ^ n * x) = 0 := by rwa [← mul_assoc, ← pow_succ']
  have hy0 : w ^ n * x ≠ 0 := by
    intro h
    cases hn' : n with
    | zero => exact hx0 (by simpa [hn'] using h)
    | succ n' => exact Nat.find_min hex (by omega : n' < n) (by simpa [hn'] using h)
  have hyL : w ^ n * x ∈ L := L.smul_mem _ hx
  have hyW := lastPower_contains_left_annihilator W hw hk hwk hp hy
  apply hy0
  have hh : w ^ n * x ∈ W ^ k ⊓ L := ⟨hyW, hyL⟩
  rwa [hmeet, Submodule.mem_bot] at hh

private theorem artinian_quotient_of_regular {A : Type*} [Ring A] [IsPrincipalIdealRing A]
    [IsNoetherianRing Aᵐᵒᵖ] (hp : P_9 A) {X : Ideal A} {c : A} (hc : c ∈ X)
    (hreg : c ∈ nonZeroDivisors A) : IsArtinian A (A ⧸ X) := by
  classical
  let F : Submodule A (A ⧸ X) → Ideal A := fun L => Submodule.comap X.mkQ L
  choose x hx using fun L : Submodule A (A ⧸ X) => (IsPrincipalIdealRing.principal (F L)).principal
  have hx' : ∀ L, F L = Ideal.span {x L} := hx
  have hc' : ∀ L, c ∈ Ideal.span {x L} := by
    intro L
    rw [← hx' L]
    change X.mkQ c ∈ L
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).mpr hc]
    exact L.zero_mem
  choose a ha using fun L => Ideal.mem_span_singleton'.mp (hc' L)
  have hxreg : ∀ L, x L ∈ nonZeroDivisors A := fun L =>
    PIRPrimaryOre.mem_nonZeroDivisors_of_right hp hasFiniteUniformDimension_of_isNoetherian
      fun t ht => (mem_nonZeroDivisors_iff.mp hreg).1 t (by rw [← ha L, mul_assoc, ht, mul_zero])
  have hareg : ∀ L, a L ∈ nonZeroDivisors A := fun L =>
    PIRPrimaryOre.mem_nonZeroDivisors_of_left hp fun t ht =>
      (mem_nonZeroDivisors_iff.mp hreg).2 t (by rw [← ha L, ← mul_assoc, ht, zero_mul])
  let D : Submodule A (A ⧸ X) → (Ideal Aᵐᵒᵖ)ᵒᵈ := fun L => Ideal.span {op (a L)}
  have hD : StrictMono D := by
    intro U V huv
    have hUV : F U < F V := Submodule.comap_strictMono_of_surjective (Submodule.mkQ_surjective X) huv
    have hxUV : x U ∈ Ideal.span {x V} :=
      by
        rw [← hx' V]
        apply hUV.le
        rw [hx' U]
        exact Ideal.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxUV
    have hab : a V = a U * b := by
      apply sub_eq_zero.mp
      apply (mem_nonZeroDivisors_iff.mp (hxreg V)).2
      rw [sub_mul, ha V, mul_assoc, hb, ha U, sub_self]
    change (Ideal.span {op (a V)} : Ideal Aᵐᵒᵖ) < Ideal.span {op (a U)}
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨op b, by rw [← op_mul, hab]⟩)) ?_
    intro hrev
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
      (hrev (Ideal.mem_span_singleton_self (op (a U))))
    have hd' : a U = a V * d.unop := by simpa only [unop_mul, unop_op] using
      (congrArg unop hd).symm
    have hxrev : x V = d.unop * x U := by
      apply sub_eq_zero.mp
      apply (mem_nonZeroDivisors_iff.mp (hareg V)).1
      rw [mul_sub, ha V, ← mul_assoc, ← hd', ha U, sub_self]
    apply hUV.not_ge
    rw [hx' U, hx' V]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨d.unop, hxrev.symm⟩)
  let : WellFoundedGT (Ideal Aᵐᵒᵖ) := Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  exact hD.wellFoundedLT

private theorem isEssential_socle_of_primary [IsPrincipalIdealRing R] [Nontrivial R]
    (W : Ideal R) [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (hp : ∀ x y : R, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W)
    (hpi : P_51 R) (h100 : Ring.socle R ≠ ⊥) : P_101.left R := by
  classical
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal W).principal
  have hex : ∃ n, w ^ (n + 1) = 0 := by
    refine ⟨t, ?_⟩
    have ht' : w ^ t = 0 := Ideal.span_singleton_eq_bot.mp
      (PIRGradedPrime.pow_eq_span hw t ▸ ht)
    rw [pow_succ, ht', zero_mul]
  let k := Nat.find hex
  have h0 : w ^ (k + 1) = 0 := Nat.find_spec hex
  have hwk : w ^ k ≠ 0 := by
    intro hz
    cases hk : k with
    | zero => exact (one_ne_zero : (1 : R) ≠ 0) (by rwa [hk, pow_zero] at hz)
    | succ n => exact Nat.find_min hex (by omega : n < k) (by simpa [hk] using hz)
  have hk : W ^ (k + 1) = ⊥ := by rw [PIRGradedPrime.pow_eq_span hw, h0, Ideal.span_singleton_eq_bot]
  let A := R ⧸ W
  let π := Ideal.Quotient.mk W
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hpA : P_9 A := prime_quotient W hp
  have hpiA := P51.P_51_of_surjective π Ideal.Quotient.mk_surjective hpi
  let N := W ^ k
  have hNJ : ∀ z ∈ W, ∀ x ∈ N, z * x = 0 := by
    intro z hz x hx
    change x ∈ W ^ k at hx
    rw [PIRGradedPrime.pow_eq_span hw] at hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [← mul_assoc]
    have h : (z * a) * w ^ k ∈ W ^ (k + 1) := by
      rw [Ideal.IsTwoSided.pow_succ]
      exact Submodule.mul_mem_mul (Ideal.mul_mem_right a W hz)
        (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw k)
    rwa [hk, Submodule.mem_bot] at h
  let htor : Module.IsTorsionBySet R N W := fun x z => Subtype.ext (hNJ _ z.property _ x.property)
  let modA := htor.module
  let f : A →ₗ[A] N := LinearMap.quotientOfRestrictScalars
    (W.liftQ ((LinearMap.mulRight R (w ^ k)).codRestrict N
      (fun r => N.smul_mem r (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw k))) (by
        intro r hr
        apply LinearMap.mem_ker.mpr
        exact Subtype.ext (hNJ r hr _ (PIRPrimaryOre.pow_mem_pow_of_eq_span W hw k))))
  have hf : ∀ x : R, (f (π x) : R) = x * w ^ k := fun _ => rfl
  have hfs : Function.Surjective f := by
    intro x
    have hx : (x : R) ∈ Ideal.span {w ^ k} := PIRGradedPrime.pow_eq_span hw k ▸ x.property
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨π r, Subtype.ext ((hf r).trans hr)⟩
  by_cases hker : LinearMap.ker f = ⊥
  · have hfi : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    let e := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
    have hle : Ring.socle R ≤ N := by
      intro x hx
      have hwJ : w ∈ Ring.jacobson R :=
        le_jacobson_of_isNilpotent ⟨t, ht⟩ (hw ▸ Ideal.mem_span_singleton_self w)
      exact lastPower_contains_left_annihilator W hw hk hwk hp (jacobson_mul_socle_eq_zero hwJ hx)
    obtain ⟨V, hV, hVS⟩ := SocleAtom.exists_isAtom_le_of_le_socle le_rfl h100
    let VN := Submodule.comap N.subtype V
    have hVN : IsSimpleModule R VN := by
      have hr : Submodule.map N.subtype VN = V := by
        rw [Submodule.map_comap_eq, N.range_subtype, inf_eq_right.mpr (hVS.trans hle)]
      have hs := isSimpleModule_iff_isAtom.mpr hV
      exact IsSimpleModule.congr ((Submodule.equivMapOfInjective _ N.injective_subtype VN).trans
        (LinearEquiv.ofEq _ _ hr))
    let VA : Submodule (R ⧸ W) N := Submodule.ofRestrictScalars VN
    have hVA : IsSimpleModule A VA := by
      apply isSimpleModule_iff_isAtom.mpr
      exact ((submoduleOrderIso (R := R) (J := W) (M := N)).symm.isAtom_iff VN).mpr
        (isSimpleModule_iff_isAtom.mp hVN)
    let I : Ideal A := Submodule.map e.symm.toLinearMap VA
    have hI : IsSimpleModule A I :=
      IsSimpleModule.congr (e.symm.submoduleMap VA).symm
    have hSoc : Ring.socle A ≠ ⊥ := fun h =>
      (isSimpleModule_iff_isAtom.mp hI).1 (le_bot_iff.mp (h ▸ TauCeti.le_socle hI))
    have hss := isSemisimpleRing_of_semiprime_of_socle (Goldie.semiprime_of_prime hpA)
      (Goldie.isEssential_of_prime hpA (fun _ hx r => Ideal.mul_mem_right r _ hx) hSoc) (Ring.socle A).fg_of_isNoetherianRing
    let : IsArtinianRing R := PIRSimpleInjective.isArtinianRing_of_isSemisimpleRing_quotient W ht hss
    exact isEssential_socle_of_isArtinianRing R
  · have hk0 : k ≠ 0 := by
      intro hz
      apply hker
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r * w ^ k = 0 := (hf r).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      have hr0 : r = 0 := by simpa only [hz, pow_zero, mul_one] using hr
      simp [hr0]
    have hc : ∃ c ∈ LinearMap.ker f, c ∈ nonZeroDivisors A := by
      by_contra! h
      have hW : sandwich (m := 0) (j := k) W hw = W :=
        sandwich_eq_of_no_regular W hw (by simpa using hk) hk0 hp fun x hx => h _ (by
          apply LinearMap.mem_ker.mpr
          apply Subtype.ext
          change (f (π x) : R) = 0
          rw [hf]
          simpa only [pow_zero, one_mul] using (mem_sandwich W hw).mp hx)
      apply hker
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r ∈ sandwich (m := 0) (j := k) W hw :=
        (mem_sandwich W hw).mpr (by
          rw [pow_zero, one_mul, ← hf]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      rw [hW] at hr
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    obtain ⟨c, hc, hcreg⟩ := hc
    let : IsNoetherianRing Aᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv A (RingEquiv.opOp A)
    let : IsNoetherianRing Aᵐᵒᵖ :=
      PISemiprimeNoetherian.isNoetherianRing_of_right (P_11.symmetric (Goldie.semiprime_of_prime hpA))
        (P_51.symmetric hpiA)
    have hArt : IsArtinian A (A ⧸ LinearMap.ker f) := artinian_quotient_of_regular hpA hc hcreg
    let : IsArtinian A N := isArtinian_of_linearEquiv (LinearMap.quotKerEquivOfSurjective f hfs)
    let : IsArtinian R N := (submoduleOrderIso (R := R) (J := W) (M := N)).symm.strictMono.wellFoundedLT
    intro L hL hmeet
    have hNL := essential_lastPower W hw hk hwk hp L hL
    obtain ⟨x, ⟨hxN, hxL⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNL
    let U := Submodule.comap N.subtype L
    have hU : U ≠ ⊥ := by
      intro hz
      have hh : (⟨x, hxN⟩ : N) ∈ U := hxL
      rw [hz, Submodule.mem_bot] at hh
      exact hx0 (congrArg Subtype.val hh)
    obtain ⟨V, ⟨hV0, hVU⟩, hmin⟩ := IsArtinian.set_has_minimal (R := R) (M := N)
      {V : Submodule R N | V ≠ ⊥ ∧ V ≤ U} ⟨U, hU, le_rfl⟩
    have hV : IsAtom V :=
      ⟨hV0, fun S hS => by
        by_contra hS0
        exact hmin S ⟨hS0, hS.le.trans hVU⟩ hS⟩
    have hVmap : IsAtom (Submodule.map N.subtype V) := by
      apply isAtom_map_of_isAtom _ hV
      intro h
      exact hV0 (Submodule.map_injective_of_injective N.injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    have hVS := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hVmap)
    have hVL : Submodule.map N.subtype V ≤ L := Submodule.map_le_iff_le_comap.mpr hVU
    exact hVmap.1 (le_bot_iff.mp (hmeet ▸ le_inf hVS hVL))

private theorem essential_socle_of_kasch_PI (h81 : P_81.left R) (h66 : P_66.left R)
    (hpi : P_51 R) : P_101.left R := by
  let : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : IsArtinianRing R := Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)
    exact isEssential_socle_of_isArtinianRing R
  obtain ⟨ι, _, T, hT, ⟨e⟩, hprimary⟩ := PIRSocleFactor.exists_primary_decomposition (R := R)
  have hk := P_81.well_defined e h81
  refine P_101.well_defined e.symm (PiSocle.P_101_pi fun i => ?_)
  let B := R ⧸ T i
  rcases subsingleton_or_nontrivial B with hB | hB
  · let : IsArtinianRing B := Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _)
    exact isEssential_socle_of_isArtinianRing B
  obtain ⟨W, hW, ⟨t, ht⟩, hp⟩ := hprimary i
  let : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  have hpi' := P51.P_51_of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective hpi
  exact isEssential_socle_of_primary W ht hp hpi' (leftSocle_ne_bot_of_kasch_pi _ hk i)

/-- A left Kasch PI left principal ideal ring has essential left socle and is left finitely
cogenerated. -/
@[dart_ring_theorem]
theorem T_101444 : P_81.left R ∧ P_66.left R ∧ P_51 R → P_101.left R ∧ P_103.left R := by
  rintro ⟨h81, h66, hpi⟩
  let : IsPrincipalIdealRing R := h66
  have hs := essential_socle_of_kasch_PI h81 h66 hpi
  exact ⟨hs, T_212.mpr ⟨hs, (Ring.socle R).fg_of_isNoetherianRing⟩⟩

/-- The opposite-ring version. -/
theorem T_101444_mirror : P_81.right R ∧ P_66.right R ∧ P_51 R → P_101.right R ∧ P_103.right R :=
  fun ⟨h81, h66, hpi⟩ => T_101444 (R := Rᵐᵒᵖ) ⟨h81, h66, P_51.symmetric hpi⟩

end DartLean
