module

public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Radicals.FibredChainCore
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # Corners of semiprime self-injective rings; serial semiprime self-injective rings

Helpers for semisimplicity of semiprime left self-injective right serial rings and for the
domain criterion for semiprime linearly compact chain rings.

* `SerialSemiprimeSI.injective_corner` — a corner `eRe` of a semiprime left self-injective ring is
  left self-injective, for **any** idempotent `e` (no fullness).  Given `f : L → eRe` on a left
  ideal `L` of `eRe`, the relation module of `R·L` is killed by `f`: if `Σ tₖ xₖ = 0` then
  `y = Σ tₖ f(xₖ)` has `e R y = 0` and `y = y e`, so `y R y = 0` and `y = 0`.  So `f` induces an
  `R`-linear map on `R·L ⊆ R`, which extends to right multiplication by some `c`; then `f` is right
  multiplication by `e c e`.
* `SerialSemiprimeSI.P_11_corner`, `P_76_right_of_rc`, `P_77_right_of_P_76_right`.
* `SerialSemiprimeSI.exists_mul_eq_one` — in a left self-injective domain every `y ≠ 0` has a right
  inverse.
* `SerialSemiprimeSI.isSemisimpleRing_of_corners` — if `Σ eₗ = 1` (idempotents), `R` is
  semiprime and every nonzero element of every corner `eₗReₗ` has a right inverse there, then
  every `eₗR` is a minimal right ideal and `R` is semisimple.
* `SerialSemiprimeSI.chainData`, `SerialSemiprimeSI.isDomain_of_chain_semiprime_cosets` and its
  linearly compact case `SerialSemiprimeSI.isDomain_of_chain_semiprime_LC` — the `B = {0, 1}` instance of the
  fibred chain core `FibredChain.false_of_full`.
-/

namespace SerialSemiprimeSI

open MulOpposite

variable {R : Type u} [Ring R]

/-- The value map of a corner is additive. -/
def valHom {e : R} (he : IsIdempotentElem e) : he.Corner →+ R where
  toFun q := q.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Corners of a semiprime ring are semiprime. -/
theorem P_11_corner (h11 : P_11 R) {e : R} (he : IsIdempotentElem e) : P_11 he.Corner := by
  intro x hx
  apply Subtype.ext
  have hall : ∀ r : R, x.val * (e * r * e) * x.val = 0 := fun r =>
    congrArg Subtype.val (hx (Corner.proj he r))
  have hex := Corner.mul_val he x
  have hxe := Corner.val_mul he x
  change x.val = 0
  generalize x.val = a at hall hex hxe
  refine h11 a fun r => ?_
  calc a * r * a = (a * e) * r * (e * a) := by rw [hxe, hex]
    _ = a * (e * r * e) * a := by noncomm_ring
    _ = 0 := hall r

/-- **Corners of a semiprime left self-injective ring are left self-injective** (any idempotent). -/
theorem injective_corner (h11 : P_11 R) (hinj : Module.Injective R R) {e : R}
    (he : IsIdempotentElem e) : Module.Injective he.Corner he.Corner := by
  classical
  refine Module.Baer.injective fun L f => ?_
  let Λ : (L →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun x : L => (x : he.Corner).val)
  let ψ : (L →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun x : L => (f x).val)
  have hfe : ∀ x : L, (f x).val * e = (f x).val := fun x => Corner.val_mul he (f x)
  have hef : ∀ x : L, e * (f x).val = (f x).val := fun x => Corner.mul_val he (f x)
  have hex : ∀ x : L, e * (x : he.Corner).val = (x : he.Corner).val := fun x => Corner.mul_val he _
  have hker : LinearMap.ker Λ ≤ LinearMap.ker ψ := by
    intro t ht
    rw [LinearMap.mem_ker] at ht ⊢
    have hΛ : Λ t = ∑ x ∈ t.support, t x * (x : he.Corner).val := by
      simp [Λ, Finsupp.linearCombination_apply, Finsupp.sum]
    have hψ : ψ t = ∑ x ∈ t.support, t x * (f x).val := by
      simp [ψ, Finsupp.linearCombination_apply, Finsupp.sum]
    set y := ψ t with hy
    have hye : y * e = y := by
      rw [hψ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hfe]
    have heRy : ∀ r : R, e * r * y = 0 := by
      intro r
      have h1 : ∀ x : L, e * r * (t x * (f x).val) = (f (Corner.proj he (r * t x) • x)).val := by
        intro x
        rw [map_smul]
        change _ = e * (r * t x) * e * (f x).val
        rw [mul_assoc (e * (r * t x)) e, hef]
        noncomm_ring
      have h2 : ∀ x : L, e * r * (t x * (x : he.Corner).val) =
          ((Corner.proj he (r * t x) • x : L) : he.Corner).val := by
        intro x
        change _ = e * (r * t x) * e * (x : he.Corner).val
        rw [mul_assoc (e * (r * t x)) e, hex]
        noncomm_ring
      have hsum : ∑ x ∈ t.support, (Corner.proj he (r * t x) • x : L) = 0 := by
        apply Subtype.ext; apply Subtype.ext
        rw [Submodule.coe_sum, val_sum]
        simp_rw [← h2]
        rw [← Finset.mul_sum, ← hΛ, ht, mul_zero]
        rfl
      have : e * r * y = (f (∑ x ∈ t.support, (Corner.proj he (r * t x) • x : L))).val := by
        rw [hψ, Finset.mul_sum, map_sum, val_sum]
        exact Finset.sum_congr rfl fun x _ => h1 x
      rw [this, hsum, map_zero]; rfl
    refine h11 y fun r => ?_
    calc y * r * y = (y * e) * r * y := by rw [hye]
      _ = y * (e * r * y) := by noncomm_ring
      _ = 0 := by rw [heRy, mul_zero]
  let K : Submodule R (L →₀ R) := LinearMap.ker Λ
  let Λ' : ((L →₀ R) ⧸ K) →ₗ[R] R := K.liftQ Λ le_rfl
  let ψ' : ((L →₀ R) ⧸ K) →ₗ[R] R := K.liftQ ψ hker
  have hΛ' : Function.Injective Λ' := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨h, hh⟩ := Module.Injective.out (R := R) (Q := R) Λ' hΛ' ψ'
  have hhr : ∀ z : R, h z = z * h 1 := fun z => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨LinearMap.toSpanSingleton he.Corner he.Corner (Corner.proj he (h 1)), fun x hx => ?_⟩
  have hx' := hh (Submodule.Quotient.mk (Finsupp.single ⟨x, hx⟩ 1))
  simp only [Λ', ψ', Submodule.liftQ_apply, Λ, ψ, Finsupp.linearCombination_single, one_smul] at hx'
  apply Subtype.ext
  change x.val * (e * h 1 * e) = (f ⟨x, hx⟩).val
  have hxe : x.val * e = x.val := Corner.val_mul he x
  have hfe' := hfe ⟨x, hx⟩
  rw [hhr] at hx'
  change x.val * h 1 = (f ⟨x, hx⟩).val at hx'
  generalize (f ⟨x, hx⟩).val = b at hx' hfe' ⊢
  generalize x.val = a at hx' hxe ⊢
  calc a * (e * h 1 * e) = (a * e) * h 1 * e := by noncomm_ring
    _ = b := by rw [hxe, hx', hfe']

/-- An elementwise right chain condition gives the right chain property `P_76.right`. -/
theorem P_76_right_of_rc {S : Type u} [Ring S] (h : UniserialNoeth.RC S) : P_76.right S :=
  SerialSemiprimeNoeth.p76_of_lc (SerialSemiprimeNoeth.lc_op_of_rc h)

/-- A right chain ring is right serial (one uniserial summand). -/
theorem P_77_right_of_P_76_right {S : Type u} [Ring S] (h : P_76.right S) : P_77.right S :=
  ⟨PUnit, fun _ => ⊤, iSupIndep_subsingleton _, by simp, fun _ J K _ _ => h J K⟩

/-- In a left self-injective domain every nonzero element has a right inverse. -/
theorem exists_mul_eq_one {S : Type u} [Ring S] [IsDomain S] (hinj : Module.Injective S S)
    {y : S} (hy : y ≠ 0) : ∃ z, y * z = 1 := by
  let φ : S →ₗ[S] S := LinearMap.toSpanSingleton S S y
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hab
    exact mul_right_cancel₀ hy hab
  obtain ⟨h, hh⟩ := Module.Injective.out (R := S) (Q := S) φ hφ LinearMap.id
  refine ⟨h 1, ?_⟩
  have := hh 1
  simp only [φ, LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, LinearMap.id_apply] at this
  have h2 := map_smul h y (1 : S)
  rw [smul_eq_mul, smul_eq_mul, mul_one] at h2
  rw [← h2, this]

/-- **Minimality of `eR`.**  If `R` is semiprime and every nonzero element of the corner `eRe` has
a right inverse in `eRe`, then every nonzero `x ∈ eR` generates `eR`: `e ∈ xR`. -/
theorem exists_eq_mul (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (hinv : ∀ y : he.Corner, y ≠ 0 → ∃ z, y * z = 1) {x : R} (hx : e * x = x) (hx0 : x ≠ 0) :
    ∃ r, e = x * r := by
  obtain ⟨s, hs⟩ : ∃ s, x * s * x ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hx0 (h11 x hcon)
  have hy0 : Corner.proj he (x * s) ≠ 0 := by
    intro h0
    have h0' : e * (x * s) * e = 0 := congrArg Subtype.val h0
    apply hs
    calc x * s * x = (e * x) * s * (e * x) := by rw [hx]
      _ = e * (x * s) * e * x := by noncomm_ring
      _ = 0 := by rw [h0', zero_mul]
  obtain ⟨z, hz⟩ := hinv _ hy0
  have := congrArg Subtype.val hz
  change e * (x * s) * e * z.val = e at this
  generalize z.val = w at this
  refine ⟨s * e * w, ?_⟩
  calc e = e * (x * s) * e * w := this.symm
    _ = (e * x) * (s * e * w) := by noncomm_ring
    _ = x * (s * e * w) := by rw [hx]

/-- **Semisimplicity from corners.**  Idempotents `eₗ` with `Σ eₗ = 1`, `R` semiprime, and every
nonzero element of each corner `eₗReₗ` right invertible there ⟹ `R` is semisimple. -/
theorem isSemisimpleRing_of_corners (h11 : P_11 R) {κ : Type*} [Fintype κ] (x : κ → R)
    (hsum : ∑ l, x l = 1) (hid : ∀ l, IsIdempotentElem (x l))
    (hinv : ∀ l, ∀ y : (hid l).Corner, y ≠ 0 → ∃ z, y * z = 1) : IsSemisimpleRing R := by
  suffices h : IsSemisimpleRing Rᵐᵒᵖ from (SymmetricRingProperty.symmetric_iff' R P_5).mpr h
  let p : κ → Ideal Rᵐᵒᵖ := fun l => Ideal.span {op (x l)}
  have hp : ∀ l, p l ≤ sSup {m : Submodule Rᵐᵒᵖ Rᵐᵒᵖ | IsSimpleModule Rᵐᵒᵖ m} := by
    intro l
    rcases eq_or_ne (p l) ⊥ with h0 | h0
    · rw [h0]; exact bot_le
    refine le_sSup ((isSimpleModule_iff_isAtom).mpr ⟨h0, fun N hN => ?_⟩)
    by_contra hN0
    obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    have hwp : w ∈ p l := hN.le hwN
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hwp
    have hxw : x l * unop w = unop w := by
      rw [← ha, unop_mul, unop_op, ← mul_assoc, (hid l).eq]
    have hw0' : unop w ≠ 0 := fun h => hw0 (by simpa using congrArg op h)
    obtain ⟨r, hr⟩ := exists_eq_mul h11 (hid l) (hinv l) hxw hw0'
    have : op (x l) ∈ N := by
      rw [hr, op_mul, op_unop]; exact N.smul_mem _ hwN
    exact hN.ne (le_antisymm hN.le ((Ideal.span_singleton_le_iff_mem _).mpr this))
  have htop : (⨆ l, p l) = ⊤ := by
    rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_singleton_le_iff_mem]
    have : (1 : Rᵐᵒᵖ) = ∑ l, op (x l) := by
      rw [← opAddEquiv_apply, ← map_sum, opAddEquiv_apply, hsum, op_one]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => (le_iSup p l) (Ideal.mem_span_singleton_self _)
  exact IsSemisimpleModule.of_sSup_simples_eq_top
    (eq_top_iff.mpr (htop ▸ iSup_le hp))

open FibredChain in
/-- The fibred chain data of a semiprime local right chain ring in which totally ordered families
of cosets of principal right ideals have a common point (central idempotents `{0, 1}`,
`supp a = [a ≠ 0]`).  (F3) is the chain condition, (F4) is primeness (`a S b = 0 ⟹ b S a = 0`
by semiprimeness, then compare `a`, `b`), and (F6) is the coset hypothesis. -/
noncomputable def chainData {S : Type u} [Ring S] [IsLocalRing S] (hrc : UniserialNoeth.RC S)
    (h11 : P_11 S)
    (hcos : ∀ {ι : Type u} (w z : ι → S),
      (∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) →
      ∃ y, ∀ i, ∃ r, y - w i = z i * r) : FibredChainData S :=
  open Classical in
  { supp := fun a => if a = 0 then 0 else 1
    supp_ci := fun a => by split_ifs; exacts [isCI_zero, isCI_one]
    mul_supp := fun a => by
      split_ifs with h
      · rw [h, mul_zero]
      · rw [mul_one]
    supp_le := fun a e he hae => by
      split_ifs with h
      · rw [zero_mul]
      · rcases he.1.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
        · exact absurd (by rw [← hae, h0, mul_zero]) h
        · rw [h1, one_mul]
    glue := fun D hD _ f => ⟨f 1, fun d hd => by
      rcases (hD d hd).1.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
      · rw [h0, mul_zero, mul_zero]
      · rw [h1]⟩
    compare := fun a b => by
      rcases hrc a b with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨0, isCI_zero, ⟨0, by simp⟩, ⟨r, by rw [sub_zero, mul_one, hr]⟩⟩
      · exact ⟨1, isCI_one, ⟨r, by rw [mul_one, hr]⟩, ⟨0, by simp⟩⟩
    prime := fun a b hab => by
      have hba : ∀ r, b * r * a = 0 := fun r => h11 _ fun s => by
        calc b * r * a * s * (b * r * a) = b * r * (a * s * b) * (r * a) := by
              simp only [mul_assoc]
          _ = 0 := by rw [hab s, mul_zero, zero_mul]
      have : a = 0 ∨ b = 0 := by
        rcases hrc a b with ⟨u, hu⟩ | ⟨u, hu⟩
        · refine Or.inl (h11 a fun r => ?_)
          calc a * r * a = a * r * (b * u) := by rw [← hu]
            _ = a * r * b * u := by simp only [mul_assoc]
            _ = 0 := by rw [hab r, zero_mul]
        · refine Or.inr (h11 b fun r => ?_)
          calc b * r * b = b * r * (a * u) := by rw [← hu]
            _ = b * r * a * u := by simp only [mul_assoc]
            _ = 0 := by rw [hba r, zero_mul]
      rcases this with h | h <;> simp [h]
    cosets := fun w z _ hch => hcos w z hch }

open FibredChain in
/-- In a right linearly compact ring, totally ordered families of cosets of principal right
ideals have a common point. -/
theorem exists_common_of_P_170_right {S : Type u} [Ring S] (h170 : P_170.right S)
    {ι : Type u} (w z : ι → S)
    (hch : ∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) :
    ∃ y, ∀ i, ∃ r, y - w i = z i * r := by
  have hfin : ∀ s : Finset ι, ∃ x : Sᵐᵒᵖ, ∀ i ∈ s,
      x - MulOpposite.op (w i) ∈ Ideal.span {MulOpposite.op (z i)} := by
    intro s
    obtain ⟨y, hy⟩ := exists_common_of_total w z hch s
    refine ⟨MulOpposite.op y, fun i hi => ?_⟩
    obtain ⟨r, hr⟩ := hy i hi
    exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op r, by rw [← op_mul, ← op_sub, hr]⟩
  have h170' : ∀ (ι : Type u) (I : ι → Ideal Sᵐᵒᵖ) (c : ι → Sᵐᵒᵖ),
      (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ I i) → ∃ x, ∀ i, x - c i ∈ I i := h170
  obtain ⟨x, hx⟩ := h170' ι (fun i => Ideal.span {MulOpposite.op (z i)})
    (fun i => MulOpposite.op (w i)) hfin
  refine ⟨unop x, fun i => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hx i)
  refine ⟨unop a, ?_⟩
  have := congrArg unop ha
  simp only [unop_mul, unop_op, unop_sub] at this
  exact this.symm

open FibredChain in
/-- A nontrivial semiprime right chain ring in which totally ordered families of cosets of
principal right ideals have a common point is a domain.  `S` is local (`T_71`); a zero divisor
gives a nonzero square-zero `t`, which lies in `J` and is full for `chainData`, so
`FibredChain.false_of_full` applies. -/
theorem isDomain_of_chain_semiprime_cosets (S : Type u) [Ring S] [Nontrivial S]
    (h76 : P_76.right S) (h11 : P_11 S)
    (hcos : ∀ {ι : Type u} (w z : ι → S),
      (∀ i j, CosetLE (w i) (z i) (w j) (z j) ∨ CosetLE (w j) (z j) (w i) (z i)) →
      ∃ y, ∀ i, ∃ r, y - w i = z i * r) : P_8 S := by
  classical
  have hrc : UniserialNoeth.RC S := UniserialNoeth.rc_of_lc_op (UniserialNoeth.lc_of_P76 h76)
  have hloc : IsLocalRing Sᵐᵒᵖ := ((T_71 (R := Sᵐᵒᵖ)).mp h76).1
  have : IsLocalRing S := (SymmetricRingProperty.symmetric_iff' S P_23).mpr hloc
  have key : ∀ t : S, t ≠ 0 → t * t = 0 → False := by
    intro t ht0 ht2
    have htu : ¬IsUnit t := fun hu => ht0 (hu.mul_right_eq_zero.mp ht2)
    have hJ : FibredChain.IsJ t := fun a b => by
      have hn : ¬IsUnit (a * t * b) :=
        UniserialNoeth.not_isUnit_mul_right (UniserialNoeth.not_isUnit_mul_left htu a) b
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 + a * t * b) (b := -(a * t * b))
        (by abel) with h | h
      · exact h
      · exact absurd (by simpa using h.neg) hn
    have hs : (chainData hrc h11 hcos).supp t = 1 := by
      change (if t = 0 then (0 : S) else 1) = 1
      simp [ht0]
    exact FibredChain.false_of_full (chainData hrc h11 hcos) hJ ht2 hs
  have : NoZeroDivisors S := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨hx, hy⟩ := h
    rcases hrc x y with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact key x hx (by rw [show x * x = x * y * c by rw [mul_assoc, ← hc], hxy, zero_mul])
    · by_cases hyx : y * x = 0
      · exact key y hy (by rw [show y * y = y * x * c by rw [mul_assoc, ← hc], hyx, zero_mul])
      · exact key (y * x) hyx (by
          rw [show y * x * (y * x) = y * (x * y) * x by simp only [mul_assoc], hxy, mul_zero,
            zero_mul])⟩
  exact NoZeroDivisors.to_isDomain S

/-- A nontrivial semiprime right chain ring that is right linearly compact is a domain. -/
theorem isDomain_of_chain_semiprime_LC (S : Type u) [Ring S] [Nontrivial S] (h76 : P_76.right S)
    (h11 : P_11 S) (h170 : P_170.right S) : P_8 S :=
  isDomain_of_chain_semiprime_cosets S h76 h11 (exists_common_of_P_170_right h170)

end SerialSemiprimeSI

/-! ## Nonsingularity from domain corners -/

namespace SemiprimeLCSerial

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a semiprime ring, if the corner `eRe` has no zero divisors, `a ∈ Re`,
`v ∈ eR` and `a v = 0`, then `a = 0` or `v = 0`. -/
theorem eq_zero_or_eq_zero (h11 : P_11 R) {e : R} (he : IsIdempotentElem e)
    (hdom : ∀ p q : he.Corner, p * q = 0 → p = 0 ∨ q = 0) {a v : R} (ha : a * e = a)
    (hv : e * v = v) (hav : a * v = 0) : a = 0 ∨ v = 0 := by
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  left
  obtain ⟨t, ht⟩ : ∃ t, v * t * v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (h11 v hcon)
  have hz : Corner.proj he (v * t) ≠ 0 := by
    intro hz
    have h0 : e * (v * t) * e = 0 := by
      have := congrArg Subtype.val hz
      simpa using this
    apply ht
    rw [← hv, show e * v * t * (e * v) = e * (v * t) * e * v by noncomm_ring, h0, zero_mul]
  have hsa : ∀ s : R, e * s * a = 0 := by
    intro s
    have hprod : Corner.proj he (s * a) * Corner.proj he (v * t) = 0 := by
      apply Subtype.ext
      change e * (s * a) * e * (e * (v * t) * e) = 0
      have : e * (s * a) * e * (e * (v * t) * e) = e * s * (a * e) * (e * v) * t * e := by
        noncomm_ring
      rw [this, ha, hv, show e * s * a * v * t * e = e * s * (a * v) * t * e by noncomm_ring,
        hav]
      simp
    rcases hdom _ _ hprod with h | h
    · have := congrArg Subtype.val h
      simp only [Corner.proj_val] at this
      rw [show e * (s * a) * e = e * s * (a * e) by noncomm_ring, ha] at this
      simpa using this
    · exact absurd h hz
  refine h11 a fun s => ?_
  rw [← ha, show a * e * s * (a * e) = a * (e * s * a) * e by noncomm_ring, hsa, mul_zero,
    zero_mul]

theorem exists_ne_zero_mem_inf {N K : Ideal R} (hN : IsEssential N) (hK : K ≠ ⊥) :
    ∃ w ∈ N, w ∈ K ∧ w ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hN K hK)
  exact ⟨w, hw.1, hw.2, hw0⟩

/-- A family of idempotents summing to `1` whose corners have no zero divisors makes a
semiprime ring nonsingular on both sides. -/
theorem nonsingular_of_corners (h11 : P_11 R) {κ : Type*} [Fintype κ] (x : κ → R)
    (hsum : ∑ l, x l = 1) (hid : ∀ l, IsIdempotentElem (x l))
    (hdom : ∀ l, x l ≠ 0 → ∀ p q : (hid l).Corner, p * q = 0 → p = 0 ∨ q = 0) :
    P_73.left R ∧ P_73.right R := by
  constructor
  · intro y hy
    have hcomp : ∀ l, x l * y = 0 := by
      intro l
      by_cases hl : x l = 0
      · rw [hl, zero_mul]
      have hK : Ideal.span {x l} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact hl
      obtain ⟨u, hu, huK, hu0⟩ := exists_ne_zero_mem_inf hy hK
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp huK
      have huy : c * x l * y = 0 := (mem_leftAnnihilator_singleton).mp hu
      rcases eq_zero_or_eq_zero h11 (hid l) (hdom l hl) (a := c * x l) (v := x l * y)
          (by rw [mul_assoc, (hid l).eq]) (by rw [← mul_assoc, (hid l).eq])
          (by rw [← mul_assoc, mul_assoc c, (hid l).eq, huy]) with h | h
      · exact absurd h hu0
      · exact h
    calc y = (∑ l, x l) * y := by rw [hsum, one_mul]
      _ = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun l _ => hcomp l
  · intro y hy
    have hcomp : ∀ l, unop y * x l = 0 := by
      intro l
      by_cases hl : x l = 0
      · rw [hl, mul_zero]
      have hK : Ideal.span {op (x l)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot, op_eq_zero_iff]; exact hl
      obtain ⟨w, hw, hwK, hw0⟩ := exists_ne_zero_mem_inf hy hK
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hwK
      have hwy : c * op (x l) * y = 0 := (mem_leftAnnihilator_singleton).mp hw
      have hwy' : unop y * (x l * unop c) = 0 := by
        have := congrArg unop hwy
        simpa [mul_assoc] using this
      rcases eq_zero_or_eq_zero h11 (hid l) (hdom l hl) (a := unop y * x l) (v := x l * unop c)
          (by rw [mul_assoc, (hid l).eq]) (by rw [← mul_assoc, (hid l).eq])
          (by rw [mul_assoc, ← mul_assoc (x l), (hid l).eq, hwy']) with h | h
      · exact h
      · exact absurd (by simpa using congrArg op h) hw0
    apply unop_injective
    calc unop y = unop y * ∑ l, x l := by rw [hsum, mul_one]
      _ = unop 0 := by rw [Finset.mul_sum, unop_zero]; exact Finset.sum_eq_zero fun l _ => hcomp l

/-- Left-handed form: semiprime ∧ left linearly compact ∧ left serial ⟹ nonsingular on both
sides. -/
theorem nonsingular (h11 : P_11 R) (h170 : P_170.left R) (h77 : P_77.left R) :
    P_73.left R ∧ P_73.right R := by
  obtain ⟨κ, _, x, hsum, hid, hch⟩ := SerialSemiprimeNoeth.exists_family h77
  refine nonsingular_of_corners h11 x hsum hid fun l hl p q hpq => ?_
  have : Nontrivial (hid l).Corner :=
    ⟨⟨1, 0, fun h => hl (by simpa [Corner.proj_val] using congrArg Subtype.val h)⟩⟩
  have c76 : P_76.left (hid l).Corner :=
    SerialSemiprimeNoeth.p76_of_lc (SerialSemiprimeNoeth.lc_corner (hid l) (hch l))
  have c11 := SerialSemiprimeSI.P_11_corner h11 (hid l)
  have c170 : P_170.left (hid l).Corner := MP_7_P_170 (hid l) h170
  have : IsDomain (hid l).Corner := (P_8.symmetric_iff (hid l).Corner).mpr
    (SerialSemiprimeSI.isDomain_of_chain_semiprime_LC (hid l).Cornerᵐᵒᵖ
      (RingProperty.right_op_of_left (hid l).Corner c76) (P_11.symmetric c11)
      (RingProperty.right_op_of_left (hid l).Corner c170))
  exact mul_eq_zero.mp hpq

end SemiprimeLCSerial

end DartLean
