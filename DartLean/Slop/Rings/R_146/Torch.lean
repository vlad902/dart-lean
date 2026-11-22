module

public import DartLean.Slop.Rings.R_146.WittTorch
public import Mathlib.RingTheory.Bezout

@[expose] public section

/-!
# The ideal theory of Facchini's Witt-vector extension `T ⧸ I`

For a field `F` of characteristic `p`, a subring `S ⊆ F` and an `S`-stable subgroup `M ⊆ F`,
`R_146.TorchRing S M hM` is `{(x, y) ∈ W₂(F) : x ∈ S} ⧸ {(0, y) : y ∈ M}` (A. Facchini, *On
the structure of torch rings*, Rocky Mountain J. Math. **13** (1983) 423–428, §1).  It is an
extension

  `0 → F ⧸ M → T ⧸ I → S → 0`,  `ν : y ↦ (0, y)`,  `π : (x, y) ↦ x`,

with the Frobenius-twisted action `r · ν(y) = ν(π(r)ᵖ y)` (`mul_nu`).  This file proves, for an
arbitrary such `(S, M)`, the parts of Facchini's Lemma (§1, p. 424–425) that the torch property
needs:

* `P = ker π` is prime, square-zero, below every prime, and `T ⧸ I ⧸ P ≅ S`;
* every `d ∉ P` divides every element of `P` (`P` is *divisible*, `le_span_of_notMem`);
* if the cyclic `S`-submodules of `F ⧸ M` are comparable (`CycComparable`), the ideals below `P`
  form a chain, and if moreover `S` is Bézout, so is `T ⧸ I`;
* an element is a unit as soon as its image in `S` is (`isUnit_of_isUnit_piS`).
-/

universe u

namespace DartLean

namespace R_146.Torch

open R_146

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]

/-! ### Two-coefficient Witt vectors -/

/-- `(0, y)`. -/
noncomputable def vw (y : F) : TruncatedWittVector p 2 F := TruncatedWittVector.mk p ![0, y]

/-- `(x, 0)`. -/
noncomputable def tw (x : F) : TruncatedWittVector p 2 F := TruncatedWittVector.mk p ![x, 0]

omit hp [CharP F p] in
@[simp] theorem vw_coeff_zero (y : F) : (vw (p := p) y).coeff 0 = 0 := by
  simp [vw, TruncatedWittVector.coeff_mk]

omit hp [CharP F p] in
@[simp] theorem vw_coeff_one (y : F) : (vw (p := p) y).coeff 1 = y := by
  simp [vw, TruncatedWittVector.coeff_mk]

omit hp [CharP F p] in
@[simp] theorem tw_coeff_zero (x : F) : (tw (p := p) x).coeff 0 = x := by
  simp [tw, TruncatedWittVector.coeff_mk]

omit hp [Field F] [CharP F p] in
theorem ext2 {x y : TruncatedWittVector p 2 F} (h0 : x.coeff 0 = y.coeff 0)
    (h1 : x.coeff 1 = y.coeff 1) : x = y :=
  TruncatedWittVector.ext fun i => by fin_cases i; exacts [h0, h1]

omit [CharP F p] in
theorem coeff_zero_add (x y : TruncatedWittVector p 2 F) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := constCoeff.map_add x y

omit [CharP F p] in
theorem coeff_zero_mul (x y : TruncatedWittVector p 2 F) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := constCoeff.map_mul x y

omit [CharP F p] in
theorem vw_add (y y' : F) : vw (p := p) (y + y') = vw y + vw y' :=
  ext2 (by rw [coeff_zero_add]; simp)
    (by rw [add_coeff_one_of_coeff_zero _ _ (vw_coeff_zero _) (vw_coeff_zero _)]; simp)

theorem mul_vw (w : TruncatedWittVector p 2 F) (y : F) :
    w * vw y = vw (w.coeff 0 ^ p * y) :=
  ext2 (by rw [coeff_zero_mul]; simp)
    (by rw [mul_comm, mul_coeff_one_of_coeff_zero _ _ (vw_coeff_zero _)]; simp [mul_comm])

omit hp [CharP F p] in
theorem eq_vw_of_coeff_zero (w : TruncatedWittVector p 2 F) (h : w.coeff 0 = 0) :
    w = vw (w.coeff 1) :=
  ext2 (by simp [h]) (by simp)

/-! ### The extension `0 → F ⧸ M → T ⧸ I → S → 0` -/

variable (S : Subring F) (M : AddSubgroup F) (hM : ∀ s ∈ S, ∀ y ∈ M, s * y ∈ M)

/-- `ν(y) = (0, y) mod I`. -/
noncomputable def nu (y : F) : TorchRing (p := p) S M hM :=
  Ideal.Quotient.mk _ ⟨vw y, by simp [mem_T, S.zero_mem]⟩

/-- A (non-multiplicative) section `S → T ⧸ I`, `s ↦ (s, 0) mod I`. -/
noncomputable def tau (s : S) : TorchRing (p := p) S M hM :=
  Ideal.Quotient.mk _ ⟨tw s, by simp [mem_T]⟩

theorem quotConstCoeff_mem (x : TorchRing (p := p) S M hM) : quotConstCoeff S M hM x ∈ S := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact w.property

/-- `π : T ⧸ I → S`, `(x, y) ↦ x`. -/
noncomputable def piS : TorchRing (p := p) S M hM →+* S :=
  (quotConstCoeff S M hM).codRestrict S (quotConstCoeff_mem S M hM)

variable {S M hM}

theorem piS_mk (w : T (p := p) S) :
    (piS S M hM (Ideal.Quotient.mk _ w) : F) = (w : TruncatedWittVector p 2 F).coeff 0 := rfl

theorem coe_piS (x : TorchRing (p := p) S M hM) :
    (piS S M hM x : F) = quotConstCoeff S M hM x := rfl

@[simp] theorem piS_nu (y : F) : piS S M hM (nu S M hM y) = 0 := by
  apply Subtype.ext; rw [nu, piS_mk]; simp

@[simp] theorem piS_tau (s : S) : piS S M hM (tau S M hM s) = s := by
  apply Subtype.ext; rw [tau, piS_mk]; simp

theorem piS_surjective : Function.Surjective (piS S M hM) := fun s => ⟨_, piS_tau s⟩

theorem nu_add (y y' : F) : nu S M hM (y + y') = nu S M hM y + nu S M hM y' := by
  rw [nu, nu, nu, ← map_add]; congr 1; exact Subtype.ext (vw_add y y')

theorem nu_zero : nu S M hM 0 = 0 := by
  have := nu_add (S := S) (M := M) (hM := hM) 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem nu_neg (y : F) : nu S M hM (-y) = -nu S M hM y := by
  rw [eq_neg_iff_add_eq_zero, ← nu_add, neg_add_cancel, nu_zero]

theorem nu_sub (y y' : F) : nu S M hM (y - y') = nu S M hM y - nu S M hM y' := by
  rw [sub_eq_add_neg, nu_add, nu_neg, ← sub_eq_add_neg]

theorem nu_eq_zero_iff (y : F) : nu S M hM y = 0 ↔ y ∈ M := by
  rw [nu, Ideal.Quotient.eq_zero_iff_mem]
  change (vw (p := p) y).coeff 0 = 0 ∧ (vw (p := p) y).coeff 1 ∈ M ↔ _
  simp

theorem mul_nu (r : TorchRing (p := p) S M hM) (y : F) :
    r * nu S M hM y = nu S M hM ((piS S M hM r : F) ^ p * y) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [nu, nu, ← map_mul, piS_mk]
  congr 1
  exact Subtype.ext (mul_vw _ _)

theorem tau_mul_nu (s : S) (y : F) :
    tau S M hM s * nu S M hM y = nu S M hM ((s : F) ^ p * y) := by
  rw [mul_nu, piS_tau]

theorem exists_nu_of_piS_eq_zero {r : TorchRing (p := p) S M hM} (hr : piS S M hM r = 0) :
    ∃ y, r = nu S M hM y := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h0 : (w : TruncatedWittVector p 2 F).coeff 0 = 0 := by
    rw [← piS_mk (hM := hM), hr]; rfl
  refine ⟨(w : TruncatedWittVector p 2 F).coeff 1, ?_⟩
  rw [nu]; congr 1
  exact Subtype.ext (eq_vw_of_coeff_zero _ h0)

variable (S M hM) in
/-- `P = ker π`, the image of `ν`. -/
noncomputable abbrev P : Ideal (TorchRing (p := p) S M hM) := RingHom.ker (piS S M hM)

theorem mem_P {r : TorchRing (p := p) S M hM} : r ∈ P S M hM ↔ ∃ y, r = nu S M hM y :=
  ⟨fun h => exists_nu_of_piS_eq_zero h, by rintro ⟨y, rfl⟩; exact piS_nu y⟩

theorem nu_mem_P (y : F) : nu S M hM y ∈ P S M hM := mem_P.2 ⟨y, rfl⟩

theorem mul_self_eq_zero_of_mem_P {r : TorchRing (p := p) S M hM} (hr : r ∈ P S M hM) :
    r * r = 0 := by
  obtain ⟨y, rfl⟩ := mem_P.1 hr
  rw [mul_nu, piS_nu]; simp [zero_pow hp.out.ne_zero, nu_zero]

theorem P_isPrime : (P S M hM).IsPrime := RingHom.ker_isPrime _

theorem P_le_of_isPrime (Q : Ideal (TorchRing (p := p) S M hM)) (hQ : Q.IsPrime) :
    P S M hM ≤ Q := fun r hr =>
  hQ.mem_of_pow_mem 2 (by rw [pow_two, mul_self_eq_zero_of_mem_P hr]; exact Q.zero_mem)

theorem P_ne_bot {y : F} (hy : y ∉ M) : P S M hM ≠ ⊥ := by
  intro h
  have : nu S M hM y ∈ P S M hM := nu_mem_P y
  rw [h, Ideal.mem_bot, nu_eq_zero_iff] at this
  exact hy this

/-- `T ⧸ I ⧸ P ≅ S`. -/
noncomputable def quotPEquiv : TorchRing (p := p) S M hM ⧸ P S M hM ≃+* S :=
  RingHom.quotientKerEquivOfSurjective piS_surjective

/-- **Divisibility**: every `d ∉ P` divides every element of `P`. -/
theorem le_span_of_notMem {d : TorchRing (p := p) S M hM} (hd : d ∉ P S M hM) :
    P S M hM ≤ Ideal.span {d} := by
  intro r hr
  obtain ⟨y, rfl⟩ := mem_P.1 hr
  have hd0 : (piS S M hM d : F) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  rw [Ideal.mem_span_singleton']
  refine ⟨nu S M hM (y / (piS S M hM d : F) ^ p), ?_⟩
  rw [mul_comm, mul_nu, mul_div_cancel₀ _ (pow_ne_zero _ hd0)]

/-- An element whose image in `S` is a unit is a unit: `x · τ(t) = 1 + n` with `n² = 0`. -/
theorem isUnit_of_isUnit_piS {x : TorchRing (p := p) S M hM} (hx : IsUnit (piS S M hM x)) :
    IsUnit x := by
  obtain ⟨t, ht⟩ := hx.exists_right_inv
  set n := x * tau S M hM t - 1 with hn
  have hnP : n ∈ P S M hM := by
    change piS S M hM n = 0
    rw [hn, map_sub, map_mul, piS_tau, ht, map_one, sub_self]
  have hsq := mul_self_eq_zero_of_mem_P hnP
  refine isUnit_iff_exists_inv.2 ⟨tau S M hM t * (1 - n), ?_⟩
  calc x * (tau S M hM t * (1 - n)) = (1 + n) * (1 - n) := by rw [← mul_assoc, hn]; ring
    _ = 1 - n * n := by ring
    _ = 1 := by rw [hsq, sub_zero]

/-- Comparability of cyclic `S`-submodules of `F ⧸ M` under the Frobenius-twisted action. -/
def CycComparable (S : Subring F) (M : AddSubgroup F) : Prop :=
  ∀ y y' : F, (∃ s ∈ S, s ^ p * y - y' ∈ M) ∨ (∃ s ∈ S, s ^ p * y' - y ∈ M)

theorem mem_span_of_cyc {y y' : F} {s : F} (hs : s ∈ S) (h : s ^ p * y - y' ∈ M) :
    nu S M hM y' ∈ Ideal.span {nu S M hM y} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨tau S M hM ⟨s, hs⟩, ?_⟩
  rw [tau_mul_nu, ← sub_eq_zero, ← nu_sub, nu_eq_zero_iff]
  exact h

/-- **The ideals below `P` form a chain** (they are the `S`-submodules of `F ⧸ M`). -/
theorem le_total_of_le_P (hcyc : CycComparable (p := p) S M) (I J : Ideal (TorchRing (p := p) S M hM))
    (hI : I ≤ P S M hM) (hJ : J ≤ P S M hM) : I ≤ J ∨ J ≤ I := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hiI, hiJ⟩ := IsConcreteLE.not_le_iff_exists.1 hcon.1
  obtain ⟨j, hjJ, hjI⟩ := IsConcreteLE.not_le_iff_exists.1 hcon.2
  obtain ⟨y, rfl⟩ := mem_P.1 (hI hiI)
  obtain ⟨y', rfl⟩ := mem_P.1 (hJ hjJ)
  rcases hcyc y y' with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  · exact hjI ((Ideal.span_singleton_le_iff_mem I).2 hiI (mem_span_of_cyc hs h))
  · exact hiJ ((Ideal.span_singleton_le_iff_mem J).2 hjJ (mem_span_of_cyc hs h))

/-- **`T ⧸ I` is Bézout** when `S` is and the cyclic submodules of `F ⧸ M` are comparable. -/
theorem isBezout [IsBezout S] (hcyc : CycComparable (p := p) S M) :
    IsBezout (TorchRing (p := p) S M hM) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  by_cases hab : a ∈ P S M hM ∧ b ∈ P S M hM
  · obtain ⟨y, rfl⟩ := mem_P.1 hab.1
    obtain ⟨y', rfl⟩ := mem_P.1 hab.2
    rcases hcyc y y' with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · refine ⟨nu S M hM y, le_antisymm ?_ (Ideal.span_mono (by simp))⟩
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton_self _, mem_span_of_cyc hs h⟩
    · refine ⟨nu S M hM y', le_antisymm ?_ (Ideal.span_mono (by simp))⟩
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨mem_span_of_cyc hs h, Ideal.mem_span_singleton_self _⟩
  set J := Ideal.span ({a, b} : Set (TorchRing (p := p) S M hM)) with hJ
  have hPJ : P S M hM ≤ J := by
    rw [not_and_or] at hab
    rcases hab with ha | hb
    · exact (le_span_of_notMem ha).trans (Ideal.span_mono (by simp))
    · exact (le_span_of_notMem hb).trans (Ideal.span_mono (by simp))
  obtain ⟨d₀, hd₀⟩ := (IsBezout.isPrincipal_of_FG (J.map (piS S M hM))
    (Ideal.FG.map (Submodule.fg_span (Set.toFinite _)) _)).principal
  obtain ⟨d, rfl⟩ := piS_surjective (S := S) (M := M) (hM := hM) d₀
  have hdJ : d ∈ J := by
    have hmem : piS S M hM d ∈ J.map (piS S M hM) := by
      rw [hd₀]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ piS_surjective] at hmem
    have hker : Ideal.comap (piS S M hM) ⊥ ≤ J := hPJ
    exact (sup_le le_rfl hker) hmem
  have hdP : d ∉ P S M hM := by
    intro hdP
    rw [not_and_or] at hab
    have hzero : J.map (piS S M hM) = ⊥ := by
      rw [hd₀, show piS S M hM d = 0 from hdP]; simp
    rcases hab with ha | hb
    · exact ha (Ideal.mem_bot.1 (hzero ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
    · exact hb (Ideal.mem_bot.1 (hzero ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).2 hdJ)⟩
  intro x hx
  have hxm : piS S M hM x ∈ Submodule.span S {piS S M hM d} := by
    rw [← hd₀]; exact Ideal.mem_map_of_mem _ hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hxm
  have hdiff : x - tau S M hM c * d ∈ P S M hM := by
    change piS S M hM (x - tau S M hM c * d) = 0
    rw [map_sub, map_mul, piS_tau, hc, sub_self]
  have h1 := le_span_of_notMem hdP hdiff
  have h2 : tau S M hM c * d ∈ Ideal.span {d} :=
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self d)
  have := Ideal.add_mem _ h1 h2
  rwa [sub_add_cancel] at this

end R_146.Torch

end DartLean
