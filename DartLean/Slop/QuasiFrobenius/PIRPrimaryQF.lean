module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.Products.PiSocle

@[expose] public section

/-! # Primary left Artinian left principal ideal rings: when they are quasi-Frobenius

Let `A` be a *primary* left Artinian left principal ideal ring: a nilpotent two-sided `W` has
prime quotient `A ⧸ W`.  These are the socle factors of a left PIR (`PIRSocleFactor`).  Classically
`A ≅ M_m(B)` with `B` local, left uniserial, `J(B) = B j`, and `A` is quasi-Frobenius iff `B` is
also right uniserial.  We avoid matrix units and Morita theory: everything is elementwise in `A`
with a local idempotent `e` and its corner `e A e` (elements `y` with `e y = y = y e`).

* `Setup` — the standing data: block condition, uniserial local columns `A e`, nilpotent radical,
  a complete family of local idempotents and, by primeness, *any two local idempotents are
  isomorphic* (`exists_iso_of_primary`).
* `exists_gen` — `e J e = (e A e) j` for some `j` (left uniseriality of `A e`).
* `mul_corner_eq_zero` — in the corner, `z j = 0` forces `(e J e) z = 0`; hence
  `jacobson_mul_eq_zero` (`l(J) ⊆ r(J)` in `A`).
* `P_19_of_isCSRing_op` — **right CS ⟹ QF.**  The right Dieudonné condition comes from right
  uniformity of `e A` (`NY422.exists_mul_eq_right`), the left one from uniseriality of `A e` and
  `l(J) ⊆ r(J)`; then `PIRSerial.P_19_of_eqCond`.
* `P_19_of_isBezout_op` — **right Bezout ⟹ QF.**  First `e J e = j (e A e)`: otherwise some
  `x ∈ eJe` is right-independent from `j` over the corner, and with `j' = Σ uₗ j aₗ`,
  `x' = Σ uₗ x aₗ` (the "scalar matrices" built from `e ≅ cₗ`) the principal right ideal
  `j' A + x' A = y A` gives `p, r` with `(pᵢ rₖ) ≡ δᵢₖ (mod J)`, i.e. an injective `A² → A`,
  impossible for the left Artinian `A`.  Then every nonzero `x ∈ eA` has `x A = e jᵏ A`
  (`exists_pow`), so `e A` is uniserial and the right Dieudonné condition holds.
* `isSemisimpleRing_of_nonsingular` — **right nonsingular with nonzero right socle ⟹ semisimple.**
  If `J ≠ 0`, every `x` with `x J = 0` lies in `J` (`mem_jacobson_of_mul_eq_zero`), so `J` is an
  essential right ideal and a nonzero `w` with `w J = 0` is right singular.

Transfer lemmas: `isCSRing_of_pi`, `isLeftNonsingular_of_pi` (a factor of a product inherits CS,
resp. nonsingularity).
-/

universe u

open MulOpposite

namespace DartLean

namespace PIRPrimaryQF

open PIRSerial

variable {A : Type u} [Ring A]

local notation "J" => Ring.jacobson A

/-! ### Transfer to a factor of a product -/

section Pi

variable {ι : Type*} {B : ι → Type u} [∀ i, Ring (B i)]

theorem mem_proj_iff_single [DecidableEq ι] (I : Ideal (∀ j, B j)) (i : ι) (x : B i) :
    x ∈ PiIdeal.proj I i ↔ (Pi.single i x : ∀ j, B j) ∈ I := by
  constructor
  · intro hx
    obtain ⟨d, hd, rfl⟩ := PiIdeal.mem_proj_iff.mp hx
    have : (Pi.single i (d i) : ∀ j, B j) = Pi.single i 1 * d := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [this]
    exact I.mul_mem_left _ hd
  · intro hx
    exact PiIdeal.mem_proj_iff.mpr ⟨_, hx, by simp⟩

/-- **CS passes to a factor of a product.** -/
theorem isCSRing_of_pi (h : IsCSRing (∀ j, B j)) (i : ι) : IsCSRing (B i) := by
  classical
  intro N
  obtain ⟨D, ⟨D', hDD'⟩, hND, hess⟩ := h (PiSocle.singleI i N)
  have hsingle0 : ∀ x : B i, (Pi.single i x : ∀ j, B j) = 0 → x = 0 := fun x hx => by
    simpa using congrFun hx i
  refine ⟨PiIdeal.proj D i, ⟨PiIdeal.proj D' i, IsCompl.of_eq ?_ ?_⟩, ⟨?_, ?_⟩⟩
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
    have : (Pi.single i x : ∀ j, B j) ∈ D ⊓ D' :=
      Submodule.mem_inf.mpr ⟨(mem_proj_iff_single D i x).mp h1, (mem_proj_iff_single D' i x).mp h2⟩
    rw [hDD'.inf_eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).mpr (hsingle0 x this)
  · rw [Ideal.eq_top_iff_one]
    obtain ⟨d, hd, d', hd', hdd⟩ :=
      Submodule.mem_sup.mp (hDD'.sup_eq_top ▸ Submodule.mem_top : (1 : ∀ j, B j) ∈ D ⊔ D')
    have h1 : d i + d' i = 1 := by simpa using congrFun hdd i
    rw [← h1]
    exact Submodule.add_mem_sup (PiIdeal.mem_proj_iff.mpr ⟨d, hd, rfl⟩)
      (PiIdeal.mem_proj_iff.mpr ⟨d', hd', rfl⟩)
  · intro n hn
    exact (mem_proj_iff_single D i n).mpr (hND (PiSocle.piSingle_mem_singleI hn))
  · intro K hKD hK0 hNK
    have hle : PiSocle.singleI i K ≤ D := by
      intro x hx
      have hxe : x = Pi.single i (x i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, hx.2 j hj]
      rw [hxe]
      exact (mem_proj_iff_single D i _).mp (hKD hx.1)
    refine hess _ hle (PiSocle.singleI_ne_bot hK0) ?_
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
    have hxi : x i ∈ N ⊓ K := Submodule.mem_inf.mpr ⟨h1.1, h2.1⟩
    rw [hNK, Submodule.mem_bot] at hxi
    rw [Submodule.mem_bot]
    funext j
    by_cases hj : j = i
    · subst hj; simpa using hxi
    · simpa using h1.2 j hj

/-- **Left nonsingularity passes to a factor of a product.** -/
theorem isLeftNonsingular_of_pi (h : IsLeftNonsingular (∀ j, B j)) (i : ι) :
    IsLeftNonsingular (B i) := by
  classical
  intro x hx
  have hmul : ∀ k : ∀ j, B j, k * Pi.single i x = Pi.single i (k i * x) := fun k => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have key : Pi.single i x = (0 : ∀ j, B j) := by
    refine h _ fun K hK => ?_
    by_cases hp : PiIdeal.proj K i = ⊥
    · obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have hki : k i = 0 := by
        have : k i ∈ PiIdeal.proj K i := PiIdeal.mem_proj_iff.mpr ⟨k, hk, rfl⟩
        rwa [hp, Submodule.mem_bot] at this
      refine (Submodule.ne_bot_iff _).mpr ⟨k, Submodule.mem_inf.mpr ⟨?_, hk⟩, hk0⟩
      rw [mem_leftAnnihilator]
      rintro _ rfl
      rw [hmul, hki, zero_mul, Pi.single_zero]
    · obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hx _ hp)
      obtain ⟨hzx, hzK⟩ := Submodule.mem_inf.mp hz
      refine (Submodule.ne_bot_iff _).mpr ⟨Pi.single i z, Submodule.mem_inf.mpr
        ⟨?_, (mem_proj_iff_single K i z).mp hzK⟩, fun h0 => hz0 (by simpa using congrFun h0 i)⟩
      rw [mem_leftAnnihilator]
      rintro _ rfl
      rw [hmul]
      simp [(mem_leftAnnihilator.mp hzx) x rfl]
  simpa using congrFun key i

end Pi

/-! ### Corner lemmas for a local idempotent -/

/-- An element `m ∈ e A` outside `J` generates `e A`: `m d = e`. -/
theorem exists_mul_eq_of_notMem {e m : A} (he : IsLocalIdempotent e) (hm : e * m = m)
    (hmJ : m ∉ J) : ∃ d, m * d = e := by
  obtain ⟨r, hr⟩ : ∃ r, m * r * m ∉ J := by
    by_contra hcon
    push Not at hcon
    exact hmJ (ContKasch.mem_jacobson_of_forall_mul_mul hcon)
  have hz : m * r * e ∉ J := fun hJ => hr (by
    rw [show m * r * m = m * r * e * m by rw [mul_assoc (m * r) e m, hm]]
    exact (Ring.jacobson A).mul_mem_right _ hJ)
  rcases he.mem_jacobson_or_isUnit (m * r * e) (by rw [← mul_assoc, ← mul_assoc, hm])
      (by rw [mul_assoc, he.isIdempotentElem.eq]) with hJ | ⟨b, -, -, hb, -⟩
  · exact absurd hJ hz
  · exact ⟨r * e * b, by simpa only [mul_assoc] using hb⟩

/-- In a primary ring (`W` nilpotent, `A ⧸ W` prime) with the block condition, any two local
idempotents are isomorphic. -/
theorem exists_iso_of_primary (hB : BlockCond A) (W : Ideal A) {s : ℕ} (hs : W ^ s = ⊥)
    (hWp : ∀ x y : A, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) {e f : A}
    (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f) :
    ∃ a u : A, e * a = a ∧ a * f = a ∧ f * u = u ∧ u * e = u ∧ a * u = e ∧ u * a = f := by
  rcases dichotomy hB he hf with h0 | h
  · exfalso
    have key : ∀ g : A, IsIdempotentElem g → g ∈ W → g = 0 := fun g hg hgW => by
      have h1 : g ^ s ∈ W ^ s := Ideal.pow_mem_pow hgW s
      rw [hs, Submodule.mem_bot] at h1
      calc g = g ^ s * g := by rw [← pow_succ, hg.pow_succ_eq]
        _ = 0 := by rw [h1, zero_mul]
    rcases hWp e f (fun r => by rw [h0 r]; exact W.zero_mem) with h | h
    · exact he.ne_zero (key e he.isIdempotentElem h)
    · exact hf.ne_zero (key f hf.isIdempotentElem h)
  · exact h

/-- The standing data for a primary left Artinian left principal ideal ring. -/
structure Setup (A : Type u) [Ring A] : Prop where
  hB : BlockCond A
  hL : ∀ e : A, IsLocalIdempotent e → LChain e
  nilJ : IsNilpotent (Ring.jacobson A)
  noeth : IsNoetherianRing A
  iso : ∀ e f : A, IsLocalIdempotent e → IsLocalIdempotent f →
    ∃ a u : A, e * a = a ∧ a * f = a ∧ f * u = u ∧ u * e = u ∧ a * u = e ∧ u * a = f
  complete : ∃ (n : ℕ) (c : Fin n → A), CompleteOrthogonalIdempotents c ∧
    ∀ i, IsLocalIdempotent (c i)

theorem setup_of_primary [IsArtinianRing A] [IsPrincipalIdealRing A] (W : Ideal A) {s : ℕ}
    (hs : W ^ s = ⊥) (hWp : ∀ x y : A, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) : Setup A := by
  have hB : BlockCond A := blockCond_of_isPrincipalIdealRing
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson A) := IsSemiprimaryRing.isNilpotent
  have hnil : ∀ x ∈ Ring.jacobson A, IsNilpotent x := fun x hx => ⟨k, by
    have := Ideal.pow_mem_pow hx k
    rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  exact ⟨hB, fun e he => lchain_of_P_77 hB P_77_left_of_isPrincipalIdealRing he, ⟨k, hk⟩,
    IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr inferInstance,
    fun e f he hf => exists_iso_of_primary hB W hs hWp he hf,
    FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent A
      IsSemiprimaryRing.isSemisimpleRing hnil⟩

theorem Setup.nil (S : Setup A) : ∀ x ∈ Ring.jacobson A, IsNilpotent x := fun x hx => by
  obtain ⟨k, hk⟩ := S.nilJ
  exact ⟨k, by
    have := Ideal.pow_mem_pow hx k
    rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩

variable (S : Setup A)
include S

/-- **`e J e = (e A e) j`** (left uniseriality of `A e`): a generator `j` of the corner radical as
a left ideal of the corner. -/
theorem exists_gen {e : A} (he : IsLocalIdempotent e) :
    ∃ j, e * j = j ∧ j * e = j ∧ j ∈ J ∧ ∀ y, e * y = y → y * e = y → y ∈ J →
      ∃ b, e * b = b ∧ b * e = b ∧ y = b * j := by
  have := S.noeth
  obtain ⟨M, ⟨j, hej, hje, hjJ, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
      {I : Ideal A | ∃ y, e * y = y ∧ y * e = y ∧ y ∈ J ∧ I = Ideal.span {y}}
      ⟨_, 0, mul_zero e, zero_mul e, zero_mem _, rfl⟩
  refine ⟨j, hej, hje, hjJ, fun y hey hye hyJ => ?_⟩
  have hspan : ∀ x : A, x * e = x → Ideal.span {x} ≤ Ideal.span {e} := fun x hx => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩
  have hyj : y ∈ Ideal.span {j} := by
    rcases S.hL e he _ _ (hspan y hye) (hspan j hje) with h | h
    · exact h (Ideal.mem_span_singleton_self y)
    · have hnlt : ¬ Ideal.span {j} < Ideal.span {y} := hmax _ ⟨y, hey, hye, hyJ, rfl⟩
      have heq : Ideal.span {j} = Ideal.span {y} := by
        by_contra hne
        exact hnlt (lt_of_le_of_ne h hne)
      rw [heq]
      exact Ideal.mem_span_singleton_self y
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hyj
  refine ⟨e * a * e, by rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq],
    by rw [mul_assoc, he.isIdempotentElem.eq], ?_⟩
  calc y = e * y := hey.symm
    _ = e * (a * j) := by rw [ha]
    _ = e * a * e * j := by rw [mul_assoc (e * a) e j, hej, mul_assoc]

/-- **Corner socles**: with `e J e = (e A e) j`, an element `z` of the corner with `z j = 0` is
killed on the left by `e J e`. -/
theorem mul_corner_eq_zero {e j : A} (he : IsLocalIdempotent e) (hej : e * j = j)
    (hjJ : j ∈ J)
    (hgen : ∀ y, e * y = y → y * e = y → y ∈ J → ∃ b, e * b = b ∧ b * e = b ∧ y = b * j)
    {z : A} (hez : e * z = z) (hze : z * e = z) (hz : z * j = 0) :
    ∀ y, e * y = y → y * e = y → y ∈ J → y * z = 0 := by
  classical
  by_cases hz0 : z = 0
  · intro y _ _ _
    rw [hz0, mul_zero]
  obtain ⟨N, hN⟩ := S.nil j hjJ
  let P : ℕ → Prop := fun k => ∃ b, e * b = b ∧ b * e = b ∧ z = b * j ^ k
  have hP0 : P 0 := ⟨z, hez, hze, by rw [pow_zero, mul_one]⟩
  have hex : ∃ k, ¬ P k := ⟨N, fun ⟨b, _, _, hb⟩ => hz0 (by rw [hb, hN, mul_zero])⟩
  have hm0 : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (h ▸ hP0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hPk : P k := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    exact not_not.mp this
  have hnP : ¬ P (k + 1) := by
    have := Nat.find_spec hex
    rwa [hk] at this
  obtain ⟨b, heb, hbe, hzb⟩ := hPk
  rcases he.mem_jacobson_or_isUnit b heb hbe with hbJ | ⟨d, -, -, -, hdb⟩
  · exfalso
    obtain ⟨b', heb', hb'e, hb'⟩ := hgen b heb hbe hbJ
    exact hnP ⟨b', heb', hb'e, by rw [hzb, hb', pow_succ', mul_assoc]⟩
  · have hjk : j ^ (k + 1) = 0 := by
      have h1 : b * j ^ (k + 1) = 0 := by rw [pow_succ, ← mul_assoc, ← hzb, hz]
      calc j ^ (k + 1) = e * j ^ (k + 1) := by rw [pow_succ', ← mul_assoc, hej]
        _ = d * b * j ^ (k + 1) := by rw [hdb]
        _ = 0 := by rw [mul_assoc, h1, mul_zero]
    intro y hey hye hyJ
    obtain ⟨b'', -, -, hb''⟩ := hgen (y * b) (by rw [← mul_assoc, hey])
      (by rw [mul_assoc, hbe]) ((Ring.jacobson A).mul_mem_right b hyJ)
    rw [hzb, ← mul_assoc, hb'', mul_assoc, ← pow_succ', hjk, mul_zero]

/-- For `z` in the corner of a local `e` with `z J = 0`, also `J z = 0`. -/
theorem jacobson_mul_corner_eq_zero {e : A} (he : IsLocalIdempotent e) {z : A} (hez : e * z = z)
    (hze : z * e = z) (hz : ∀ y ∈ J, z * y = 0) : ∀ y ∈ J, y * z = 0 := by
  obtain ⟨j, hej, -, hjJ, hgen⟩ := exists_gen S he
  have hcorner := mul_corner_eq_zero S he hej hjJ hgen hez hze (hz j hjJ)
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  intro y hy
  rw [← one_mul (y * z), ← hc.complete, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain ⟨a, u, hea, -, -, hue, -, hua⟩ := S.iso e (c l) he (hcl l)
  have hy' : a * y * e * z = 0 := hcorner (a * y * e)
    (by rw [← mul_assoc, ← mul_assoc, hea]) (by rw [mul_assoc, he.isIdempotentElem.eq])
    ((Ring.jacobson A).mul_mem_right e ((Ring.jacobson A).mul_mem_left a hy))
  calc c l * (y * z) = u * a * y * (e * z) := by rw [hua, hez]; simp only [mul_assoc]
    _ = u * (a * y * e * z) := by simp only [mul_assoc]
    _ = 0 := by rw [hy', mul_zero]

/-- **`l(J) ⊆ r(J)`**: `x J = 0` implies `J x = 0`. -/
theorem jacobson_mul_eq_zero {x : A} (hx : ∀ y ∈ J, x * y = 0) : ∀ y ∈ J, y * x = 0 := by
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  intro y hy
  rw [← mul_one (y * x), ← hc.complete, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hsum : y * x * c k = ∑ m, y * c m * x * c k := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hc.complete, mul_one]
  rw [hsum]
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain ⟨a, u, hea, ham, hmu, huk, -, hua⟩ := S.iso (c k) (c m) (hcl k) (hcl m)
  have hz := jacobson_mul_corner_eq_zero S (hcl k) (z := a * x * c k)
    (by rw [← mul_assoc, ← mul_assoc, hea]) (by rw [mul_assoc, (hcl k).isIdempotentElem.eq])
    (fun y' hy' => by
      rw [mul_assoc, mul_assoc, (hx _ ((Ring.jacobson A).mul_mem_left (c k) hy')), mul_zero])
    (y * u) ((Ring.jacobson A).mul_mem_right u hy)
  calc y * c m * x * c k = y * (u * a) * x * c k := by rw [hua]
    _ = y * u * (a * x * c k) := by simp only [mul_assoc]
    _ = 0 := hz

/-- **The left Dieudonné condition** from uniseriality of `A e` and `l(J) ⊆ r(J)`. -/
theorem eqCond_op : EQCond Aᵐᵒᵖ := by
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  intro ε a b hε ha0 hεa hb
  have he := NY422.isLocalIdempotent_unop hε
  have hae : a.unop * ε.unop = a.unop := by rw [← unop_mul, hεa]
  have ha0' : a.unop ≠ 0 := fun h => ha0 (by rw [← op_unop a, h, op_zero])
  have hbJ : ∀ j ∈ Ring.jacobson A, b.unop * j = 0 := fun j hj => by
    have := congrArg unop (hb (op j) (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj))
    simpa using this
  have hJb := jacobson_mul_eq_zero S hbJ
  obtain ⟨s, hs⟩ := PIRBlocks.exists_mul_eq_of_lchain S.hL hc.complete hcl he
    (z := b.unop * ε.unop) (a := a.unop) (by rw [mul_assoc, he.isIdempotentElem.eq])
    (fun j hj => by rw [← mul_assoc, hJb j hj, zero_mul]) hae ha0'
  refine ⟨op s, unop_injective ?_⟩
  rw [unop_mul, unop_mul, unop_op]
  exact hs.symm

/-- `r(J) ⊆ l(J)` (block condition, uniserial local columns, nilpotent radical). -/
theorem mul_jacobson_eq_zero {x : A} (hx : ∀ y ∈ J, y * x = 0) : ∀ y ∈ J, x * y = 0 := by
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  exact PIRBlocks.mul_jacobson_eq_zero_of_lchain S.hB S.hL hc.complete hcl S.nilJ hx

/-- **Both Dieudonné conditions ⟹ quasi-Frobenius** (the right one given). -/
theorem P_19_of_eqCond [IsArtinianRing A] (hEQ : EQCond A) : P_19 A := by
  have hR : IsSemiperfectRing A := IsSemiprimaryRing.isSemiperfectRing
  have hfl := UtumiQF.isFiniteLength_op_of_rAnn_wcovBy fun _ _ h => rAnn_wcovBy' hR hEQ h
  have : IsArtinianRing Aᵐᵒᵖ := UtumiQF.isArtinianRing_op_of_isArtinian hfl.1
  exact PIRSerial.P_19_of_eqCond hEQ (eqCond_op S)

/-- **A primary left Artinian left PIR that is right CS is quasi-Frobenius.** -/
theorem P_19_of_isCSRing_op [IsArtinianRing A] (hcs : IsCSRing Aᵐᵒᵖ) : P_19 A := by
  have hR : IsSemiperfectRing A := IsSemiprimaryRing.isSemiperfectRing
  exact P_19_of_eqCond S fun e a b he ha0 hea hb =>
    NY422.exists_mul_eq_right hR hcs he ha0 hea (mul_jacobson_eq_zero S hb)

/-! ### Right Bezout -/

/-- **Right Bezout ⟹ `e J e = j (e A e)`.**  Otherwise some `x ∈ eJe` is right-independent from
`j` over the corner; the "scalar matrices" `j' = Σ uₗ j aₗ`, `x' = Σ uₗ x aₗ` are then
right-independent over `A` modulo `J`, and a generator `y` of `j' A + x' A` yields an injective
`A × A → A`, impossible as `A` is left Artinian. -/
theorem exists_mul_of_isBezout_op [IsArtinianRing A] [Nontrivial A] (hbez : IsBezout Aᵐᵒᵖ)
    {e j : A} (he : IsLocalIdempotent e) (hej : e * j = j) (hje : j * e = j) (hjJ : j ∈ J)
    (hgen : ∀ y, e * y = y → y * e = y → y ∈ J → ∃ b, e * b = b ∧ b * e = b ∧ y = b * j) :
    ∀ x, e * x = x → x * e = x → x ∈ J → ∃ b, x = j * b := by
  classical
  intro x hex hxe hxJ
  by_contra hno
  push Not at hno
  -- independence in the corner
  have hind : ∀ α β : A, e * α = α → α * e = α → e * β = β → β * e = β →
      j * α + x * β = 0 → α ∈ J ∧ β ∈ J := by
    intro α β heα hαe heβ hβe h0
    have hxβ : x * β = -(j * α) := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
    rcases he.mem_jacobson_or_isUnit β heβ hβe with hβJ | ⟨γ, -, hγe, hβγ, -⟩
    · refine ⟨?_, hβJ⟩
      rcases he.mem_jacobson_or_isUnit α heα hαe with hαJ | ⟨γ, -, hγe, hαγ, -⟩
      · exact hαJ
      exfalso
      obtain ⟨b, heb, -, hxb⟩ := hgen x hex hxe hxJ
      obtain ⟨b₂, -, hb₂e, hb₂⟩ := hgen (β * γ) (by rw [← mul_assoc, heβ])
        (by rw [mul_assoc, hγe]) ((Ring.jacobson A).mul_mem_right γ hβJ)
      obtain ⟨b₃, heb₃, -, hb₃⟩ := hgen (j * b₂) (by rw [← mul_assoc, hej])
        (by rw [mul_assoc, hb₂e]) ((Ring.jacobson A).mul_mem_right b₂ hjJ)
      have hj : j = -(b * b₃ * j * j) := by
        calc j = j * (α * γ) := by rw [hαγ, hje]
          _ = (j * α) * γ := by rw [mul_assoc]
          _ = -(x * β) * γ := by rw [hxβ, neg_neg]
          _ = -(x * (β * γ)) := by rw [neg_mul, mul_assoc]
          _ = -(b * j * (b₂ * j)) := by rw [hb₂, ← hxb]
          _ = -(b * (j * b₂) * j) := by simp only [mul_assoc]
          _ = -(b * (b₃ * j) * j) := by rw [hb₃]
          _ = -(b * b₃ * j * j) := by simp only [mul_assoc]
      set g := e + b * b₃ * j with hg
      have hgj : g * j = 0 := by
        calc g * j = j + b * b₃ * j * j := by rw [hg, add_mul, hej]
          _ = 0 := (eq_neg_iff_add_eq_zero.mp hj)
      have hbJ' : b * b₃ * j ∈ J := (Ring.jacobson A).mul_mem_left _ hjJ
      have hgJ : g ∉ J := fun h => he.not_mem_jacobson (by
        have := sub_mem h hbJ'
        rwa [hg, add_sub_cancel_right] at this)
      rcases he.mem_jacobson_or_isUnit g
          (by rw [hg, mul_add, he.isIdempotentElem.eq, ← mul_assoc, ← mul_assoc, heb])
          (by rw [hg, add_mul, he.isIdempotentElem.eq, mul_assoc, hje]) with h | ⟨g', -, -, -, hg'g⟩
      · exact hgJ h
      have hj0 : j = 0 := by
        calc j = e * j := hej.symm
          _ = g' * g * j := by rw [hg'g]
          _ = 0 := by rw [mul_assoc, hgj, mul_zero]
      exact hno 0 (by rw [hxb, hj0, mul_zero, mul_zero])
    · exfalso
      refine hno (-(α * γ)) ?_
      calc x = x * (β * γ) := by rw [hβγ, hxe]
        _ = (x * β) * γ := (mul_assoc _ _ _).symm
        _ = -(j * α) * γ := by rw [hxβ]
        _ = j * -(α * γ) := by rw [neg_mul, mul_neg, mul_assoc]
  -- scalar matrices
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  choose a u hea hac hcu hue hau hua using fun l => S.iso e (c l) he (hcl l)
  have hortho : ∀ l m, l ≠ m → a l * u m = 0 := fun l m hlm => by
    rw [← hac l, ← hcu m, mul_assoc, ← mul_assoc (c l), hc.ortho hlm, zero_mul, mul_zero]
  have hmulsum : ∀ (t : A) l, a l * (∑ m, u m * t * a m) = e * t * a l := by
    intro t l
    rw [Finset.mul_sum, Finset.sum_eq_single l]
    · simp only [← mul_assoc]; rw [hau]
    · intro m _ hml
      simp only [← mul_assoc]
      rw [hortho l m (Ne.symm hml), zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hj'l : ∀ l, a l * (∑ m, u m * j * a m) = j * a l := fun l => by rw [hmulsum, hej]
  have hx'l : ∀ l, a l * (∑ m, u m * x * a m) = x * a l := fun l => by rw [hmulsum, hex]
  generalize ∑ m, u m * j * a m = j' at hj'l
  generalize ∑ m, u m * x * a m = x' at hx'l
  have hexp : ∀ γ : A, γ = ∑ l, ∑ k, u l * (a l * γ * u k) * a k := fun γ => by
    have h1 : ∀ l k, u l * (a l * γ * u k) * a k = c l * γ * c k := fun l k => by
      rw [← hua l, ← hua k]; simp only [mul_assoc]
    simp only [h1]
    calc γ = (∑ l, c l) * γ * (∑ k, c k) := by rw [hc.complete, one_mul, mul_one]
      _ = ∑ l, ∑ k, c l * γ * c k := by rw [Finset.sum_mul, Finset.sum_mul_sum]
  have hindA : ∀ α β : A, j' * α + x' * β = 0 → α ∈ J ∧ β ∈ J := by
    intro α β h0
    have hlk : ∀ l k, a l * α * u k ∈ J ∧ a l * β * u k ∈ J := by
      intro l k
      refine hind _ _ (by rw [← mul_assoc, ← mul_assoc, hea]) (by rw [mul_assoc, hue])
        (by rw [← mul_assoc, ← mul_assoc, hea]) (by rw [mul_assoc, hue]) ?_
      have e1 : a l * (j' * α + x' * β) * u k =
          j * (a l * α * u k) + x * (a l * β * u k) := by
        rw [mul_add, add_mul, ← mul_assoc (a l) j', hj'l, ← mul_assoc (a l) x', hx'l]
        simp only [mul_assoc]
      rw [← e1, h0, mul_zero, zero_mul]
    have hsum : ∀ f : Fin n → Fin n → A, (∀ l k, f l k ∈ J) →
        ∑ l, ∑ k, u l * f l k * a k ∈ J := fun f hf =>
      Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun k _ =>
        (Ring.jacobson A).mul_mem_right _ ((Ring.jacobson A).mul_mem_left _ (hf l k))
    exact ⟨(hexp α).symm ▸ hsum _ fun l k => (hlk l k).1,
      (hexp β).symm ▸ hsum _ fun l k => (hlk l k).2⟩
  -- the generator of `j' A + x' A`
  obtain ⟨y, hy⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {op j', op x'})
    ⟨{op j', op x'}, by simp⟩).principal
  have hy' : Ideal.span {op j', op x'} = Ideal.span {y} := hy
  obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.mp
    (hy' ▸ Ideal.subset_span (by simp) : op j' ∈ Ideal.span {y})
  obtain ⟨r2, hr2⟩ := Ideal.mem_span_singleton'.mp
    (hy' ▸ Ideal.subset_span (by simp) : op x' ∈ Ideal.span {y})
  obtain ⟨s1, s2, hs⟩ := Ideal.mem_span_pair.mp
    (hy'.symm ▸ Ideal.mem_span_singleton_self y : y ∈ Ideal.span {op j', op x'})
  have hq1 : j' = y.unop * r1.unop := by simpa using (congrArg unop hr1).symm
  have hq2 : x' = y.unop * r2.unop := by simpa using (congrArg unop hr2).symm
  have hY : y.unop = j' * s1.unop + x' * s2.unop := by simpa using (congrArg unop hs).symm
  set p1 := s1.unop
  set p2 := s2.unop
  set q1 := r1.unop
  set q2 := r2.unop
  have e1 : j' * (p1 * q1 - 1) + x' * (p2 * q1) = 0 := by
    have : j' * (p1 * q1 - 1) + x' * (p2 * q1) = (j' * p1 + x' * p2) * q1 - j' := by noncomm_ring
    rw [this, ← hY, ← hq1, sub_self]
  have e2 : j' * (p1 * q2) + x' * (p2 * q2 - 1) = 0 := by
    have : j' * (p1 * q2) + x' * (p2 * q2 - 1) = (j' * p1 + x' * p2) * q2 - x' := by noncomm_ring
    rw [this, ← hY, ← hq2, sub_self]
  obtain ⟨h11, h21⟩ := hindA _ _ e1
  obtain ⟨h12, h22⟩ := hindA _ _ e2
  -- an injective `A × A → A`
  let f : A × A →ₗ[A] A :=
    LinearMap.coprod (LinearMap.toSpanSingleton A A p1) (LinearMap.toSpanSingleton A A p2)
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v1, v2⟩ hv
    simp only [f, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hv
    have k1 : v1 * (p1 * q1) + v2 * (p2 * q1) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hv, zero_mul]
    have k2 : v1 * (p1 * q2) + v2 * (p2 * q2) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hv, zero_mul]
    have u11 : IsUnit (p1 * q1) := by
      have := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (x := 1 - p1 * q1) (by rw [← neg_sub]; exact neg_mem h11)
      rwa [sub_sub_cancel] at this
    obtain ⟨U, hU⟩ := u11
    have hv1 : v1 = -(v2 * (p2 * q1)) * ↑U⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, hU]
      exact eq_neg_of_add_eq_zero_left k1
    have hunit : IsUnit (p2 * q2 - p2 * q1 * ↑U⁻¹ * (p1 * q2)) := by
      have hmem : (1 - p2 * q2) + p2 * q1 * ↑U⁻¹ * (p1 * q2) ∈ J :=
        add_mem (by rw [← neg_sub]; exact neg_mem h22)
          ((Ring.jacobson A).mul_mem_right _ ((Ring.jacobson A).mul_mem_right _ h21))
      have := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hmem
      convert this using 1
      noncomm_ring
    have hv2 : v2 = 0 := by
      refine (hunit.mul_left_eq_zero).mp ?_
      have : v2 * (p2 * q2 - p2 * q1 * ↑U⁻¹ * (p1 * q2)) =
          v1 * (p1 * q2) + v2 * (p2 * q2) := by
        rw [hv1]; noncomm_ring
      rw [this, k2]
    rw [hv1, hv2] at *
    simp
  have := IsArtinian.subsingleton_of_injective hinj
  exact false_of_nontrivial_of_subsingleton A

/-- **`e J ⊆ j A`** once `e J e = j (e A e)`. -/
theorem mem_mul_of_corner {e j : A} (he : IsLocalIdempotent e)
    (hright : ∀ x, e * x = x → x * e = x → x ∈ J → ∃ b, x = j * b) :
    ∀ y ∈ J, ∃ b, e * y = j * b := by
  intro y hy
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  choose a u hea hac hcu hue hau hua using fun l => S.iso e (c l) he (hcl l)
  have : ∀ l, ∃ b, e * y * u l = j * b := fun l =>
    hright (e * y * u l) (by rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq])
      (by rw [mul_assoc, hue]) ((Ring.jacobson A).mul_mem_right _
        ((Ring.jacobson A).mul_mem_left _ hy))
  choose b hb using this
  refine ⟨∑ l, b l * a l, ?_⟩
  calc e * y = e * y * ∑ l, c l := by rw [hc.complete, mul_one]
    _ = ∑ l, e * y * u l * a l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← hua l]; simp only [mul_assoc]
    _ = ∑ l, j * (b l * a l) := Finset.sum_congr rfl fun l _ => by rw [hb l, mul_assoc]
    _ = j * ∑ l, b l * a l := by rw [Finset.mul_sum]

/-- With `e J ⊆ j A`, every nonzero `x ∈ e A` generates `e jᵏ A` for some `k`: `e A` is
uniserial. -/
theorem exists_pow {e j : A} (he : IsLocalIdempotent e) (hje : j * e = j) (hjJ : j ∈ J)
    (heJ : ∀ y ∈ J, ∃ b, e * y = j * b) {x : A} (hex : e * x = x) (hx0 : x ≠ 0) :
    ∃ k, (∃ m, x = e * j ^ k * m) ∧ ∃ d, x * d = e * j ^ k := by
  classical
  obtain ⟨N, hN⟩ := S.nil j hjJ
  have hpe : ∀ k, e * j ^ k * e = e * j ^ k := by
    intro k
    induction k with
    | zero => simp [he.isIdempotentElem.eq]
    | succ k ih => rw [pow_succ, ← mul_assoc, mul_assoc _ j e, hje]
  let P : ℕ → Prop := fun k => ∃ m, x = e * j ^ k * m
  have hP0 : P 0 := ⟨x, by rw [pow_zero, mul_one, hex]⟩
  have hex' : ∃ k, ¬ P k := ⟨N, fun ⟨m, hm⟩ => hx0 (by rw [hm, hN, mul_zero, zero_mul])⟩
  have hm0 : Nat.find hex' ≠ 0 := fun h => Nat.find_spec hex' (h ▸ hP0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hPk : P k := not_not.mp (Nat.find_min hex' (show k < Nat.find hex' by omega))
  have hnP : ¬ P (k + 1) := by
    have := Nat.find_spec hex'
    rwa [hk] at this
  obtain ⟨m, hm⟩ := hPk
  refine ⟨k, ⟨e * m, by rw [← mul_assoc, hpe]; exact hm⟩, ?_⟩
  by_cases hmJ : e * m ∈ J
  · exfalso
    obtain ⟨b, hb⟩ := heJ _ hmJ
    refine hnP ⟨b, ?_⟩
    calc x = e * j ^ k * e * (e * m) := by
          rw [hpe, ← mul_assoc, hpe, hm]
      _ = e * j ^ k * (e * (e * m)) := by simp only [mul_assoc]
      _ = e * j ^ (k + 1) * b := by rw [hb, pow_succ]; simp only [mul_assoc]
  · obtain ⟨d, hd⟩ := exists_mul_eq_of_notMem he
      (by rw [← mul_assoc, he.isIdempotentElem.eq]) hmJ
    refine ⟨d, ?_⟩
    calc x * d = e * j ^ k * e * m * d := by rw [hpe, hm]
      _ = e * j ^ k * (e * m * d) := by simp only [mul_assoc]
      _ = e * j ^ k := by rw [hd, hpe]

/-- **A primary left Artinian left PIR that is right Bezout is quasi-Frobenius.** -/
theorem P_19_of_isBezout_op [IsArtinianRing A] [Nontrivial A] (hbez : IsBezout Aᵐᵒᵖ) :
    P_19 A := by
  refine P_19_of_eqCond S fun e a b he ha0 hea hb => ?_
  obtain ⟨j, hej, hje, hjJ, hgen⟩ := exists_gen S he
  have hright := exists_mul_of_isBezout_op S hbez he hej hje hjJ hgen
  have heJ := mem_mul_of_corner S he hright
  have hbJ := mul_jacobson_eq_zero S hb
  by_cases heb : e * b = 0
  · exact ⟨0, by rw [heb, mul_zero]⟩
  obtain ⟨k, ⟨m, hm⟩, d, hd⟩ := exists_pow S he hje hjJ heJ hea ha0
  obtain ⟨k', ⟨m', hm'⟩, d', hd'⟩ := exists_pow S he hje hjJ heJ
    (by rw [← mul_assoc, he.isIdempotentElem.eq]) heb
  have hz : e * j ^ (k' + 1) = 0 := by
    rw [pow_succ, ← mul_assoc, ← hd']
    simp only [mul_assoc]
    rw [hbJ _ ((Ring.jacobson A).mul_mem_left d' hjJ), mul_zero]
  have hkk : k ≤ k' := by
    by_contra hlt
    push Not at hlt
    apply ha0
    have : e * j ^ k = 0 := by
      rw [show k = (k' + 1) + (k - (k' + 1)) by omega, pow_add, ← mul_assoc, hz, zero_mul]
    rw [hm, this, zero_mul]
  refine ⟨d * j ^ (k' - k) * m', ?_⟩
  calc e * b = e * j ^ k' * m' := hm'
    _ = e * j ^ k * j ^ (k' - k) * m' := by
      rw [mul_assoc e (j ^ k), ← pow_add, Nat.add_sub_cancel' hkk]
    _ = a * d * j ^ (k' - k) * m' := by rw [hd]
    _ = a * (d * j ^ (k' - k) * m') := by simp only [mul_assoc]

/-! ### Right nonsingular -/

/-- If `J ≠ 0`, every `x` with `x J = 0` lies in `J`: otherwise some `c_k` (hence, by
primeness, every local column) would kill `J`. -/
theorem mem_jacobson_of_mul_eq_zero (hJ0 : J ≠ ⊥) {x : A} (hx : ∀ y ∈ J, x * y = 0) : x ∈ J := by
  by_contra hxJ
  obtain ⟨n, c, hc, hcl⟩ := S.complete
  have hexp : x = ∑ l, ∑ k, c l * x * c k := by
    calc x = (∑ l, c l) * x * (∑ k, c k) := by rw [hc.complete, one_mul, mul_one]
      _ = ∑ l, ∑ k, c l * x * c k := by rw [Finset.sum_mul, Finset.sum_mul_sum]
  obtain ⟨l, k, hkl⟩ : ∃ l k, c l * x * c k ∉ J := by
    by_contra hcon
    push Not at hcon
    exact hxJ (hexp ▸ Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun k _ => hcon l k)
  obtain ⟨a, u, hea, -, -, -, -, hua⟩ := S.iso (c k) (c l) (hcl k) (hcl l)
  have hzJ : a * x * c k ∉ J := fun h => hkl (by
    rw [← hua, show u * a * x * c k = u * (a * x * c k) by simp only [mul_assoc]]
    exact (Ring.jacobson A).mul_mem_left u h)
  rcases (hcl k).mem_jacobson_or_isUnit (a * x * c k) (by rw [← mul_assoc, ← mul_assoc, hea])
      (by rw [mul_assoc, (hcl k).isIdempotentElem.eq]) with h | ⟨w, -, -, hzw, -⟩
  · exact hzJ h
  have hck : ∀ y ∈ J, c k * y = 0 := fun y hy => by
    rw [← hzw, show a * x * c k * w * y = a * (x * (c k * w * y)) by simp only [mul_assoc],
      hx _ ((Ring.jacobson A).mul_mem_left _ hy), mul_zero]
  apply hJ0
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot, ← one_mul y, ← hc.complete, Finset.sum_mul]
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain ⟨a', u', hea', -, -, -, -, hua'⟩ := S.iso (c k) (c m) (hcl k) (hcl m)
  rw [← hua', show u' * a' * y = u' * (c k * (a' * y)) by rw [← mul_assoc (c k), hea']; simp only [mul_assoc],
    hck _ ((Ring.jacobson A).mul_mem_left _ hy), mul_zero]

/-- **A primary left Artinian left PIR with nonzero right socle that is right nonsingular is
semisimple.** -/
theorem isSemisimpleRing_of_nonsingular [IsArtinianRing A] (h100 : Ring.socle Aᵐᵒᵖ ≠ ⊥)
    (hns : IsLeftNonsingular Aᵐᵒᵖ) : IsSemisimpleRing A := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  by_contra hJ0
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h100
  have hwJ' : ∀ y ∈ J, z.unop * y = 0 := Dieudonne.mem_socleRight.mp
    (Dieudonne.op_mem_socle_op_iff_mem_socleRight.mp (by simpa using hz))
  have hwJ := mem_jacobson_of_mul_eq_zero S hJ0 hwJ'
  apply hz0
  refine hns z fun K hK => ?_
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hyJ : ∀ j ∈ J, k.unop * j = 0
  · have hyJ' := mem_jacobson_of_mul_eq_zero S hJ0 hyJ
    refine (Submodule.ne_bot_iff _).mpr ⟨k, Submodule.mem_inf.mpr ⟨?_, hk⟩, hk0⟩
    rw [mem_leftAnnihilator]
    rintro _ rfl
    apply unop_injective
    simp [hwJ' _ hyJ']
  · push Not at hyJ
    obtain ⟨j, hj, hyj⟩ := hyJ
    refine (Submodule.ne_bot_iff _).mpr ⟨op j * k, Submodule.mem_inf.mpr
      ⟨?_, Ideal.mul_mem_left K _ hk⟩, fun h => hyj (by simpa using congrArg unop h)⟩
    rw [mem_leftAnnihilator]
    rintro _ rfl
    apply unop_injective
    simp [hwJ' _ ((Ring.jacobson A).mul_mem_left _ hj)]

omit S

/-- A quasi-Frobenius ring is right simple-injective. -/
theorem P_107_right_of_P_19 (h : P_19 A) : P_107.right A :=
  P_107_left_of_P_80_left (R := Aᵐᵒᵖ) (P_19.symmetric h).2

end PIRPrimaryQF

end DartLean
