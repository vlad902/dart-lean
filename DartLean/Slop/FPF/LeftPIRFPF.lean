module

public import DartLean.Slop.Divisibility.LeftPIRCoherent
public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian
public import DartLean.Slop.RingTheorems.T_100774
public import DartLean.Slop.RingTheorems.T_101077
public import DartLean.Slop.Distributive.PIRDistributive
public import DartLean.Slop.RingTheorems.T_101221
public import DartLean.Slop.Divisibility.LeftPIRCS
public import DartLean.Slop.RingTheorems.T_101216
public import DartLean.Slop.RingTheorems.T_100568

@[expose] public section

universe u

namespace DartLean

/-! # Left principal ideal rings that are right serial or right distributive are FPF

A left principal ideal ring `R` that is right serial, or right distributive, is right coherent,
so (`LeftPIRCoherent.exists_decomposition`) it is a finite product of prime left PIRs and of rings
that are Artinian on both sides.  Every factor is FPF on both sides:

* **Artinian factor.**  It is quasi-Frobenius (`T_100200`: a left PIR that is right serial and
  left Artinian, resp. a two-sided PIR that is left Artinian), and a QF ring is FPF on both sides
  (`T_256`).
* **Prime factor, right distributive.**  It is right duo (`T_101077`), hence a domain, and a left
  PID right duo domain is left duo (`leftDuo_of_rightDuo`: `bR = Rc`, `c = be`, and `e` is a
  unit).  An Ore domain that is Bezout and duo on a side is FPF on that side (`T_100774`).
* **Prime factor, right serial.**  It is serial and Noetherian on both sides (Tuganbaev 11.75,
  `SerialSemiprimeNoeth`), so it carries a complete family of local idempotents `eₖ` with every
  `eₖR` and `Reₖ` uniserial (`NoethSerial.Setup`), and every nonzero corner `eₖReₖ` has a
  non-nilpotent non-unit unless the factor is Artinian.  For one nonzero `eᵢ`:
  - **`eᵢ` is full** (`one_mem_span`).  Pick `0 ≠ yₖ ∈ eᵢReₖ` (prime).  The left ideal
    `Σ R yₖ = R x` is principal; writing `x eₖ = cₖ yₖ` and `yₖ = dₖ x`, injectivity of right
    multiplication by `yₖ` on `R eᵢ` gives `uₖ cₗ = δₖₗ eᵢ` (`uₖ = eᵢ dₖ`), so the `gₖ = cₖ uₖ`
    are orthogonal idempotents in `R eᵢ R`, as many as the `eₖ`.  A uniform-dimension count
    (`R = ⊕ R eₖ` with `R eₖ` uniform) forces `Σ gₖ = 1`.
  - **`eᵢReᵢ` is a Noetherian two-sided chain domain**, so (Puninski 7.16) every nonzero element
    is `u pᵏ = pᵏ v`; it is bounded and hence FPF on both sides (`ChainDomainFPF`).
  - FPF ascends along a full corner (Faith–Page 1.2D, `Corner.fpf_of_corner`), and a semiperfect
    semiprime left FPF ring is right FPF (`T_101221`).
-/

namespace LeftPIRFPF

open MulOpposite

/-! ### Generic facts -/

/-- A quasi-Frobenius ring is FPF on both sides (`T_256`). -/
theorem fpf_of_P_19 {R : Type u} [Ring R] (h : P_19 R) : P_79.left R ∧ P_79.right R :=
  ⟨(T_256.mp h).2, ((T_256 (R := Rᵐᵒᵖ)).mp ((SymmetricRingProperty.symmetric_iff R P_19).mp h)).2⟩

/-- The zero ring is FPF. -/
theorem P_79_left_of_subsingleton {R : Type u} [Ring R] [Subsingleton R] : P_79.left R :=
  fun _ _ _ _ _ => ⟨0, 0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem fpf_of_subsingleton {R : Type u} [Ring R] [Subsingleton R] :
    P_79.left R ∧ P_79.right R :=
  ⟨P_79_left_of_subsingleton, P_79_left_of_subsingleton (R := Rᵐᵒᵖ)⟩

/-- **FPF through the decomposition of a right coherent left PIR.**  If every factor that is a
left PIR, satisfies `Q` on the right, and is prime or Artinian on both sides, is FPF on both
sides, so is `R`. -/
theorem fpf_of_decomposition {R : Type u} [Ring R] (h66 : P_66.left R) (h87 : P_87.right R)
    (Q : RingProperty.{u}) (hQ : MP_100001 Q) (hRQ : Q.right R)
    (hfac : ∀ (B : Type u) [Ring B], IsPrincipalIdealRing B → Q.right B →
      (P_9 B ∨ (IsArtinianRing B ∧ IsArtinianRing Bᵐᵒᵖ)) → P_79.left B ∧ P_79.right B) :
    P_79.left R ∧ P_79.right R := by
  have : IsPrincipalIdealRing R := h66
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fpf_of_subsingleton
  obtain ⟨ι, _, _, B, _, ⟨φ⟩, hB⟩ := LeftPIRCoherent.exists_decomposition h87
  have hQB : ∀ i, Q.right (B i) := LeftPIRCoherent.right_of_pi hQ
    (LeftPIRCoherent.right_of_ringEquiv φ hRQ)
  have hf := fun i => hfac (B i) (hB i).1 (hQB i) (hB i).2
  exact ⟨P_79.well_defined φ.symm (MP_5_P_79 B fun i => (hf i).1),
    LeftPIRCoherent.right_of_ringEquiv φ.symm
      (LeftPIRCoherent.right_pi MP_5_P_79 fun i => (hf i).2)⟩

/-! ### Duo domains -/

section Duo

variable {B : Type u} [Ring B]

/-- **A left PID domain that is right duo is left duo.**  `bR` is a two-sided ideal, so
`bR = Rc` with `c = be`, `b = dc`; right duo gives `db = bd'`, so `d'e = 1` and `e` is a unit,
whence `bR = Rbe` gives `bR ⊆ Rb`. -/
theorem leftDuo_of_rightDuo [IsDomain B] [IsPrincipalIdealRing B]
    (hD : ∀ a r : B, ∃ c, r * a = a * c) (b r : B) : ∃ s, b * r = s * b := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb]⟩
  let I : Ideal B :=
    { carrier := {x | ∃ y, x = b * y}
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y + z, by rw [mul_add]⟩
      zero_mem' := ⟨0, by rw [mul_zero]⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        obtain ⟨d, hd⟩ := hD b c
        exact ⟨d * y, by rw [smul_eq_mul, ← mul_assoc, hd, mul_assoc]⟩ }
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal I).principal
  have hcI : c ∈ I := by rw [hc]; exact Submodule.mem_span_singleton_self c
  obtain ⟨e, rfl⟩ := hcI
  have hbI : b ∈ I := ⟨1, (mul_one b).symm⟩
  rw [hc] at hbI
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hbI
  rw [smul_eq_mul] at hd
  obtain ⟨d', hd'⟩ := hD b d
  have h1 : d' * e = 1 := by
    apply mul_left_cancel₀ hb
    rw [mul_one, ← mul_assoc, ← hd', mul_assoc, hd]
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero, mul_zero] at hd
    exact hb hd.symm
  have h2 : e * d' = 1 := by
    have : (e * d' - 1) * e = 0 := by rw [sub_mul, mul_assoc, h1, mul_one, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right he0)
  have hbr : b * r * e ∈ I := ⟨r * e, by rw [mul_assoc]⟩
  rw [hc] at hbr
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hbr
  rw [smul_eq_mul] at hs
  refine ⟨s, ?_⟩
  calc b * r = b * r * e * d' := by rw [mul_assoc (b * r), h2, mul_one]
    _ = s * b := by rw [← hs, mul_assoc s, mul_assoc, h2, mul_one]

/-- A domain whose principal right ideals are left ideals is left Ore. -/
theorem P_69_left_of_leftDuo [IsDomain B] (hL : ∀ a r : B, ∃ c, a * r = c * a) : P_69.left B := by
  refine ⟨inferInstance, ?_⟩
  exact OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr fun r s => by
    obtain ⟨c, hc⟩ := hL s r
    exact ⟨c, s, hc⟩

/-- **A prime left PIR that is right distributive is FPF on both sides**: it is a domain that is
duo on both sides, Bezout on both sides and Ore on both sides (`T_100774`). -/
theorem fpf_of_prime_of_rightDuo [IsPrincipalIdealRing B] (hprime : P_9 B) (h84 : P_84.right B) :
    P_79.left B ∧ P_79.right B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact fpf_of_subsingleton
  have hD := DuoBezoutFPF.rightDuo_elem h84
  have : NoZeroDivisors B := ⟨fun {a b} hab => by
    refine hprime a b fun r => ?_
    obtain ⟨c, hc⟩ := hD b r
    rw [mul_assoc, hc, ← mul_assoc, hab, zero_mul]⟩
  have : IsDomain B := NoZeroDivisors.to_isDomain B
  have hL := leftDuo_of_rightDuo hD
  have h84l : P_84.left B := fun I => ⟨fun {a} r ha => by
    obtain ⟨s, hs⟩ := hL a r
    rw [hs]
    exact I.mul_mem_left s ha⟩
  have hLop : ∀ a r : Bᵐᵒᵖ, ∃ c, a * r = c * a := fun a r => by
    obtain ⟨c, hc⟩ := hD (unop a) (unop r)
    exact ⟨op c, unop_injective (by simpa using hc)⟩
  have h69r : P_69.right B := P_69_left_of_leftDuo hLop
  have h69l : P_69.left B := P_69_left_of_leftDuo hL
  have h67 : P_67.left B := (inferInstance : IsBezout B)
  have h67r : P_67.right B := DuoBezoutFPF.isBezout_op_of_rightDuo hD
  exact ⟨T_100774_left ⟨h67, h69r, h84l⟩, T_100774 ⟨h67r, h69l, h84⟩⟩

/-- **A factor of a right distributive left PIR is FPF on both sides.** -/
theorem fpf_factor_distrib [IsPrincipalIdealRing B] (h104 : P_104.right B)
    (h : P_9 B ∨ (IsArtinianRing B ∧ IsArtinianRing Bᵐᵒᵖ)) : P_79.left B ∧ P_79.right B := by
  have h66 : P_66.left B := (inferInstance : IsPrincipalIdealRing B)
  have h64 : P_64.left B := (inferInstance : IsNoetherianRing B)
  obtain ⟨h84, -⟩ := T_101077 ⟨h104, h64⟩
  have h66r : P_66.right B := PIRDistributive.P_66_right_of_P_66_left_of_P_104_right h66 h104
  rcases h with hp | ⟨hA, -⟩
  · exact fpf_of_prime_of_rightDuo hp h84
  · exact fpf_of_P_19 (T_100200_PIR ⟨⟨h66, h66r⟩, hA⟩)

/-- **A left PIR that is right distributive is FPF on both sides.** -/
theorem fpf_of_P_104_right {R : Type u} [Ring R] (h66 : P_66.left R) (h104 : P_104.right R) :
    P_79.left R ∧ P_79.right R := by
  have : IsPrincipalIdealRing R := h66
  have h64 : P_64.left R := (inferInstance : IsNoetherianRing R)
  have h87 : P_87.right R := T_11 (R := Rᵐᵒᵖ) (T_101077 ⟨h104, h64⟩).2
  exact fpf_of_decomposition h66 h87 P_104 MP_100001_P_104 h104
    fun B _ _ hQ h => fpf_factor_distrib hQ h

end Duo


/-! ### Counting orthogonal idempotents -/

section Count

variable {R : Type u} [Ring R]

/-- For orthogonal idempotents, `R fₐ` is disjoint from `⨆_{k ∈ s} R fₖ` when `a ∉ s`. -/
theorem disjoint_span {κ : Type*} {f : κ → R} (hidem : ∀ k, IsIdempotentElem (f k))
    (horth : ∀ k l, k ≠ l → f k * f l = 0) {a : κ} {s : Finset κ} (ha : a ∉ s) :
    Disjoint (Ideal.span {f a}) (⨆ k ∈ s, Ideal.span {f k}) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hle : (⨆ k ∈ s, Ideal.span {f k}) ≤
      LinearMap.ker (LinearMap.toSpanSingleton R R (f a)) := by
    refine iSup₂_le fun k hk => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact horth k a fun h => ha (h ▸ hk)
  have h0 := hle hx'
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h0
  rw [← h0, mul_assoc, (hidem a).eq]

/-- `n` nonzero orthogonal idempotents give `n` independent nonzero left ideals. -/
theorem hasIndepChain_of_orth {κ : Type*} [Fintype κ] (f : κ → R)
    (hidem : ∀ k, IsIdempotentElem (f k)) (horth : ∀ k l, k ≠ l → f k * f l = 0)
    (hne : ∀ k, f k ≠ 0) : HasIndepChain (Fintype.card κ) (⊤ : Ideal R) := by
  classical
  have key : ∀ s : Finset κ, HasIndepChain s.card (⨆ k ∈ s, Ideal.span {f k}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hasIndepChain_zero _
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, hasIndepChain_succ_iff]
      refine ⟨Ideal.span {f a}, ⨆ k ∈ s, Ideal.span {f k}, ?_, ?_, ?_,
        disjoint_span hidem horth ha, ih⟩
      · rw [Ne, Ideal.span_singleton_eq_bot]; exact hne a
      · exact le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl
      · exact iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_insert_of_mem hk) le_rfl
  exact (key Finset.univ).mono le_top

/-- `R e` is uniform when `e ≠ 0` is an idempotent with `R e` uniserial. -/
theorem isUniformSubmodule_span {e : R} (he : IsIdempotentElem e) (hcu : NoethSerial.CU e)
    (he0 : e ≠ 0) : IsUniformSubmodule (Ideal.span {e}) := by
  refine ⟨by rw [Ne, Ideal.span_singleton_eq_bot]; exact he0, fun K L hK hL hK0 hL0 => ?_⟩
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hmul : ∀ z ∈ Ideal.span {e}, z * e = z := fun z hz => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_assoc, he.eq]
  rw [Ne, Submodule.eq_bot_iff]
  push Not
  rcases hcu x y (hmul x (hK hxK)) (hmul y (hL hyL)) with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨x, ⟨hxK, ?_⟩, hx0⟩
    rw [hr]; exact L.smul_mem r hyL
  · refine ⟨y, ⟨?_, hyL⟩, hy0⟩
    rw [hr]; exact K.smul_mem r hxK

/-- In a `Setup`, `R` is the sum of the uniform left ideals `R eₖ`, `eₖ ≠ 0`. -/
theorem isUniformSum_setup {ι : Type*} [Fintype ι] {e : ι → R} (h : NoethSerial.Setup e)
    [DecidablePred fun k => e k ≠ 0] :
    IsUniformSum (Finset.univ.filter fun k => e k ≠ 0).card (⊤ : Ideal R) := by
  classical
  have key : ∀ s : Finset ι,
      IsUniformSum (s.filter fun k => e k ≠ 0).card (⨆ k ∈ s, Ideal.span {e k}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [isUniformSum_zero_iff]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.filter_insert]
      by_cases h0 : e a = 0
      · rw [ite_eq_right (not_not.mpr h0), h0, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
        exact ih
      · rw [ite_eq_left h0, Finset.card_insert_of_notMem fun hm => ha (Finset.mem_filter.mp hm).1,
          isUniformSum_succ_iff]
        exact ⟨_, _, isUniformSubmodule_span (h.idem a) (h.cu a) h0, ih,
          disjoint_span h.idem (fun k l hkl => h.coi.ortho hkl) ha, rfl⟩
  have htop : (⨆ k ∈ (Finset.univ : Finset ι), Ideal.span {e k}) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← h.coi.complete]
    exact Submodule.sum_mem _ fun k hk =>
      (le_iSup₂_of_le k hk le_rfl : Ideal.span {e k} ≤ _) (Ideal.mem_span_singleton_self _)
  have := key Finset.univ
  rw [htop] at this
  exact this

end Count

/-! ### Fullness in a prime left PIR with a serial `Setup` -/

section Full

variable {R : Type u} [Ring R] [IsPrincipalIdealRing R] {ι : Type*} [Fintype ι]
  {e : ι → R}

/-- **Every nonzero `eᵢ` of a serial `Setup` in a prime left PIR is full.** -/
theorem span_eq_top (h : NoethSerial.Setup e) (hD : ∀ i, e i ≠ 0 → NoethSerial.Dm e i)
    (hprime : P_9 R) {i : ι} (hi : e i ≠ 0) : TwoSidedIdeal.span ({e i} : Set R) = ⊤ := by
  classical
  have hy : ∀ k, ∃ y, e i * y = y ∧ y * e k = y ∧ (e k ≠ 0 → y ≠ 0) := by
    intro k
    by_cases hk : e k = 0
    · exact ⟨0, by simp, by simp, fun h => absurd hk h⟩
    · obtain ⟨r, hr⟩ : ∃ r, e i * r * e k ≠ 0 := by
        by_contra! hall
        rcases hprime (e i) (e k) hall with h0 | h0
        · exact hi h0
        · exact hk h0
      refine ⟨e i * r * e k, ?_, ?_, fun _ => hr⟩
      · rw [← mul_assoc, ← mul_assoc, (h.idem i).eq]
      · rw [mul_assoc, (h.idem k).eq]
  choose y hy1 hy2 hy0 using hy
  set L : Ideal R := Ideal.span (Set.range y) with hLdef
  obtain ⟨x, hx⟩ := (IsPrincipalIdealRing.principal L).principal
  have hxL : x ∈ L := by rw [hx]; exact Submodule.mem_span_singleton_self x
  have hLe : ∀ k, ∀ z ∈ L, z * e k ∈ Ideal.span {y k} := by
    intro k z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨l, rfl⟩
      by_cases hlk : l = k
      · subst hlk; rw [hy2]; exact Ideal.mem_span_singleton_self _
      · rw [← hy2 l, mul_assoc, h.coi.ortho hlk, mul_zero]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact add_mem ha hb
    · intro a b _ hb; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hb
  have hc : ∀ k, ∃ c, c * e i = c ∧ x * e k = c * y k := by
    intro k
    obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp (hLe k x hxL)
    exact ⟨c' * e i, by rw [mul_assoc, (h.idem i).eq], by rw [mul_assoc, hy1, hc']⟩
  choose c hce hxc using hc
  have hd : ∀ k, ∃ d, y k = d * x := fun k => by
    have : y k ∈ L := Ideal.subset_span ⟨k, rfl⟩
    rw [hx] at this
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨d, hd.symm⟩
  choose d hdx using hd
  set u : ι → R := fun k => e i * d k with hu
  have hrel : ∀ k l, e l ≠ 0 → u k * c l = if k = l then e i else 0 := by
    intro k l hl
    have hdy : d k * c l * y l = y k * e l := by rw [mul_assoc, ← hxc, ← mul_assoc, ← hdx]
    have hz : (u k * c l - if k = l then e i else 0) * e i =
        (u k * c l - if k = l then e i else 0) := by
      rw [sub_mul, mul_assoc, hce]
      split_ifs <;> simp [(h.idem i).eq]
    have hzy : (u k * c l - if k = l then e i else 0) * y l = 0 := by
      rw [sub_mul, hu]
      dsimp only
      rw [mul_assoc, mul_assoc, ← mul_assoc (d k), hdy]
      split_ifs with hkl
      · subst hkl; simp only [hy2, hy1, sub_self]
      · rw [← hy2 k, mul_assoc, h.coi.ortho hkl, mul_zero, mul_zero, zero_mul, sub_zero]
    exact sub_eq_zero.mp (NoethSerial.mul_eq_zero_of_forall_Dm h hD (hy1 l) (hy0 l hl) hz hzy)
  -- the orthogonal idempotents `gₖ = cₖ uₖ`
  let κ := {k // e k ≠ 0}
  let g : κ → R := fun k => c k.val * u k.val
  have hgg : ∀ k l : κ, g k * g l = if k = l then g k else 0 := by
    intro k l
    change c k.val * u k.val * (c l.val * u l.val) = _
    rw [mul_assoc, ← mul_assoc (u k.val), hrel k.val l.val l.property]
    by_cases hkl : k = l
    · rw [ite_eq_left (congrArg Subtype.val hkl), ite_eq_left hkl, ← mul_assoc, hce]
      rw [hkl]
    · rw [ite_eq_right fun h => hkl (Subtype.ext h), ite_eq_right hkl, zero_mul, mul_zero]
  have hg0 : ∀ k : κ, g k ≠ 0 := by
    intro k hk
    have : u k.val * g k * c k.val = e i := by
      change u k.val * (c k.val * u k.val) * c k.val = e i
      rw [← mul_assoc, hrel k.val k.val k.property, ite_eq_left rfl, mul_assoc, hrel k.val k.val k.property, ite_eq_left rfl,
        (h.idem i).eq]
    rw [hk, mul_zero, zero_mul] at this
    exact hi this.symm
  have hgmem : ∀ k : κ, g k ∈ TwoSidedIdeal.span ({e i} : Set R) := by
    intro k
    change c k.val * (e i * d k.val) ∈ _
    rw [← mul_assoc]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  set G : R := ∑ k, g k with hG
  have hgG : ∀ k, g k * G = g k := by
    intro k
    rw [hG, Finset.mul_sum, Finset.sum_eq_single k (fun l _ hl => by rw [hgg, ite_eq_right hl.symm])
      (by simp), hgg, ite_eq_left rfl]
  have hGg : ∀ k, G * g k = g k := by
    intro k
    rw [hG, Finset.sum_mul, Finset.sum_eq_single k (fun l _ hl => by rw [hgg, ite_eq_right hl])
      (by simp), hgg, ite_eq_left rfl]
  have hGG : G * G = G := by
    conv_lhs => rw [hG]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hgG k
  by_cases hG1 : 1 - G = 0
  · refine TwoSidedIdeal.eq_top _ ?_
    rw [← TwoSidedIdeal.mem_asIdeal, show (1 : R) = G from (sub_eq_zero.mp hG1)]
    exact Submodule.sum_mem _ fun k _ => TwoSidedIdeal.mem_asIdeal.mpr (hgmem k)
  exfalso
  -- `n + 1` orthogonal nonzero idempotents against uniform dimension `n`
  let f : Option κ → R := fun o => o.elim (1 - G) g
  have hidem : ∀ o, IsIdempotentElem (f o) := by
    rintro (_ | k)
    · change (1 - G) * (1 - G) = 1 - G
      rw [sub_mul, one_mul, mul_sub, mul_one, hGG, sub_self, sub_zero]
    · change g k * g k = g k
      rw [hgg, ite_eq_left rfl]
  have horth : ∀ o o', o ≠ o' → f o * f o' = 0 := by
    rintro (_ | k) (_ | l) hne
    · exact absurd rfl hne
    · change (1 - G) * g l = 0
      rw [sub_mul, one_mul, hGg, sub_self]
    · change g k * (1 - G) = 0
      rw [mul_sub, mul_one, hgG, sub_self]
    · change g k * g l = 0
      rw [hgg, ite_eq_right fun h => hne (by rw [h])]
  have hne : ∀ o, f o ≠ 0 := by
    rintro (_ | k)
    · exact hG1
    · exact hg0 k
  have hchain := hasIndepChain_of_orth f hidem horth hne
  have hle := (isUniformSum_setup h).hasIndepChain_le (isEssentialIn_self _) hchain
  rw [Fintype.card_option, Fintype.card_subtype] at hle
  exact absurd hle (Nat.not_succ_le_self _)

end Full

/-! ### Noetherian chain domains -/

section ChainDomain

variable {D : Type u} [Ring D] [IsDomain D]

/-- **A two-sided chain domain with a generator is bounded**: `pᵏ D ⊆ D a` when `a = u pᵏ`. -/
theorem bdd_of_gen {p : D} (hp : UniserialNoeth.Gen p) (a : D) (ha : a ≠ 0) :
    ∃ t : D, t ≠ 0 ∧ ∀ r : D, ∃ c : D, t * r = c * a := by
  obtain ⟨k, u, v, hu, hv, hau, hav⟩ := hp a ha
  refine ⟨p ^ k, fun h0 => ha (by rw [hav, h0, zero_mul]), fun r => ?_⟩
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  by_cases h0 : p ^ k * r = 0
  · exact ⟨0, by rw [h0, zero_mul]⟩
  by_cases hpu : IsUnit p
  · have ha' : IsUnit a := by rw [hau]; exact hu.mul (hpu.pow k)
    obtain ⟨b, hb⟩ := ha'.exists_left_inv
    exact ⟨p ^ k * r * b, by rw [mul_assoc (p ^ k * r), hb, mul_one]⟩
  obtain ⟨m, u', v', hu', hv', h1, h2⟩ := hp _ h0
  have hkm : k ≤ m := by
    by_contra hlt
    push Not at hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpm : p ^ m ≠ 0 := fun h => h0 (by rw [h2, h, zero_mul])
    have : v' = p ^ (j + 1) * r := by
      apply mul_left_cancel₀ hpm
      rw [← h2, ← mul_assoc, ← pow_add, show m + (j + 1) = m + j + 1 by omega]
    obtain ⟨z, hz⟩ := (hv'.exists_right_inv)
    rw [this, pow_succ', mul_assoc, mul_assoc] at hz
    exact hpu ⟨⟨p, _, hz, DartLean.BeauregardPRI.mul_eq_one_comm' hz⟩, rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  refine ⟨u' * p ^ j * w, ?_⟩
  rw [hau, mul_assoc (u' * p ^ j), ← mul_assoc w, hw, one_mul, mul_assoc, ← pow_add, add_comm, h1]

/-- **A two-sided chain domain that is Noetherian on one side is left FPF**: it has a generator
`p` (Puninski 7.16), so it is bounded (`bdd_of_gen`) and `ChainDomainFPF` applies. -/
theorem P_79_left_of_chain (hl : P_76.left D) (hr : P_76.right D)
    (hN : P_64.left D ∨ P_64.right D) : P_79.left D := by
  obtain ⟨p, hp⟩ := UniserialNoeth.exists_gen_of_or hl hr hN
  have hL := UniserialNoeth.lc_of_P76 hl
  have hR := UniserialNoeth.rc_of_lc_op (UniserialNoeth.lc_of_P76 hr)
  refine ChainDomainFPF.P_79_left (fun a b => ?_) (fun a b => ?_) (bdd_of_gen hp)
  · rcases hL a b with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, hc.symm⟩
    · exact Or.inr ⟨c, hc.symm⟩
  · rcases hR a b with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, hc.symm⟩
    · exact Or.inr ⟨c, hc.symm⟩

/-- **A two-sided chain domain that is Noetherian on one side is FPF on both sides.** -/
theorem fpf_of_chain (hl : P_76.left D) (hr : P_76.right D)
    (hN : P_64.left D ∨ P_64.right D) : P_79.left D ∧ P_79.right D := by
  refine ⟨P_79_left_of_chain hl hr hN, P_79_left_of_chain (D := Dᵐᵒᵖ) hr
    (P_76.well_defined (RingEquiv.opOp D) hl) ?_⟩
  rcases hN with hN | hN
  · exact Or.inr (P_64.well_defined (RingEquiv.opOp D) hN)
  · exact Or.inl hN

end ChainDomain

/-! ### Prime factors of a right serial left PIR -/

section SerialPrime

variable {R : Type u} [Ring R]

/-- `R e` uniserial makes the corner `eRe` a left chain ring. -/
theorem lc_corner {e : R} (he : IsIdempotentElem e) (hcu : NoethSerial.CU e) :
    UniserialNoeth.LC he.Corner := by
  have key : ∀ x y : he.Corner, ∀ r : R, x.val = r * y.val → ∃ a, x = a * y := by
    intro x y r hr
    refine ⟨Corner.proj he r, Subtype.ext ?_⟩
    change x.val = e * r * e * y.val
    rw [mul_assoc (e * r), Corner.mul_val he y, mul_assoc, ← hr, Corner.mul_val he x]
  intro x y
  rcases hcu x.val y.val (Corner.val_mul he x) (Corner.val_mul he y) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl (key x y r hr)
  · exact Or.inr (key y x r hr)

variable {ι : Type*} [Fintype ι] {e : ι → R}

/-- A corner at a `Dm` row of a `Setup` has no zero divisors. -/
theorem noZeroDivisors_corner (h : NoethSerial.Setup e) {i : ι} (hDi : NoethSerial.Dm e i) :
    NoZeroDivisors (h.idem i).Corner :=
  ⟨fun {x y} hxy => by
    by_contra hne
    push Not at hne
    exact NoethSerial.mul_ne_zero_of_Dm h hDi (Corner.mul_val _ x) (Corner.val_mul _ x)
      (fun h0 => hne.1 (Subtype.ext h0)) (Corner.mul_val _ y)
      (fun h0 => hne.2 (Subtype.ext h0)) (congrArg Subtype.val hxy)⟩

/-- **A prime left PIR that is right serial and not Artinian on both sides is FPF on both
sides.** -/
theorem fpf_of_prime_of_serial [IsPrincipalIdealRing R] (hprime : P_9 R) (h77 : P_77.right R)
    (hnA : ¬ (IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ)) : P_79.left R ∧ P_79.right R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fpf_of_subsingleton
  have h11 : P_11 R := fun a ha => (hprime a a ha).elim id id
  have h11op : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp h11
  have hN : IsNoetherianRing R := inferInstance
  have h64 : P_64.right Rᵐᵒᵖ := P_64.well_defined (RingEquiv.opOp R) hN
  obtain ⟨h77', h64'⟩ := SerialSemiprimeNoeth.P_77_right_and_P_64_left (R := Rᵐᵒᵖ) h11op h77 h64
  have h77l : P_77.left R := P_77.well_defined (RingEquiv.opOp R).symm h77'
  have hNop : IsNoetherianRing Rᵐᵒᵖ := h64'
  obtain ⟨ι, _, e, hS⟩ := NoethSerial.exists_setup hN hNop h77l h77
  have hind : ∀ g : R, IsIdempotentElem g → (∀ x, g * x = x * g) → g = 0 ∨ g = 1 := by
    intro g hg hc
    rcases hprime g (1 - g) fun r => by
        rw [hc r, mul_assoc, mul_sub, mul_one, hg.eq, sub_self, mul_zero] with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h0).symm
  have hD := NoethSerial.forall_Dm hS hind hnA
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra! hall
    have := hS.coi.complete
    simp only [hall, Finset.sum_const_zero] at this
    exact zero_ne_one this
  have hfull := span_eq_top hS hD hprime hi
  have he := hS.idem i
  have : NoZeroDivisors he.Corner := noZeroDivisors_corner hS (hD i hi)
  have : Nontrivial he.Corner := ⟨⟨1, 0, fun h0 => hi (congrArg Subtype.val h0)⟩⟩
  have : IsDomain he.Corner := NoZeroDivisors.to_isDomain _
  have hl : P_76.left he.Corner := SerialSemiprimeNoeth.p76_of_lc (lc_corner he (hS.cu i))
  have hr : P_76.right he.Corner := SerialSemiprimeNoeth.p76_of_lc
    (SerialSemiprimeNoeth.lc_op_of_rc (SerialSemiprimeNoeth.rc_corner he (hS.ru i)))
  have hNc : P_64.left he.Corner := Corner.isNoetherianRing he
  have h79 : P_79.left R := Corner.fpf_of_corner he hfull (fpf_of_chain hl hr (Or.inl hNc)).1
  exact ⟨h79, T_101221 ⟨T_75 (Or.inr h77), h11, h79⟩⟩

/-- **A factor of a right serial left PIR is FPF on both sides.** -/
theorem fpf_factor_serial [IsPrincipalIdealRing R] (h77 : P_77.right R)
    (h : P_9 R ∨ (IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ)) : P_79.left R ∧ P_79.right R := by
  by_cases hA : IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ
  · have h66 : P_66.right Rᵐᵒᵖ :=
      P_66.well_defined (RingEquiv.opOp R) (inferInstance : IsPrincipalIdealRing R)
    have h63 : P_63.right Rᵐᵒᵖ := P_63.well_defined (RingEquiv.opOp R) hA.1
    exact fpf_of_P_19 ((SymmetricRingProperty.symmetric_iff' R P_19).mpr
      (T_100200_forward (R := Rᵐᵒᵖ) ⟨h66, h77, h63⟩))
  · exact fpf_of_prime_of_serial (h.resolve_right hA) h77 hA

/-- **A left PIR that is right serial is FPF on both sides.** -/
theorem fpf_of_P_77_right (h66 : P_66.left R) (h77 : P_77.right R) :
    P_79.left R ∧ P_79.right R := by
  have : IsPrincipalIdealRing R := h66
  have h67r : P_67.right R := T_100568_right ⟨h77, (inferInstance : IsBezout R)⟩
  have h87 : P_87.right R := (LeftPIRCS.concl (isCSRing_of_P_110 (R := Rᵐᵒᵖ) (T_101216 ⟨h66, h67r⟩))).1
  exact fpf_of_decomposition h66 h87 P_77 MP_100001_P_77 h77
    fun B _ _ hQ h => fpf_factor_serial hQ h

end SerialPrime

end LeftPIRFPF

end DartLean
