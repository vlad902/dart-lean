module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.Socle.LoewySeries
public import DartLean.Slop.RingTheorems.T_101043


@[expose] public section

universe u

namespace DartLean

/-! # `T_101044` — left semi-Artinian ∧ stable range 1 ⟹ left co-Hopfian

**Proof.**  No published source is known; the
argument is this project's own.  It is "left semi-Artinian ∧ every factor ring Dedekind finite ⟹
left co-Hopfian", with the descent hypothesis supplied by stable range 1, which passes to factor
rings (`T101043.isStableRange1_of_surjective`) and implies Dedekind finiteness.

Let `x` be left regular (`y x = 0 ⟹ y = 0`, the hypothesis of `P_83.left`).  If `Rx = R` then
`y x = 1` for some `y` and Dedekind finiteness makes `x` a unit.  Otherwise run the Zorn-style
Loewy induction `semiArtinian_induction` over two-sided ideals on the predicate

`C I : (r x ∈ I ⟹ r ∈ I) ∧ I + Rx ≠ R`,

which holds at `⊥` and passes to unions of chains; at `⊤` it is false, the desired contradiction.
For the step out of a proper two-sided `I` with `C I`, put `A = R ⧸ I` (left semi-Artinian,
`p177_quotient`) and `K` = the preimage of `soc(_A A)` (two-sided, `K ⊋ I` since the socle of
`A ≠ 0` is nonzero).  In `A`, `x̄` is left regular by the first half of `C I`.
* `r x ∈ K ⟹ r ∈ K`: right multiplication by `x̄` embeds `A r̄` into `soc(_A A)`, so `A r̄` is
  semisimple and lies in the socle.
* `K + Rx ≠ R`: otherwise `soc + A x̄ = A`.  Take `L ⊆ soc` with `A x̄ ∩ L = 0` and
  `soc ⊆ A x̄ + L` (`FPFSocle.exists_compl_in_socle`) and write `1 = ȳ x̄ + t`, `t ∈ L`.  Then
  `x̄ t = x̄ - x̄ ȳ x̄ ∈ A x̄ ∩ L = 0`, so `(x̄ ȳ - 1) x̄ = 0`, hence `x̄ ȳ = 1`; Dedekind finiteness
  of `A` gives `ȳ x̄ = 1`, i.e. `I + Rx = R`, contradicting `C I`.

The rule is sharp in the sense that the Dedekind-finite form (`P_41` instead of `P_27`) is false
(R_101459, R_101461): Dedekind finiteness of `R` alone does not descend to the factor rings.
The mirror (`P_177.right ∧ P_27 ⟹ P_83.right`) is `T_101044_right`.  The mixed-side form
(`P_177.right ∧ P_27 ⟹ P_83.left`) is `T_101046`. -/

namespace T101044

variable {R : Type u} [Ring R]

/-- An element of a ring whose right multiple by a left regular element lies in the socle lies in
the socle. -/
theorem mem_socle_of_mul_mem {A : Type u} [Ring A] {x : A} (hx : ∀ y : A, y * x = 0 → y = 0)
    {t : A} (ht : t * x ∈ Ring.socle A) : t ∈ Ring.socle A := by
  set g : A →ₗ[A] A := LinearMap.toSpanSingleton A A x with hg
  have hgx : ∀ a : A, g a = a * x := fun a => by simp [hg]
  have hgmem : ∀ c : Submodule.span A {t}, g c ∈ Ring.socle A := by
    intro c
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp c.property
    rw [hgx, ← ha, smul_eq_mul, mul_assoc]
    exact (Ring.socle A).smul_mem a ht
  set h : Submodule.span A {t} →ₗ[A] Ring.socle A :=
    LinearMap.codRestrict _ (g.domRestrict _) hgmem
  have hinj : Function.Injective h := by
    intro c d hcd
    have : g c = g d := congrArg Subtype.val hcd
    rw [hgx, hgx] at this
    exact Subtype.ext (sub_eq_zero.mp (hx _ (by rw [sub_mul, this, sub_self])))
  have : IsSemisimpleModule A (Submodule.span A {t}) := .of_injective h hinj
  exact (TauCeti.le_socle_iff_isSemisimpleModule.mpr this) (Submodule.mem_span_singleton_self t)

/-- **Left semi-Artinian ∧ stable range 1 ⟹ left co-Hopfian.** -/
theorem P_83_left (hsa : P_177.left R) (hsr : P_27 R) : P_83.left R := by
  intro x hx
  have hdf : IsDedekindFiniteMonoid R := isDedekindFiniteMonoid_of_isStableRange1 hsr
  by_contra hnu
  have hRx : (⊥ : Ideal R) ⊔ Ideal.span {x} ≠ ⊤ := by
    rw [bot_sup_eq]
    intro htop
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp htop)
    exact hnu ⟨⟨x, y, mul_eq_one_symm hy, hy⟩, rfl⟩
  set C : Ideal R → Prop := fun I => (∀ r : R, r * x ∈ I → r ∈ I) ∧ I ⊔ Ideal.span {x} ≠ ⊤
    with hC
  have key : C ⊤ := by
    refine semiArtinian_induction C ⟨fun r hr => ?_, hRx⟩ ?_ ?_
    · exact (hx r (Ideal.mem_bot.mp hr)).symm ▸ Ideal.zero_mem _
    · intro c hne hdir hc
      refine ⟨fun r hr => ?_, fun htop => ?_⟩
      · obtain ⟨J, hJc, hrJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hr
        exact Submodule.mem_sSup_of_mem hJc ((hc J hJc).2.1 r hrJ)
      · obtain ⟨s, hs, z, hz, hsz⟩ :=
          Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
        obtain ⟨J, hJc, hsJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hs
        exact (hc J hJc).2.2 ((Ideal.eq_top_iff_one _).mpr
          (hsz ▸ Submodule.add_mem_sup hsJ hz))
    · intro I hI2 hCI hItop
      have _ : I.IsTwoSided := hI2
      obtain ⟨hIx, hIsup⟩ := hCI
      set A := R ⧸ I
      set f : R →+* A := Ideal.Quotient.mk I with hf
      have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
      have _ : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsaA : P_177.left A := p177_quotient I hsa
      have hdfA : IsDedekindFiniteMonoid A := isDedekindFiniteMonoid_of_isStableRange1
        (T101043.isStableRange1_of_surjective hsr f hsurj)
      have hfz : ∀ r : R, f r = 0 ↔ r ∈ I := fun r => Ideal.Quotient.eq_zero_iff_mem
      -- `x̄` is left regular in `A`
      have hxA : ∀ a : A, a * f x = 0 → a = 0 := by
        intro a ha
        obtain ⟨a', rfl⟩ := hsurj a
        rw [← map_mul, hfz] at ha
        exact (hfz a').mpr (hIx a' ha)
      set S := Ring.socle A
      refine ⟨Ideal.comap f S, ?_, inferInstance, ?_, ?_⟩
      · refine lt_of_le_of_ne (fun z hz => ?_) fun hcon => socle_ne_bot_of_semiArtinian hsaA ?_
        · rw [Ideal.mem_comap, (hfz z).mpr hz]
          exact S.zero_mem
        · change S = ⊥
          rw [← Ideal.map_comap_of_surjective f hsurj S, ← hcon, hf, Ideal.map_quotient_self]
      · intro r hr
        rw [Ideal.mem_comap, map_mul] at hr
        exact mem_socle_of_mul_mem hxA hr
      · intro htop
        -- `1 = k + a x` with `f k ∈ soc`
        obtain ⟨k, hk, z, hz, hkz⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
        obtain ⟨L, hLS, hxL, hSL⟩ := FPFSocle.exists_compl_in_socle (Ideal.span {f x})
        obtain ⟨e, he, t, ht, het⟩ := Submodule.mem_sup.mp (hSL (show f k ∈ S from hk))
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp he
        -- `1 = (b + f a) x̄ + t`
        have h1 : (b + f a) * f x + t = 1 := by
          have := congrArg f hkz
          rw [map_add, map_one, map_mul, ← het] at this
          rw [← this]; noncomm_ring
        have hxt : f x * t = 0 := by
          have hmemL : f x * t ∈ L := L.smul_mem (f x) ht
          have hmemX : f x * t ∈ Ideal.span {f x} := by
            have ht' : t = 1 - (b + f a) * f x := by rw [← h1]; abel
            rw [show f x * t = (1 - f x * (b + f a)) * f x by rw [ht']; noncomm_ring]
            exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
          have : f x * t ∈ Ideal.span {f x} ⊓ L := ⟨hmemX, hmemL⟩
          rwa [hxL, Submodule.mem_bot] at this
        have hright : f x * (b + f a) = 1 := by
          have h2 : (f x * (b + f a) - 1) * f x = 0 := by
            have : f x = f x * ((b + f a) * f x + t) := by rw [h1, mul_one]
            calc (f x * (b + f a) - 1) * f x
                = f x * ((b + f a) * f x + t) - f x - f x * t := by noncomm_ring
              _ = 0 := by rw [← this, hxt]; noncomm_ring
          exact sub_eq_zero.mp (hxA _ h2)
        have hleft : (b + f a) * f x = 1 := mul_eq_one_symm hright
        obtain ⟨c, hc⟩ := hsurj (b + f a)
        apply hIsup
        rw [Ideal.eq_top_iff_one]
        have hmem : 1 - c * x ∈ I := by
          rw [← hfz, map_sub, map_one, map_mul, hc, hleft, sub_self]
        have : (1 : R) = (1 - c * x) + c * x := by abel
        rw [this]
        exact Submodule.add_mem_sup hmem (Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩)
  exact key.2 (top_sup_eq _)

end T101044

/-- **T_101044**: *left semi-Artinian ∧ stable range 1 ⟹ left co-Hopfian.* -/
@[dart_ring_theorem]
theorem T_101044 {R : Type u} [Ring R] : P_177.left R ∧ P_27 R → P_83.left R :=
  fun ⟨hsa, hsr⟩ => T101044.P_83_left hsa hsr

/-- The mirror of `T_101044`: right semi-Artinian ∧ stable range 1 ⟹ right co-Hopfian. -/
theorem T_101044_right {R : Type u} [Ring R] : P_177.right R ∧ P_27 R → P_83.right R :=
  fun ⟨hsa, hsr⟩ => T101044.P_83_left (R := Rᵐᵒᵖ) hsa
    ((SymmetricRingProperty.symmetric_iff R P_27).mp hsr)

end DartLean
