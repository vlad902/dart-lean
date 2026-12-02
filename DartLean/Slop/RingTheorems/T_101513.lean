module

public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Localization.OpNonZeroDivisors

@[expose] public section

universe u

namespace DartLean

/-! # `T_101513` — fully prime ∧ one-sided Noetherian ∧ left max ⟹ subdirectly irreducible

**Statement.**  *"ring is fully prime AND ring is Noetherian on the left or right AND ring is max
ring on the left ===> ring is subdirectly irreducible"* (`T_101513/LOG.yaml`, `symmetric: false`,
so the engine also applies the mirror with right max).  This single rule covers both
"fully prime, left Noetherian, left max" and "fully prime, right Noetherian, left max".

**Proof** (no published source is known).  Let `R` be nontrivial, fully prime, left or right
Noetherian, and suppose it has no least nonzero two-sided ideal.

1. *Nonzero ideals meet.*  `0` is a proper ideal, hence prime, so `I J ⊆ I ∩ J` forces
   `I ∩ J ≠ 0` for nonzero `I, J`.
2. *Regular elements modulo smaller ideals.*  If `0 ≠ C < B` are ideals, `R/C` is prime (fully
   prime) and left or right Noetherian, and `B/C` is a nonzero ideal of it, hence essential as a
   one-sided ideal; Goldie's theorem gives `a ∈ B` regular modulo `C`, in particular
   `r a ∈ C ⟹ r ∈ C`.
3. *A module without maximal submodules.*  Take a nonzero proper ideal `K`, an injective module `E`
   containing `R/K`, and the submodule `T ⊆ E` of elements killed by some nonzero ideal (closed
   under sums by 1).  `T ≠ 0` as it contains `1 + K`.  For a nonzero ideal `I` and `e ∈ T`
   (killed by `K' ≠ 0`) put `B = I ∩ K'` and pick (no least ideal) `0 ≠ C < B`, and `a ∈ B` as in
   2.  The map `R/C → E`, `r + C ↦ r e`, is defined on the image of the injective right
   multiplication `r + C ↦ r a + C`, so injectivity of `E` gives `f ∈ E` with `C f = 0` (so
   `f ∈ T`) and `a f = e`.  Hence every `e ∈ T` lies in `I T` (even `e = a f`).
4. *No maximal submodule.*  If `N ⊂ T` were maximal, pick `m ∈ T ∖ N` killed by `J₀ ≠ 0`; write
   `m = a f` with `a ∈ J₀`, `f ∈ T = N + R m`, `f = n + r m`.  Then
   `m = a n + (a r) m = a n ∈ N`, a contradiction.  So `R` is not left max.

`not_maxRing` uses only "nonzero ideals meet", "no least nonzero ideal" and the conclusion of
step 2, so it applies to any ring with those three properties.  `Nontrivial`
is needed: the
zero ring satisfies all three hypotheses but is not subdirectly irreducible.
-/

namespace FullyPrimeMax

variable {R : Type u} [Ring R]

theorem exists_ne_zero_of_ne_bot {S : Type*} [Ring S] {I : TwoSidedIdeal S} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 := by
  by_contra! h
  exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot S).mpr (h x hx))

/-- **Goldie's theorem for a nonzero ideal of a prime ring, either side Noetherian.**  A nonzero
two-sided ideal of a prime ring that is left or right Noetherian contains a regular element. -/
theorem exists_mem_nonZeroDivisors {S : Type*} [Ring S] (hp : P_9 S)
    (hN : IsNoetherianRing S ∨ IsNoetherianRing Sᵐᵒᵖ) {A : TwoSidedIdeal S} (hA : A ≠ ⊥) :
    ∃ a ∈ A, a ∈ nonZeroDivisors S := by
  have left : ∀ {S : Type _} [Ring S], P_9 S → IsNoetherianRing S →
      ∀ {A : TwoSidedIdeal S}, A ≠ ⊥ → ∃ a ∈ A, a ∈ nonZeroDivisors S := by
    intro S _ hp hN A hA
    have hA' : A.asIdeal ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_ne_bot hA
      intro h
      have : x ∈ A.asIdeal := TwoSidedIdeal.mem_asIdeal.mpr hx
      rw [h, Submodule.mem_bot] at this
      exact hx0 this
    obtain ⟨a, ha, hreg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
      (Goldie.semiprime_of_prime hp) hN
      (Goldie.isEssential_of_prime hp (fun a ha r => by
        rw [TwoSidedIdeal.mem_asIdeal] at ha ⊢
        exact A.mul_mem_right a r ha) hA')
    exact ⟨a, TwoSidedIdeal.mem_asIdeal.mp ha, hreg⟩
  rcases hN with hN | hN
  · exact left hp hN hA
  · have hAop : A.op ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_ne_bot hA
      intro h
      have : MulOpposite.op x ∈ A.op := TwoSidedIdeal.mem_op_iff.mpr hx
      rw [h, TwoSidedIdeal.mem_bot] at this
      exact hx0 (MulOpposite.op_eq_zero_iff x |>.mp this)
    obtain ⟨a, ha, hreg⟩ := left (P_9.symmetric hp) hN hAop
    exact ⟨a.unop, TwoSidedIdeal.mem_op_iff.mp ha, unop_mem_nonZeroDivisors hreg⟩

/-- **A ring whose nonzero ideals meet pairwise, with no least nonzero ideal, and with "regular
elements modulo every smaller nonzero ideal", is not a left max ring.** -/
theorem not_maxRing [Nontrivial R]
    (hint : ∀ I J : TwoSidedIdeal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥)
    (hnl : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ ¬ I ≤ J)
    (hreg : ∀ C B : TwoSidedIdeal R, C ≠ ⊥ → C < B → ∃ a ∈ B, ∀ r : R, r * a ∈ C → r ∈ C) :
    ¬ P_148.left R := by
  intro hmax
  have htop : (⊤ : TwoSidedIdeal R) ≠ ⊥ := by
    intro h
    have : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero ((TwoSidedIdeal.mem_bot R).mp this)
  obtain ⟨K, hK0, hKtop⟩ := hnl ⊤ htop
  obtain ⟨E, _, _, ι, hι, hE⟩ := exists_injective_embedding (R := R) (R ⧸ K.asIdeal)
  let T : Submodule R E :=
    { carrier := {e | ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ ∀ j ∈ J, j • e = 0}
      add_mem' := by
        rintro x y ⟨J₁, hJ₁, h₁⟩ ⟨J₂, hJ₂, h₂⟩
        exact ⟨J₁ ⊓ J₂, hint _ _ hJ₁ hJ₂, fun j hj => by
          rw [smul_add, h₁ j ((TwoSidedIdeal.mem_inf _).mp hj).1,
            h₂ j ((TwoSidedIdeal.mem_inf _).mp hj).2, add_zero]⟩
      zero_mem' := ⟨⊤, htop, fun _ _ => smul_zero _⟩
      smul_mem' := by
        rintro r x ⟨J, hJ, h⟩
        exact ⟨J, hJ, fun j hj => by rw [smul_smul]; exact h _ (J.mul_mem_right j r hj)⟩ }
  -- Step 3: every element of `T` is `a • f` with `a` in any prescribed nonzero ideal.
  have key : ∀ I : TwoSidedIdeal R, I ≠ ⊥ → ∀ e ∈ T, ∃ a ∈ I, ∃ f ∈ T, a • f = e := by
    rintro I hI e ⟨K', hK'0, hK'⟩
    have hB := hint I K' hI hK'0
    obtain ⟨C', hC'0, hBC'⟩ := hnl _ hB
    have hC0 := hint _ _ hB hC'0
    have hCB : I ⊓ K' ⊓ C' < I ⊓ K' :=
      lt_of_le_of_ne inf_le_left fun h => hBC' (h ▸ inf_le_right)
    obtain ⟨a, haB, ha⟩ := hreg _ _ hC0 hCB
    set C := I ⊓ K' ⊓ C' with hCdef
    let L : Submodule R R := C.asIdeal
    have hφ : L ≤ L.comap (LinearMap.mulRight R a) := fun c hc => by
      simp only [Submodule.mem_comap, LinearMap.mulRight_apply, L,
        TwoSidedIdeal.mem_asIdeal] at hc ⊢
      exact C.mul_mem_right c a hc
    let φ : (R ⧸ L) →ₗ[R] (R ⧸ L) := L.mapQ L (LinearMap.mulRight R a) hφ
    have hφinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨r, rfl⟩ := L.mkQ_surjective x
      simp only [φ, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.mulRight_apply,
        Submodule.Quotient.mk_eq_zero, L, TwoSidedIdeal.mem_asIdeal] at hx ⊢
      exact ha r hx
    have hg : L ≤ LinearMap.ker (LinearMap.toSpanSingleton R E e) := fun c hc => by
      simp only [L, TwoSidedIdeal.mem_asIdeal] at hc
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hK' c ((TwoSidedIdeal.mem_inf _).mp ((TwoSidedIdeal.mem_inf _).mp hc).1).2
    let g : (R ⧸ L) →ₗ[R] E := L.liftQ (LinearMap.toSpanSingleton R E e) hg
    obtain ⟨h, hh⟩ := hE.out φ hφinj g
    refine ⟨a, ((TwoSidedIdeal.mem_inf _).mp haB).1, h (L.mkQ 1), ⟨C, hC0, fun c hc => ?_⟩, ?_⟩
    · rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (TwoSidedIdeal.mem_asIdeal.mpr hc), map_zero]
    · have : a • L.mkQ 1 = φ (L.mkQ 1) := by
        rw [Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul,
          LinearMap.mulRight_apply, smul_eq_mul, mul_one, one_mul]
      rw [← map_smul, this, hh, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.toSpanSingleton_apply, one_smul]
  -- `T` is nonzero.
  set x₀ : E := ι (Submodule.Quotient.mk 1) with hx₀
  have hx₀T : x₀ ∈ T := ⟨K, hK0, fun k hk => by
    rw [hx₀, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).mpr (TwoSidedIdeal.mem_asIdeal.mpr hk), map_zero]⟩
  have hx₀0 : x₀ ≠ 0 := by
    intro h0
    rw [hx₀, ← map_zero ι] at h0
    have h1 := (Submodule.Quotient.mk_eq_zero _).mp (hι h0)
    rw [TwoSidedIdeal.mem_asIdeal] at h1
    exact hKtop ((TwoSidedIdeal.one_mem_iff K).mp h1 ▸ le_rfl)
  have hnt : Nontrivial T := ⟨⟨⟨x₀, hx₀T⟩, 0, fun h => hx₀0 (congrArg Subtype.val h)⟩⟩
  -- Step 4: `T` has no maximal submodule.
  obtain ⟨N, hN⟩ := hmax T hnt
  obtain ⟨m, hmN⟩ : ∃ m : T, m ∉ N := by
    by_contra! h
    exact hN.1 (eq_top_iff.mpr fun m _ => h m)
  have hsup : N ⊔ Submodule.span R {m} = ⊤ := hN.2 _ <| lt_of_le_of_ne le_sup_left fun h => hmN <| by
    rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)
  obtain ⟨J₀, hJ₀, hkill⟩ := m.property
  obtain ⟨a, haJ, f, hfT, haf⟩ := key J₀ hJ₀ m m.property
  have hf : (⟨f, hfT⟩ : T) ∈ N ⊔ Submodule.span R {m} := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hm : m = a • y := by
    apply Subtype.ext
    have h1 : (a • ((y : E) + (r • (m : E)))) = (m : E) := by
      have := congrArg Subtype.val hyz
      simp only [Submodule.coe_add, Submodule.coe_smul] at this
      rw [this, haf]
    rw [smul_add, smul_smul, hkill _ (J₀.mul_mem_right a r haJ), add_zero] at h1
    rw [← h1]
    rfl
  exact hmN (hm ▸ N.smul_mem a hy)

/-- Fully prime ⟹ any two nonzero ideals meet. -/
theorem inf_ne_bot (h17 : P_17 R) [Nontrivial R] {I J : TwoSidedIdeal R} (hI : I ≠ ⊥)
    (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  have hbot : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
    intro h
    have : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero ((TwoSidedIdeal.mem_bot R).mp this)
  have hp := (prime_quotient_iff _).mp (h17 ⊥ hbot)
  obtain ⟨a, ha, ha0⟩ := exists_ne_zero_of_ne_bot hI
  obtain ⟨b, hb, hb0⟩ := exists_ne_zero_of_ne_bot hJ
  intro h
  rcases hp a b (fun r => by
    rw [← h]
    exact (TwoSidedIdeal.mem_inf _).mpr ⟨I.mul_mem_right _ _ (I.mul_mem_right _ _ ha),
      J.mul_mem_left _ _ hb⟩) with h' | h'
  · exact ha0 ((TwoSidedIdeal.mem_bot R).mp h')
  · exact hb0 ((TwoSidedIdeal.mem_bot R).mp h')

/-- Fully prime and left or right Noetherian ⟹ regular elements modulo smaller nonzero ideals. -/
theorem exists_regular_mod (h17 : P_17 R) (hN : IsNoetherianRing R ∨ IsNoetherianRing Rᵐᵒᵖ)
    {C B : TwoSidedIdeal R} (hCB : C < B) : ∃ a ∈ B, ∀ r : R, r * a ∈ C → r ∈ C := by
  have hCtop : C ≠ ⊤ := ne_top_of_lt hCB
  let Q := R ⧸ C.asIdeal
  let π : R →+* Q := Ideal.Quotient.mk C.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hp : P_9 Q := h17 C hCtop
  have hNQ : IsNoetherianRing Q ∨ IsNoetherianRing Qᵐᵒᵖ := by
    rcases hN with hN | hN
    · exact Or.inl (isNoetherianRing_of_surjective R Q π hπ)
    · refine Or.inr (isNoetherianRing_of_surjective Rᵐᵒᵖ Qᵐᵒᵖ (RingHom.op π) fun q => ?_)
      obtain ⟨r, hr⟩ := hπ q.unop
      exact ⟨MulOpposite.op r, by simp [hr]⟩
  let A : TwoSidedIdeal Q := TwoSidedIdeal.mk' (π '' B)
    ⟨0, B.zero_mem, map_zero π⟩
    (by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, B.add_mem hx hy, map_add π x y⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, B.neg_mem hx, map_neg π x⟩)
    (by
      rintro q _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hπ q
      exact ⟨x * y, B.mul_mem_left x y hy, map_mul π x y⟩)
    (by
      rintro _ q ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hπ q
      exact ⟨x * y, B.mul_mem_right x y hx, map_mul π x y⟩)
  have hA : A ≠ ⊥ := by
    obtain ⟨x, hxB, hxC⟩ := IsConcreteLE.exists_of_lt hCB
    intro h
    have : π x ∈ A := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨x, hxB, rfl⟩
    rw [h, TwoSidedIdeal.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_asIdeal] at this
    exact hxC this
  obtain ⟨q, hqA, hq⟩ := exists_mem_nonZeroDivisors hp hNQ hA
  obtain ⟨a, haB, hqa⟩ : ∃ a ∈ B, π a = q := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hqA
  refine ⟨a, haB, fun r hr => ?_⟩
  have h0 : π r * q = 0 := by
    rw [← hqa, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    exact hr
  have h1 : π r = 0 := (mem_nonZeroDivisors_iff.mp hq).2 _ h0
  rwa [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at h1

end FullyPrimeMax

open FullyPrimeMax in
/-- **Fully prime ∧ (left or right Noetherian) ∧ left max ⟹ subdirectly irreducible.** -/
@[dart_ring_theorem]
theorem T_101513 {R : Type u} [Ring R] [Nontrivial R] :
    P_17 R ∧ (P_64.left R ∨ P_64.right R) ∧ P_148.left R → P_178 R := by
  rintro ⟨h17, hN, hmax⟩
  by_contra hsi
  refine not_maxRing (fun I J hI hJ => inf_ne_bot h17 hI hJ) (fun I hI => ?_)
    (fun C B _ hCB => exists_regular_mod h17 hN hCB) hmax
  by_contra! h
  exact hsi ⟨I, hI, h⟩

end DartLean
