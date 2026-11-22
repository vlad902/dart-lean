module

public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.RingTheorems.T_100839
import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.PI.PIArmendarizReducedHelpers
public import DartLean.Slop.Excellence.NotJ2Constructions

@[expose] public section

universe u

namespace DartLean

/-! # `T_101066` — J-2 ∧ simple-injective ⟹ finitely generated socle

`P_134` (J-2) is commutative-only, so the sides collapse.

**Citation.** None.  `P_134` carries no
Noetherian clause (DaRT's definition taken literally); under the classical Noetherian reading the
rule would be immediate.

**Proof.**  Let `R` be commutative, J-2 and simple-injective, and suppose the socle is not finitely
generated.

1. *Isolating elements* (`SISocleAnnihilator.exists_dual_family_proj`).  The socle is a direct
   sum of infinitely many simple ideals `W₀, W₁, …`; the projection onto `Wᵢ` has simple image, so
   simple-injectivity makes it multiplication by some `cᵢ`.  With `0 ≠ xᵢ ∈ Wᵢ`: `xᵢ cᵢ = xᵢ` and
   `xⱼ cᵢ = 0` for `j ≠ i`.  Take a maximal ideal `mᵢ ⊇ ann xᵢ`: then `1 - cᵢ ∈ mᵢ`, so
   `cᵢ ∉ mᵢ`, while `cᵢ ∈ ann xⱼ ⊆ mⱼ` for `j ≠ i`.
2. *No infinite isolated family in a J-2 ring* (`not_isJ2_of_isolating`).  Pass to the reduced
   finite-type algebra `A = R ⧸ ⋂ mₙ` (J-2 by `IsJ2.of_finiteType`), with images `δₙ` of the `cₙ`:
   `δₙ ≠ 0` and `δₙ δₖ = 0` for `n ≠ k`.  The `δₙ` lie in the proper ideal
   `{a | a δₖ = 0 for all large k}`, hence in a maximal ideal `Q`, which contains a minimal prime
   `P`; `A_P` is a field.  At most one `δₙ₀` lies outside `P`.  Every basic open `D(f) ∋ P`
   contains some `𝔫ₙ = mₙ A` with `δₙ ∈ P ∖ 𝔫ₙ` (if `δₙ₀ ∉ P`, multiply `f` by some
   `w ∈ 𝔫ₙ₀ ∖ P`, which exists as `𝔫ₙ₀ ⊆ P ⊆ Q` would force `δₙ₀ ∈ Q = 𝔫ₙ₀`).  So the IDEM
   algebra `A[y] ⧸ (P·y²)` is regular at `(P, y)` and singular at each such `(𝔫ₙ, y)`: its
   regular locus is not open (`J2OrthFinite.not_isJ2_of_idem'`), contradicting J-2.

Step 2 generalises `T_100520` (orthogonal idempotents `eₙ` are the case `cₙ = eₙ`).

**Strengthening.**  None found: J-2 cannot be weakened to J-1 (`PROP_000141`), since `∏_ℕ 𝔽₂` is
J-1 (all local rings are fields) and self-injective, hence simple-injective, with socle `⊕_ℕ 𝔽₂`
not finitely generated. -/

namespace J2SimpleInjectiveSocle

open J2OrthFinite NotJ2

variable {R : Type u} [CommRing R]

/-- **A J-2 ring has no infinite isolated family of maximal ideals**: there are no maximal ideals
`mₙ` (`n : ℕ`) and elements `cₙ ∉ mₙ` with `cₙ ∈ mₖ` for all `k ≠ n`. -/
theorem not_isJ2_of_isolating (m : ℕ → Ideal R) (hm : ∀ n, (m n).IsMaximal) (c : ℕ → R)
    (hcm : ∀ n, c n ∉ m n) (hcm' : ∀ n k, k ≠ n → c n ∈ m k) : ¬ IsJ2 R := by
  intro hJ
  set I : Ideal R := ⨅ n, m n
  have hIm : ∀ n, I ≤ m n := fun n => iInf_le _ n
  set A := R ⧸ I
  have hJA : IsJ2 A := hJ.of_finiteType inferInstance
  have hrad : I.IsRadical := by
    intro x ⟨k, hk⟩
    rw [Submodule.mem_iInf] at hk ⊢
    exact fun n => (hm n).isPrime.mem_of_pow_mem k (hk n)
  have : IsReduced A := (Ideal.isRadical_iff_quotient_reduced I).mp hrad
  have hmemI : ∀ r : R, Ideal.Quotient.mk I r = 0 ↔ ∀ n, r ∈ m n := fun r => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_iInf]
  set δ : ℕ → A := fun n => Ideal.Quotient.mk I (c n)
  have hδδ : ∀ {i j}, i ≠ j → δ i * δ j = 0 := fun {i j} hij => by
    simp only [δ, ← map_mul]
    rw [hmemI]
    intro k
    by_cases hki : k = i
    · subst hki
      exact Ideal.mul_mem_left _ _ (hcm' j k hij)
    · exact Ideal.mul_mem_right _ _ (hcm' i k hki)
  have hδ0 : ∀ n, δ n ≠ 0 := fun n h => hcm n ((hmemI _).mp h n)
  -- The proper ideal `J = {x | x δₖ = 0 for all large k}` contains every `δₙ`.
  let J : Ideal A :=
    { carrier := {x | ∃ N : ℕ, ∀ k, N ≤ k → x * δ k = 0}
      zero_mem' := ⟨0, fun _ _ => zero_mul _⟩
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨max N M, fun k hk => by
          rw [add_mul, hN k (le_of_max_le_left hk), hM k (le_of_max_le_right hk), add_zero]⟩
      smul_mem' := by
        rintro r x ⟨N, hN⟩
        exact ⟨N, fun k hk => by rw [smul_eq_mul, mul_assoc, hN k hk, mul_zero]⟩ }
  have hδJ : ∀ n, δ n ∈ J := fun n => ⟨n + 1, fun k hk => hδδ (by omega)⟩
  have hJtop : J ≠ ⊤ := by
    intro h
    obtain ⟨N, hN⟩ : (1 : A) ∈ J := h ▸ Submodule.mem_top
    exact hδ0 N (by simpa using hN N le_rfl)
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal J hJtop
  obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := Q) bot_le
  have hPp : P.IsPrime := hPmin.1.1
  have hmemm : ∀ n (r : R), Ideal.Quotient.mk I r ∈ (m n).map (Ideal.Quotient.mk I) ↔ r ∈ m n :=
    fun n r => Ideal.mem_quotient_iff_mem (hIm n)
  -- Every `f ∉ P` avoids some `mₙ A` with `δₙ ∈ P`.
  have hgood : ∀ f : A, f ∉ P → ∃ n, δ n ∈ P ∧ f ∉ (m n).map (Ideal.Quotient.mk I) := by
    intro f hf
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective f
    by_cases hall : ∀ n, δ n ∈ P
    · have hrI : ¬ ∀ n, r ∈ m n := fun h => hf (by rw [(hmemI r).mpr h]; exact P.zero_mem)
      push Not at hrI
      obtain ⟨n, hn⟩ := hrI
      exact ⟨n, hall n, (hmemm n r).not.mpr hn⟩
    · push Not at hall
      obtain ⟨n₀, hn₀⟩ := hall
      have hδP : ∀ n, n ≠ n₀ → δ n ∈ P := fun n hn =>
        (hPp.mem_or_mem (by rw [hδδ hn]; exact P.zero_mem)).resolve_right hn₀
      -- some `w ∈ m n₀` maps outside `P`
      obtain ⟨w, hwm, hwP⟩ : ∃ w ∈ m n₀, Ideal.Quotient.mk I w ∉ P := by
        by_contra! hcon
        have hle : m n₀ ≤ Q.comap (Ideal.Quotient.mk I) := fun w hw => hPQ (hcon w hw)
        have heq := (hm n₀).eq_of_le (Ideal.comap_isPrime _ Q).ne_top hle
        exact hcm n₀ (heq ▸ (hJQ (hδJ n₀) : δ n₀ ∈ Q))
      have hrw : Ideal.Quotient.mk I (r * w) ∉ P := by
        rw [map_mul]
        exact fun h => (hPp.mem_or_mem h).elim hf hwP
      have hrwI : ¬ ∀ n, r * w ∈ m n := fun h => hrw (by rw [(hmemI _).mpr h]; exact P.zero_mem)
      push Not at hrwI
      obtain ⟨n, hn⟩ := hrwI
      have hnn₀ : n ≠ n₀ := by
        rintro rfl
        exact hn (Ideal.mul_mem_left _ _ hwm)
      exact ⟨n, hδP n hnn₀, (hmemm n r).not.mpr fun h => hn (Ideal.mul_mem_right _ _ h)⟩
  refine not_isJ2_of_idem' P (fun x hx => DartLean.PIArmReduced.exists_mul_eq_zero_of_mem_minimalPrimes hPmin hx) ?_ hJA
  intro f hf
  obtain ⟨n, hδn, hfn⟩ := hgood f hf
  have : (m n).IsPrime := (hm n).isPrime
  refine ⟨(m n).map (Ideal.Quotient.mk I), Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIm n), fun hPle => ?_, hfn⟩
  exact hcm n ((hmemm n (c n)).mp (hPle hδn))

/-- **A commutative J-2 simple-injective ring has finitely generated socle.** -/
theorem fg_socle_of_isJ2 (hJ : IsJ2 R) (h107 : P_107.left R) : (Ring.socle R).FG := by
  by_contra hfg
  obtain ⟨x, c, hx0, hxc, hxc'⟩ := SISocleAnnihilator.exists_dual_family_proj h107 hfg
  -- `ann xₙ` is proper
  set ann : ℕ → Ideal R := fun n => LinearMap.ker (LinearMap.toSpanSingleton R R (x n))
  have hmemann : ∀ n a, a ∈ ann n ↔ a * x n = 0 := fun n a => by
    simp [ann, LinearMap.toSpanSingleton_apply]
  have hne : ∀ n, ann n ≠ ⊤ := fun n h => hx0 n (by
    simpa using (hmemann n 1).mp (h ▸ Submodule.mem_top))
  choose m hm hle using fun n => Ideal.exists_le_maximal (ann n) (hne n)
  refine not_isJ2_of_isolating m hm c (fun n hcn => ?_) (fun n k hkn => ?_) hJ
  · have h1 : 1 - c n ∈ m n := hle n ((hmemann n _).mpr (by
      rw [sub_mul, one_mul, mul_comm, hxc n, sub_self]))
    exact (hm n).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem h1 hcn))
  · exact hle k ((hmemann k _).mpr (by rw [mul_comm]; exact hxc' n k hkn))

end J2SimpleInjectiveSocle

/-- **T_101066** (DaRT side codes `0 ∧ 2 ⟹ 2`): a J-2 (hence commutative) left simple-injective ring
has finitely generated left socle. -/
@[dart_ring_theorem]
theorem T_101066 {R : Type u} [Ring R] (h : P_134 R ∧ P_107.left R) : P_99.left R := by
  obtain ⟨⟨hc, hJ⟩, h107⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact J2SimpleInjectiveSocle.fg_socle_of_isJ2 hJ h107

/-- The mirror (`0 ∧ 3 ⟹ 3`): for a commutative ring the sides coincide. -/
theorem T_101066_right {R : Type u} [Ring R] (h : P_134 R ∧ P_107.right R) : P_99.right R := by
  have hc : IsMulCommutative R := h.1.1
  exact RingProperty.right_of_isMulCommutative hc
    (T_101066 ⟨h.1, (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h.2⟩)

end DartLean
