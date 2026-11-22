module

public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.PI.PIArmendarizReducedHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100520` — a commutative J-2 ring is orthogonally finite

**Citation.** None found.  Under the classical reading of J-2 (a *Noetherian* ring all of whose
finite-type algebras have closed singular locus) the row is immediate, since a Noetherian ring is
orthogonally finite.  DaRT's `PROP_000134` and this repo's `P_134` carry no Noetherian clause, and
the proof below is for that literal reading.  It is the IDEM obstruction of
`DartLean/Slop/Excellence/NotJ2Constructions.lean` (already used for T_100392, "commutative π-regular J-2 ⟹
semilocal"), run at a minimal prime instead of a maximal ideal.

**Proof.**  Let `e₀, e₁, …` be nonzero orthogonal idempotents.  Choose maximal ideals `mₙ ∋ 1 - eₙ`
and pass to the finite-type `R`-algebra `A = R ⧸ ⋂ mₙ`, which is reduced and J-2
(`IsJ2.of_finiteType`).  The images `δₙ` of the `eₙ` lie in a proper ideal (`x δₖ = 0` for all
large `k`), hence in a maximal ideal `Q`, and `Q` contains a minimal prime `P`; `P` contains every
`δₙ`, because `δₙ (1 - δₙ) = 0` and `1 - δₙ ∉ Q`.  Since `A` is reduced, `A_P` is a field.  Every
basic open `D(f) ∋ P` contains some `𝔫ₙ = mₙ A ⊉ P` (as `⋂ 𝔫ₙ = 0`).  So
`A[y] ⧸ (P·y²)` is regular at `(P, y)` (its local ring there is `κ(P)[y]_{(y)}`, a DVR) and
singular at each `(𝔫ₙ, y)` (`y ≠ 0 = y²`): its regular locus is not open, contradicting J-2.

**Sharpness.**  The proof shows that a J-2 commutative ring has no infinite set of orthogonal
idempotents; the `PROP_000001` conjunct is kept only because DaRT's `PROP_000134` is
`commutative_only` (in Lean `P_134` already contains commutativity).  J-2 cannot be weakened to
J-1 (`PROP_000141`): `∏_ℕ 𝔽₂` is J-1 (all local rings are fields) but not orthogonally finite. -/

namespace J2OrthFinite

open Polynomial

variable {R : Type u} [CommRing R]

open NotJ2

/-- **A commutative ring with an infinite family of nonzero orthogonal idempotents is not J-2.** -/
theorem not_isJ2_of_orthogonalIdempotents (e : ℕ → R) (he : OrthogonalIdempotents e)
    (hne : ∀ n, e n ≠ 0) : ¬ IsJ2 R := by
  intro hJ
  -- Maximal ideals `mₙ ∋ 1 - eₙ`.
  have hspan : ∀ n, Ideal.span {1 - e n} ≠ ⊤ := by
    intro n h
    rw [Ideal.span_singleton_eq_top] at h
    apply hne n
    have h1 : (1 - e n) * e n = 0 := by rw [sub_mul, one_mul, (he.idem n).eq, sub_self]
    exact (h.mul_right_eq_zero).mp h1
  choose m hm hle using fun n => Ideal.exists_le_maximal _ (hspan n)
  have hem : ∀ n, e n ∉ m n := by
    intro n hn
    have h1 : (1 - e n) ∈ m n := hle n (Ideal.mem_span_singleton_self _)
    exact (hm n).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem h1 hn))
  set I : Ideal R := ⨅ n, m n
  have hIm : ∀ n, I ≤ m n := fun n => iInf_le _ n
  set A := R ⧸ I
  have hJA : IsJ2 A := hJ.of_finiteType inferInstance
  have hrad : I.IsRadical := by
    intro x ⟨k, hk⟩
    rw [Submodule.mem_iInf] at hk ⊢
    exact fun n => (hm n).isPrime.mem_of_pow_mem k (hk n)
  have : IsReduced A := (Ideal.isRadical_iff_quotient_reduced I).mp hrad
  set δ : ℕ → A := fun n => Ideal.Quotient.mk I (e n)
  have hδδ : ∀ {i j}, i ≠ j → δ i * δ j = 0 := fun hij => by
    simp only [δ, ← map_mul, he.ortho hij, map_zero]
  have hδidem : ∀ n, δ n * δ n = δ n := fun n => by
    simp only [δ, ← map_mul, (he.idem n).eq]
  have hδ0 : ∀ n, δ n ≠ 0 := fun n h =>
    hem n (hIm n (Ideal.Quotient.eq_zero_iff_mem.mp h))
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
  have hδP : ∀ n, δ n ∈ P := by
    intro n
    have h0 : δ n * (1 - δ n) ∈ P := by
      rw [mul_sub, mul_one, hδidem, sub_self]
      exact P.zero_mem
    rcases hPp.mem_or_mem h0 with h | h
    · exact h
    · exfalso
      exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        simpa using add_mem (hPQ h) (hJQ (hδJ n))))
  refine not_isJ2_of_idem' P (fun x hx => DartLean.PIArmReduced.exists_mul_eq_zero_of_mem_minimalPrimes hPmin hx) ?_ hJA
  intro f hf
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hrI : r ∉ I := fun h => hf (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact P.zero_mem)
  rw [Submodule.mem_iInf, not_forall] at hrI
  obtain ⟨n, hn⟩ := hrI
  have : (m n).IsPrime := (hm n).isPrime
  refine ⟨(m n).map (Ideal.Quotient.mk I), Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIm n), fun hPle => ?_, ?_⟩
  · exact hem n ((Ideal.mem_quotient_iff_mem (hIm n)).mp (hPle (hδP n)))
  · rwa [Ideal.mem_quotient_iff_mem (hIm n)]

end J2OrthFinite

/-- **T_100520** (DaRT side codes `0 ∧ 0 ⟹ 0`): a commutative J-2 ring is orthogonally finite. -/
@[dart_ring_theorem]
theorem T_100520 {R : Type u} [Ring R] (h : P_1 R ∧ P_134 R) : P_39 R := by
  obtain ⟨-, ⟨hc, hJ⟩⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  rintro ⟨e, he, hne⟩
  exact J2OrthFinite.not_isJ2_of_orthogonalIdempotents e he hne hJ

end DartLean
