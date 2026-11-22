module

public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.PI.PISemiprimeNil

@[expose] public section

universe u

namespace DartLean

/-! # A prime π-regular PI ring is simple Artinian (Markov Thm 1.5, (10) ⟹ (3), core-free)

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242,
Theorem 1.5.  Markov reaches (3) ("every prime ideal is maximal") from (10) (π-regular) only
through the central-polynomial arrows (4) ⟹ (1) ⟹ (3).  Here is a direct, central-polynomial-free
proof of the stronger statement

  **a prime π-regular PI ring is simple Artinian** (`P_4_of_P_9_of_P_46_of_P_51`),

so every prime image of a π-regular PI ring is simple Artinian (`primesSimple_of_P_46`):

1. a prime PI ring has finite left uniform dimension (`P51.P_85_left_of_P_9_of_P_51`), so it has
   no infinite orthogonal family of nonzero idempotents (the `R eᵢ` would be independent);
2. a π-regular orthogonally finite ring is semilocal
   (`isArtinianRing_quotient_jacobson_of_isPiRegular`, Tuganbaev 23.4(5));
3. `J(R)` of a π-regular ring is nil (`jⁿ(1 - x jⁿ) = 0`), hence `0` in a semiprime PI ring
   (`PISemiprimeNil.eq_bot_of_isNilpotent`, Levitzki–Herstein);
4. a prime semisimple ring is simple. -/

namespace MarkovMaxPI

variable {R : Type u} [Ring R]

/-- A ring with no infinite independent family of nonzero left ideals has no infinite
orthogonal family of nonzero idempotents. -/
theorem not_exists_orthogonal_of_P_85 (h : P_85.left R) :
    ¬ ∃ f : ℕ → R, OrthogonalIdempotents f ∧ ∀ n, f n ≠ 0 := by
  rintro ⟨f, hf, hne⟩
  apply h
  refine ⟨fun n => Submodule.span R {f n}, fun n hn => hne n ?_, ?_⟩
  · exact (Submodule.span_singleton_eq_bot).mp hn
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxs
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxi
    -- every element of `⨆_{j ≠ i} R f j` is killed by right multiplication by `f i`
    have hkill : ∀ y ∈ ⨆ (j : ℕ) (_ : j ≠ i), Submodule.span R {f j}, y * f i = 0 := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem j y hy =>
        induction hy using Submodule.iSup_induction' with
        | mem hj y hy =>
          obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [smul_eq_mul, mul_assoc, hf.ortho hj, mul_zero]
        | zero => simp
        | add y z _ _ hy hz => rw [add_mul, hy, hz, add_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [add_mul, hy, hz, add_zero]
    have := hkill _ hxs
    rwa [smul_eq_mul, mul_assoc, (hf.idem i).eq] at this

/-- The Jacobson radical of a π-regular ring is nil. -/
theorem isNilpotent_of_mem_jacobson_of_P_46 (h : P_46 R) {j : R} (hj : j ∈ Ring.jacobson R) :
    IsNilpotent j := by
  obtain ⟨x, n, hn, hx⟩ := h j
  refine ⟨n, ?_⟩
  have hjn : j ^ n ∈ Ring.jacobson R := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ hj
  have hu : IsUnit (1 + -x * j ^ n * 1) := mem_jacobson_iff_isUnit.mp hjn (-x) 1
  have h0 : j ^ n * (1 + -x * j ^ n * 1) = 0 := by
    rw [mul_one, mul_add, mul_one, neg_mul, mul_neg, ← mul_assoc, hx, add_neg_cancel]
  exact (hu.mul_left_eq_zero).mp h0

/-- **A prime π-regular PI ring is simple Artinian** (no central polynomials). -/
theorem P_4_of_P_9_of_P_46_of_P_51 [Nontrivial R] (h9 : P_9 R) (h46 : P_46 R)
    (h51 : P_51 R) : P_4 R := by
  have h11 : P_11 R := fun a ha => (h9 a a ha).elim id id
  have horth := not_exists_orthogonal_of_P_85 (P51.P_85_left_of_P_9_of_P_51 h9 h51)
  have hart : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    isArtinianRing_quotient_jacobson_of_isPiRegular h46 horth
  have hJ : Ring.jacobson R = ⊥ :=
    PISemiprimeNil.eq_bot_of_isNilpotent h11 h51 _ fun a ha =>
      isNilpotent_of_mem_jacobson_of_P_46 h46 ha
  have : IsArtinianRing R :=
    RingEquiv.isArtinianRing ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R))
  have hss : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  refine ⟨⟨⟨fun I => ?_⟩⟩, this⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (le_antisymm (fun x hx => (TwoSidedIdeal.mem_bot R).mpr (hcon x hx)) bot_le)
  obtain ⟨K, hK⟩ := exists_isCompl I.asIdeal
  have hKbot : K = ⊥ := by
    refine (Submodule.eq_bot_iff K).mpr fun k hk => ?_
    have hk0 : ∀ r : R, a * r * k = 0 := fun r => by
      have h1 : a * r * k ∈ I.asIdeal :=
        (TwoSidedIdeal.mem_asIdeal).mpr (I.mul_mem_right _ k (I.mul_mem_right a r haI))
      have h2 : a * r * k ∈ K := K.smul_mem (a * r) hk
      exact Submodule.disjoint_def.mp hK.disjoint _ h1 h2
    exact (h9 a k hk0).resolve_left ha0
  have htop : I.asIdeal = ⊤ := by
    have := hK.sup_eq_top
    rwa [hKbot, sup_bot_eq] at this
  have h1 : (1 : R) ∈ I := (TwoSidedIdeal.mem_asIdeal).mp (htop ▸ Submodule.mem_top)
  exact (TwoSidedIdeal.one_mem_iff I).mp h1

/-- **Markov Thm 1.5, (10) ⟹ (3), central-polynomial-free**: every nontrivial prime image of a
π-regular PI ring is simple (indeed simple Artinian). -/
theorem primesSimple_of_P_46 (h46 : P_46 R) (h51 : P_51 R) : PrimesSimple R := by
  intro A _ f hf hnt h9
  have h46A : P_46 A := fun a => by
    obtain ⟨r, rfl⟩ := hf a
    obtain ⟨x, n, hn, hx⟩ := h46 r
    exact ⟨f x, n, hn, by simpa [map_pow] using congrArg f hx⟩
  exact (P_4_of_P_9_of_P_46_of_P_51 h9 h46A
    (P_51_of_surjective f hf h51)).1

end MarkovMaxPI

end DartLean
