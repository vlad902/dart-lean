module

public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

/-! # Finite Loewy terms under linear maps, quotients, sums and extensions

Module-level tools for computing a finite Loewy length from a decomposition of the module
(`DartLean.loewySeries`, `DartLean.loewyLength`), all for the finite terms `loewySeries R M n`,
`n : ℕ`:

* `LoewyOps.map_loewySeries_le`: a linear map carries `L_n(M)` into `L_n(M')`; hence
  `loewySeries_eq_top_of_surjective` (a quotient has smaller Loewy length).
* `LoewyOps.loewySeries_add_of_eq`: if `L_n(M) = S` then `L_{n+k}(M)` is the preimage of
  `L_k(M ⧸ S)`; `loewyLength_le_succ_iff_quotient_socle` (`ℓ(M) ≤ k + 1 ↔ ℓ(M ⧸ Soc M) ≤ k`).
* `LoewyOps.loewySeries_eq_top_of_submodule`: `ℓ(M) ≤ ℓ(K) + ℓ(M ⧸ K)`.
* `LoewyOps.loewySeries_eq_top_of_sup`: `ℓ(K₁ + K₂) ≤ max ℓ(K₁) ℓ(K₂)`.
* `LoewyOps.loewySeries_eq_top_of_local`: if every submodule of `M` lies in `K` or is all of `M`
  (and `K ≠ M`), then `ℓ(K) + 1 ≤ ℓ(M)`.
* `LoewyOps.loewyLength_eq_of_semilinear`: a bijective semilinear map along a surjective ring map
  preserves the Loewy length (it identifies the submodule lattices).
-/

universe u v w

namespace DartLean

namespace LoewyOps

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

theorem loewySeries_natCast_zero : loewySeries R M ((0 : ℕ) : Ordinal.{v}) = ⊥ := by
  rw [Nat.cast_zero, loewySeries_zero]

/-- A linear map carries each finite Loewy term into the corresponding term. -/
theorem map_loewySeries_le {M' : Type w} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')
    (n : ℕ) : (loewySeries R M n).map f ≤ loewySeries R M' n := by
  induction n with
  | zero => rw [loewySeries_natCast_zero, Submodule.map_bot]; exact bot_le
  | succ n ih =>
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    rw [loewySeries_natCast_succ] at hx
    rw [Submodule.mem_comap, loewySeries_natCast_succ, mem_socleSucc]
    have hle : loewySeries R M n ≤ (loewySeries R M' n).comap f :=
      Submodule.map_le_iff_le_comap.1 ih
    have := socle_map_le ((loewySeries R M n).mapQ (loewySeries R M' n) f hle)
      (Submodule.mem_map_of_mem (mem_socleSucc.1 hx))
    simpa using this

/-- A quotient (surjective image) reaches `⊤` no later than the source. -/
theorem loewySeries_eq_top_of_surjective {M' : Type w} [AddCommGroup M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) {n : ℕ} (h : loewySeries R M n = ⊤) :
    loewySeries R M' n = ⊤ := by
  have := map_loewySeries_le f n
  rwa [h, Submodule.map_top, LinearMap.range_eq_top.2 hf, top_le_iff] at this

/-- `socleSucc` commutes with pulling back along a quotient map. -/
theorem socleSucc_comap_mkQ (S : Submodule R M) (X : Submodule R (M ⧸ S)) :
    socleSucc R M (X.comap S.mkQ) = (socleSucc R (M ⧸ S) X).comap S.mkQ := by
  set Y := X.comap S.mkQ with hY
  have hSY : S ≤ Y := fun m hm => by
    rw [hY, Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hm]
    exact zero_mem _
  ext x
  rw [mem_socleSucc, Submodule.mem_comap, mem_socleSucc]
  constructor
  · intro hx
    let g : (M ⧸ Y) →ₗ[R] (M ⧸ S) ⧸ X := Y.liftQ (X.mkQ ∘ₗ S.mkQ) (fun m hm => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hm)
    have := socle_map_le g (Submodule.mem_map_of_mem hx)
    simpa [g] using this
  · intro hx
    let g₀ : (M ⧸ S) →ₗ[R] M ⧸ Y := S.liftQ Y.mkQ (by rw [Submodule.ker_mkQ]; exact hSY)
    let g : ((M ⧸ S) ⧸ X) →ₗ[R] M ⧸ Y := X.liftQ g₀ (fun z hz => by
      obtain ⟨m, rfl⟩ := S.mkQ_surjective z
      rw [LinearMap.mem_ker]
      change Y.mkQ m = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hz)
    have := socle_map_le g (Submodule.mem_map_of_mem hx)
    simpa [g, g₀] using this

/-- **Shifting the Loewy series**: `L_{n+k}(M)` is the preimage of `L_k(M ⧸ L_n(M))`. -/
theorem loewySeries_add_of_eq {S : Submodule R M} {n : ℕ} (hS : loewySeries R M n = S) (k : ℕ) :
    loewySeries R M ((n + k : ℕ) : Ordinal.{v}) = (loewySeries R (M ⧸ S) k).comap S.mkQ := by
  subst hS
  induction k with
  | zero =>
    rw [Nat.add_zero, loewySeries_natCast_zero, Submodule.comap_bot, Submodule.ker_mkQ]
  | succ k ih =>
    rw [← Nat.add_assoc, loewySeries_natCast_succ, ih, socleSucc_comap_mkQ,
      ← loewySeries_natCast_succ]

theorem comap_mkQ_eq_top_iff {S : Submodule R M} {X : Submodule R (M ⧸ S)} :
    X.comap S.mkQ = ⊤ ↔ X = ⊤ := by
  refine ⟨fun h => eq_top_iff.2 fun z _ => ?_, fun h => by rw [h, Submodule.comap_top]⟩
  obtain ⟨m, rfl⟩ := S.mkQ_surjective z
  have : m ∈ X.comap S.mkQ := h ▸ Submodule.mem_top
  exact this

/-- `ℓ(M) ≤ k + 1 ↔ ℓ(M ⧸ Soc M) ≤ k`. -/
theorem loewyLength_le_succ_iff_quotient_socle (k : ℕ) :
    loewyLength R M ≤ ((k + 1 : ℕ) : WithTop Ordinal.{v}) ↔
      loewyLength R (M ⧸ TauCeti.socle R M) ≤ (k : WithTop Ordinal.{v}) := by
  have h1 : loewySeries R M ((1 : ℕ) : Ordinal.{v}) = TauCeti.socle R M := by
    rw [Nat.cast_one, loewySeries_one]
  rw [loewyLength_le_nat_iff, loewyLength_le_nat_iff, Nat.add_comm, loewySeries_add_of_eq h1,
    comap_mkQ_eq_top_iff]

/-- **Extensions**: `ℓ(M) ≤ ℓ(K) + ℓ(M ⧸ K)`. -/
theorem loewySeries_eq_top_of_submodule {K : Submodule R M} {a b : ℕ}
    (hK : loewySeries R K a = ⊤) (hQ : loewySeries R (M ⧸ K) b = ⊤) :
    loewySeries R M ((a + b : ℕ) : Ordinal.{v}) = ⊤ := by
  have hle : K ≤ loewySeries R M a := by
    have := map_loewySeries_le K.subtype a
    rwa [hK, Submodule.map_top, Submodule.range_subtype] at this
  rw [loewySeries_add_of_eq rfl b, comap_mkQ_eq_top_iff]
  refine loewySeries_eq_top_of_surjective (f := K.mapQ (loewySeries R M a) LinearMap.id hle)
    (fun z => ?_) hQ
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
  exact ⟨K.mkQ m, by simp⟩

/-- **Sums**: if `K₁ + K₂ = M` then `ℓ(M) ≤ max ℓ(K₁) ℓ(K₂)`. -/
theorem loewySeries_eq_top_of_sup {K₁ K₂ : Submodule R M} (h : K₁ ⊔ K₂ = ⊤) {n : ℕ}
    (h₁ : loewySeries R K₁ n = ⊤) (h₂ : loewySeries R K₂ n = ⊤) :
    loewySeries R M ((n : ℕ) : Ordinal.{v}) = ⊤ := by
  have e₁ := map_loewySeries_le K₁.subtype n
  have e₂ := map_loewySeries_le K₂.subtype n
  rw [h₁, Submodule.map_top, Submodule.range_subtype] at e₁
  rw [h₂, Submodule.map_top, Submodule.range_subtype] at e₂
  rw [eq_top_iff, ← h]
  exact sup_le e₁ e₂

/-- The preimage of the socle under an injective map lies in the socle. -/
theorem socle_comap_le_of_injective {N : Type w} [AddCommGroup N] [Module R N] {f : N →ₗ[R] M}
    (hf : Function.Injective f) : (TauCeti.socle R M).comap f ≤ TauCeti.socle R N := by
  refine TauCeti.le_socle_iff_isSemisimpleModule.mpr ?_
  exact IsSemisimpleModule.of_injective (f.restrict (p := (TauCeti.socle R M).comap f)
    (q := TauCeti.socle R M) fun _ hx => hx) (fun x y hxy => Subtype.ext (hf (congrArg
      Subtype.val hxy)))

/-- While the Loewy series of `M` stays inside `K`, it is the Loewy series of `K`. -/
theorem loewySeries_le_map_of_le {K : Submodule R M} (n : ℕ)
    (h : loewySeries R M n ≤ K) : loewySeries R M n ≤ (loewySeries R K n).map K.subtype := by
  induction n with
  | zero => rw [loewySeries_natCast_zero]; exact bot_le
  | succ n ih =>
    have hn : loewySeries R M n ≤ K :=
      (loewySeries_mono (by exact_mod_cast Nat.le_succ n)).trans h
    have ih := ih hn
    intro x hx
    have hxK : x ∈ K := h hx
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    have hle : loewySeries R K n ≤ (loewySeries R M n).comap K.subtype :=
      Submodule.map_le_iff_le_comap.1 (map_loewySeries_le K.subtype n)
    let ι := (loewySeries R K n).mapQ (loewySeries R M n) K.subtype hle
    have hι : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change (loewySeries R M n).mkQ k.val = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨k', hk', hkk⟩ := ih hz
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rwa [← Subtype.ext hkk]
    rw [loewySeries_natCast_succ] at hx ⊢
    rw [mem_socleSucc] at hx
    rw [SetLike.mem_coe, mem_socleSucc]
    exact socle_comap_le_of_injective hι hx

theorem loewySeries_eq_top_of_local_aux {K : Submodule R M} (hK : K ≠ ⊤)
    (hloc : ∀ U : Submodule R M, U ≤ K ∨ U = ⊤) (n : ℕ)
    (hS : loewySeries R M n ≠ ⊤) (h : loewySeries R M ((n + 1 : ℕ) : Ordinal.{v}) = ⊤) :
    loewySeries R K n = ⊤ := by
  set S := loewySeries R M n with hSdef
  have hSK : S ≤ K := (hloc S).resolve_right hS
  have hmap := loewySeries_le_map_of_le n hSK
  rw [loewySeries_natCast_succ, socleSucc_eq_top_iff] at h
  obtain ⟨C, hC⟩ := exists_isCompl (K.map S.mkQ)
  have hCeq : (C.comap S.mkQ).map S.mkQ = C :=
    Submodule.map_comap_eq_of_surjective S.mkQ_surjective C
  rcases hloc (C.comap S.mkQ) with hU | hU
  · exfalso
    have hCle : C ≤ K.map S.mkQ := hCeq ▸ Submodule.map_mono hU
    have hC0 : C = ⊥ := by
      have := hC.inf_eq_bot
      rwa [inf_eq_right.2 hCle] at this
    have hKt : K.map S.mkQ = ⊤ := by
      have := hC.sup_eq_top
      rwa [hC0, sup_bot_eq] at this
    have h2 := congrArg (Submodule.comap S.mkQ) hKt
    rw [Submodule.comap_map_mkQ, Submodule.comap_top, sup_eq_right.2 hSK] at h2
    exact hK h2
  · have hCtop : C = ⊤ := by
      rw [← hCeq, hU, Submodule.map_top, Submodule.range_mkQ]
    have hK0 : K.map S.mkQ = ⊥ := by
      have := hC.inf_eq_bot
      rwa [hCtop, inf_top_eq] at this
    have hKS : K ≤ S := fun k hk => by
      have : S.mkQ k ∈ K.map S.mkQ := Submodule.mem_map_of_mem hk
      rwa [hK0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    rw [eq_top_iff]
    rintro ⟨k, hk⟩ -
    obtain ⟨k', hk', hkk⟩ := hmap (hKS hk)
    rwa [show k' = ⟨k, hk⟩ from Subtype.ext hkk] at hk'

/-- **Local modules**: if `K ≠ M` and every submodule of `M` lies in `K` or is `M`, then
`ℓ(M) ≤ n + 1` forces `ℓ(K) ≤ n`. -/
theorem loewySeries_eq_top_of_local {K : Submodule R M} (hK : K ≠ ⊤)
    (hloc : ∀ U : Submodule R M, U ≤ K ∨ U = ⊤) (n : ℕ)
    (h : loewySeries R M ((n + 1 : ℕ) : Ordinal.{v}) = ⊤) : loewySeries R K n = ⊤ := by
  induction n with
  | zero =>
    refine loewySeries_eq_top_of_local_aux hK hloc 0 (fun h0 => hK ?_) h
    rw [loewySeries_natCast_zero] at h0
    exact eq_top_iff.2 (h0 ▸ bot_le)
  | succ n ih =>
    by_cases hS : loewySeries R M ((n + 1 : ℕ) : Ordinal.{v}) = ⊤
    · rw [eq_top_iff, ← ih hS]
      exact loewySeries_mono (by exact_mod_cast Nat.le_succ n)
    · exact loewySeries_eq_top_of_local_aux hK hloc (n + 1) hS h

/-- A bijective semilinear map along a surjective ring map identifies submodule lattices, hence
Loewy lengths. -/
theorem loewyLength_eq_of_semilinear {S : Type w} [Ring S] {σ : R →+* S}
    (hσ : Function.Surjective σ) {N : Type v} [AddCommGroup N] [Module S N] (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) : loewyLength R M = loewyLength S N := by
  have : RingHomSurjective σ := ⟨hσ⟩
  exact loewyLength_orderIso (Submodule.orderIsoMapComapOfBijective f hf)

end LoewyOps

end DartLean
